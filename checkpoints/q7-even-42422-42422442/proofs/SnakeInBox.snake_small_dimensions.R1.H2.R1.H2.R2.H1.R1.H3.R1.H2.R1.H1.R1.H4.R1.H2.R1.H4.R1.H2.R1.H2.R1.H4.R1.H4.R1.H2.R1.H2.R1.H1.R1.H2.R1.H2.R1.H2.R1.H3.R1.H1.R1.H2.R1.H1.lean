import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s37239 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506479) (lf 8781541981979301953572) (lf 57349)) (node (lf 103914386137229) (lf 7084360455804573614104) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575583) (lf 123158724870216) (lf 12953575583) (lf 12953575583)) (node (lf 6510321693) (lf 1062924286098276360) (lf 6510321693) (lf 6510321693))) (node (node (lf 1188963496369373188) (lf 3391835) (lf 127557845188656) (lf 1188963496369373188)) (node (lf 101166211170440) (lf 7379562406379015110684) (lf 101166211170440) (lf 101166211170440)) (node (lf 8486466154191170060422) (lf 891797947900542990) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693637) (lf 118761215590412) (lf 7315693637) (lf 7315693637))) (node (node (lf 11745353871) (lf 774706000279396382) (lf 1044953874094161990) (lf 11745353871)) (node (lf 1466419) (lf 8265105202209998159902) (lf 1466419) (lf 1466419)) (node (lf 121509793800333) (lf 114360350629926) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449960527) (lf 10066722838) (lf 7449960527) (lf 7449960527))) (node (node (lf 47830836371475) (lf 954868679756480547) (lf 47830836371475) (lf 47830836371475)) (node (lf 35737953558553) (lf 7527091336166825705524) (lf 35737953558553) (lf 35737953558553)) (node (lf 65426780905495) (lf 140753058881640) (lf 65426780905495) (lf 65426780905495)) (node (lf 140753462083774) (lf 15838576688) (lf 140753462083774) (lf 140753462083774)))) (node (node (node (lf 1597587) (lf 3440955) (lf 936856485773213734) (lf 1597587)) (node (lf 999903581552459918) (lf 7822320290746845429784) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 141300197728441) (lf 107762542403652) (lf 141300197728441) (lf 141300197728441)) (node (lf 6375989279) (lf 9002902895471056437256) (lf 6375989279) (lf 6375989279))) (node (node (lf 1646729) (lf 3359083) (lf 936857586492817464) (lf 1646729)) (node (lf 8633859947400709554314) (lf 117658213859356) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107668906183) (lf 1044920335634071572) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449944167) (lf 17181032462) (lf 7449944167) (lf 7449944167))) (node (node (lf 82814444134824463330082835) (lf 783720904101576748) (lf 134154915807348) (lf 82814444134824463330082835)) (node (lf 93089501971846011145191444) (lf 7084369473998944649260) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12322920480632667160590) (lf 135250333057072) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7986896979) (lf 1107967979624464406) (lf 7986896979) (lf 7986896979))) (node (node (lf 118208171532435) (lf 116561319460942) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953526425) (lf 112162266251316) (lf 12953526425) (lf 12953526425)) (node (lf 118211661586583) (lf 8707502788712033533960) (lf 118211661586583) (lf 118211661586583)) (node (lf 3383707) (lf 135253084520516) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221568645) (lf 3227975) (lf 1062968270456193062) (lf 13221568645)) (node (lf 15369347237) (lf 7526983236581629083676) (lf 15369347237) (lf 15369347237)) (node (lf 42336097181701) (lf 1062934733338279944) (lf 42336097181701) (lf 42336097181701)) (node (lf 141302345490641) (lf 8781713103371979554824) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 42333143932933) (lf 3187075) (lf 8781695115361749106744) (lf 42333143932933)) (node (lf 130304812884109) (lf 783713201815928862) (lf 130304812884109) (lf 130304812884109)) (node (lf 8560262142083443769480) (lf 13154607172) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577781927) (lf 1153051256509267982) (lf 16577781927) (lf 16577781927))) (node (node (lf 29139004465157) (lf 13087637548) (lf 140753059381352) (lf 29139004465157)) (node (lf 9002857885867424759972) (lf 116559775957036) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134419) (lf 1062957274601717828) (lf 14430134419) (lf 14430134419)) (node (lf 134706416615636) (lf 1098997066401480726) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 31337759285257) (lf 6346382606463792283672) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548467) (lf 900819986267308086) (lf 1548467) (lf 1548467)) (node (lf 123709622493385) (lf 9127198728) (lf 123709622493385) (lf 123709622493385)) (node (lf 3424537) (lf 15839461484) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617434119) (lf 3457359) (lf 1098986069003108400) (lf 2617434119)) (node (lf 12282290311) (lf 7527055294175667142684) (lf 12282290311) (lf 12282290311)) (node (lf 8412670170696942895236) (lf 114358605537292) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990885) (lf 135249326424076) (lf 1990885) (lf 1990885))) (node (node (lf 112710479093893) (lf 10201096216) (lf 1071975471724216388) (lf 112710479093893)) (node (lf 91277957943850287122169894) (lf 864777995108745246) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12249052438445024641036) (lf 16510050422) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 15772246187) (lf 140747420860436) (lf 15772246187) (lf 15772246187))) (node (node (lf 117110136316053) (lf 954862087988478004) (lf 117110136316053) (lf 117110136316053)) (node (lf 101717107859607) (lf 7896071250339426730030) (lf 101717107859607) (lf 101717107859607)) (node (lf 134705007239381) (lf 129756331991148) (lf 134705007239381) (lf 134705007239381)) (node (lf 7986913385) (lf 11140464678) (lf 7986913385) (lf 7986913385))) (node (node (lf 7969822186296669536392) (lf 8264852997332330070040) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4094009373) (lf 7822338327135587500096) (lf 4094009373) (lf 4094009373)) (node (lf 1007699) (lf 9002749773083725561864) (lf 1007699) (lf 1007699)) (node (lf 3260709) (lf 17181868148) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138821) (lf 3391797) (lf 1153049058962374692) (lf 1138821)) (node (lf 990895282651873420) (lf 8264952076524132401176) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564855) (lf 117661435084876) (lf 1564855) (lf 1564855)) (node (lf 15101305045) (lf 936849886690082824) (lf 15101305045) (lf 15101305045))) (node (node (lf 1188989885655097350) (lf 3539291) (lf 17181638704) (lf 1188989885655097350)) (node (lf 127555698213000) (lf 7896071240443822080028) (lf 127555698213000) (lf 127555698213000)) (node (lf 40136939708425) (lf 1062934733740933134) (lf 40136939708425) (lf 40136939708425)) (node (lf 6778560549) (lf 9003074034455920082956) (lf 6778560549) (lf 6778560549))) (node (node (lf 9597722761) (lf 878300893987373086) (lf 1108004268877463622) (lf 9597722761)) (node (lf 12148170899) (lf 6715398563727063498796) (lf 12148170899) (lf 12148170899)) (node (lf 8117504253868195217548) (lf 1071947981182058534) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943791) (lf 14496743446) (lf 16040943791) (lf 16040943791))) (node (node (lf 47832447049751) (lf 13087801408) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362543157) (lf 100067638165556) (lf 4362543157) (lf 4362543157)) (node (lf 12618104419007622332438) (lf 1108015261108060268) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3162371) (lf 13960151096) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409359877) (lf 3440961) (lf 1153029267886997542) (lf 1409359877)) (node (lf 1351843) (lf 112160387203096) (lf 1351843) (lf 1351843)) (node (lf 140750441922744) (lf 135250333098102) (lf 140750441922744) (lf 140750441922744)) (node (lf 1827031) (lf 1062963870396416008) (lf 1827031) (lf 1827031))) (node (node (lf 9597722763) (lf 3441009) (lf 118761215950904) (lf 9597722763)) (node (lf 26941055082509) (lf 6715389548831227346974) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107132035269) (lf 738675561106538518) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449927719) (lf 1153012773601722382) (lf 7449927719) (lf 7449927719))) (node (node (lf 12013723795) (lf 819749693805658147) (lf 1071984268622545000) (lf 12013723795)) (node (lf 101716973740181) (lf 7527136367765052981292) (lf 101716973740181) (lf 101716973740181)) (node (lf 14027432137) (lf 1044936279022436408) (lf 14027432137) (lf 14027432137)) (node (lf 16443662515) (lf 8560117995003019984918) (lf 16443662515) (lf 16443662515))) (node (node (lf 118209782210711) (lf 1597518) (lf 118209782210711) (lf 118209782210711)) (node (lf 499755) (lf 7896161325630509187124) (lf 499755) (lf 499755)) (node (lf 9076798002144061571270) (lf 6124985639985762959368) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326217) (lf 127556637229126) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074183301) (lf 3408201) (lf 1153052357631524902) (lf 11074183301)) (node (lf 125906229502117) (lf 8264852999531353325596) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681079912863791333380) (lf 698136016963354636) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345441489) (lf 1153052355618258952) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 11610988683) (lf 734172511369134104) (lf 936857587298123844) (lf 11610988683)) (node (lf 1062952877763674252) (lf 6715425577628246376478) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7181279307) (lf 1703963) (lf 7181279307) (lf 7181279307)) (node (lf 860261) (lf 90169885884436) (lf 860261) (lf 860261))) (node (node (lf 83418980840614172431630340) (lf 878301994572759086) (lf 1108019663248212084) (lf 83418980840614172431630340)) (node (lf 9002857885867424645268) (lf 7084360467899201519662) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135158341) (lf 140750642962500) (lf 64327135158341) (lf 64327135158341)) (node (lf 1103514964915290292) (lf 9003074039953478221846) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1261038683667202056) (lf 7379400274593406222360) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1564843) (lf 7896125297933001785398) (lf 1564843) (lf 1564843)) (node (lf 1008925627905638600) (lf 14496628744) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3440925) (lf 2097368) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10134560903) (lf 3375445) (lf 1044943972181000240) (lf 10134560903)) (node (lf 127005338427527) (lf 7084360458003596869660) (lf 127005338427527) (lf 127005338427527)) (node (lf 56630151028807) (lf 1071941932861472780) (lf 56630151028807) (lf 56630151028807)) (node (lf 1990887) (lf 9002758782482003574796) (lf 1990887) (lf 1990887))) (node (node (lf 1171471) (lf 878297595318222876) (lf 1153049061109858372) (lf 1171471)) (node (lf 131403384971407) (lf 105563719991326) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912724082885) (lf 747687708499165220) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742765) (lf 8707754996888236507156) (lf 7315742765) (lf 7315742765))) (node (node (lf 117110136283269) (lf 13087703092) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015642742935) (lf 109962840309806) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704738771093) (lf 135253890130038) (lf 134704738771093) (lf 134704738771093)) (node (lf 206716105818216) (lf 14496874534) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 237595) (lf 7379472332187444281368) (lf 237595) (lf 237595)) (node (lf 12685058221) (lf 963875879145553984) (lf 12685058221) (lf 12685058221)) (node (lf 1810635) (lf 7305658325498614562824) (lf 1810635) (lf 1810635)) (node (lf 3211559) (lf 1098968476816900132) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138823) (lf 3359031) (lf 828753594659766310) (lf 1138823)) (node (lf 10551960965571011592206) (lf 7896026202248525037592) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1581121) (lf 14362001486) (lf 1581121) (lf 1581121)) (node (lf 14832803997) (lf 936856483759947784) (lf 14832803997) (lf 14832803997))) (node (node (lf 13490004103) (lf 3440993) (lf 140753326932016) (lf 13490004103)) (node (lf 3154468875) (lf 918820091125661724) (lf 3154468875) (lf 3154468875)) (node (lf 1477237857281687560) (lf 10403086356) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 15638241445) (lf 9529851918) (lf 15638241445) (lf 15638241445))) (node (node (lf 9530605704) (lf 878307491057238046) (lf 8781713137456840015942) (lf 9530605704)) (node (lf 16308920467) (lf 7895990184446622285868) (lf 16308920467) (lf 16308920467)) (node (lf 8707854109071898083468) (lf 107762541953072) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449976881) (lf 17181098006) (lf 7449976881) (lf 7449976881))) (node (node (lf 118207768879251) (lf 13423108168) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416639157) (lf 7822284277342989189172) (lf 12416639157) (lf 12416639157)) (node (lf 119311441748119) (lf 1108019659154571380) (lf 119311441748119) (lf 119311441748119)) (node (lf 3252619) (lf 135252279214136) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483134469) (lf 3547567) (lf 8781541983078813581350) (lf 2483134469)) (node (lf 1351717) (lf 116558433779736) (lf 1351717) (lf 1351717)) (node (lf 614467) (lf 10402988040) (lf 614467) (lf 614467)) (node (lf 193520556818524) (lf 140751448113160) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 13624270987) (lf 3391859) (lf 1098992670636671032) (lf 13624270987)) (node (lf 90671650296583557193433100) (lf 774706002561171486) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128107668971721) (lf 114359612391446) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040927463) (lf 1153022669206519822) (lf 16040927463) (lf 16040927463))) (node (node (lf 1220629) (lf 918828892922937388) (lf 140753327751276) (lf 1220629)) (node (lf 134702859493557) (lf 8265006130714777223212) (lf 134702859493557) (lf 134702859493557)) (node (lf 1728595) (lf 1098979472403497016) (lf 1728595) (lf 1728595)) (node (lf 1108019665060905138) (lf 1153030366324899862) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 7896026205551489900690) (lf 14362632278) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 516139) (lf 123157382692916) (lf 516139) (lf 516139)) (node (lf 9076798002144061472918) (lf 8781316786604770230280) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3244301) (lf 1769680) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1105927) (lf 3375437) (lf 1044936275599491120) (lf 1105927)) (node (lf 10846928735012479320070) (lf 6715389547731715719196) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125907840344261) (lf 9396248588) (lf 125907840344261) (lf 125907840344261)) (node (lf 1153045214564942032) (lf 972859992279531532) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 112711552835723) (lf 864774695835664408) (lf 1044949475913433156) (lf 112711552835723)) (node (lf 34637904994343) (lf 7896017198347805163550) (lf 34637904994343) (lf 34637904994343)) (node (lf 13758980235) (lf 1769627) (lf 13758980235) (lf 13758980235)) (node (lf 128108541542600) (lf 13959856148) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 99516339626131) (lf 107214061289518) (lf 1153052362060709992) (lf 99516339626131)) (node (lf 65424767508503) (lf 819750794927980590) (lf 65424767508503) (lf 65424767508503)) (node (lf 12544308434414017740820) (lf 1062958374113345606) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7986798647) (lf 107763145932836) (lf 7986798647) (lf 7986798647))) (node (node (lf 119307280507017) (lf 85772107743256) (lf 119307280507017) (lf 119307280507017)) (node (lf 1400987) (lf 8265105215404137693238) (lf 1400987) (lf 1400987)) (node (lf 1008925627771322520) (lf 135249057988616) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3408159) (lf 17181769832) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208351879) (lf 3539285) (lf 140750776483888) (lf 11208351879)) (node (lf 15637733541) (lf 7822230220953321111580) (lf 15637733541) (lf 15637733541)) (node (lf 98531217785703672605851654) (lf 698139315632504846) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925315) (lf 118756651433996) (lf 1925315) (lf 1925315))) (node (node (lf 43432789794823) (lf 864776894657355804) (lf 1153055658179723332) (lf 43432789794823)) (node (lf 1071952929991475342) (lf 918821190637289502) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130305886871693) (lf 891802896575283236) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307497500845) (lf 140751448211476) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7822230218758660702340) (lf 954863182198366262) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653869361651925142) (lf 963865983540903982) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002018649834406036) (lf 130856380489838) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1007731) (lf 134151559610406) (lf 1007731) (lf 1007731))) (node (node (lf 1286299) (lf 94568200896536) (lf 1286299) (lf 1286299)) (node (lf 4362592311) (lf 8265105220901695832128) (lf 4362592311) (lf 4362592311)) (node (lf 1826971) (lf 9002758780282980319240) (lf 1826971) (lf 1826971)) (node (lf 3375405) (lf 1153022670682914852) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204363) (lf 3506487) (lf 1107976775717486630) (lf 1204363)) (node (lf 105014031999119) (lf 864774696573861912) (lf 105014031999119) (lf 105014031999119)) (node (lf 1441187619047702576) (lf 123159664394326) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6510338127) (lf 1153029265873731592) (lf 6510338127) (lf 6510338127))) (node (node (lf 13490004101) (lf 3539297) (lf 936856486981173304) (lf 13490004101)) (node (lf 15772000427) (lf 963856087936253980) (lf 15772000427) (lf 15772000427)) (node (lf 110514274869385) (lf 828747553519894548) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547845) (lf 127552879132686) (lf 16443547845) (lf 16443547845))) (node (node (lf 13959807112) (lf 10940039198) (lf 1153055658313941062) (lf 13959807112)) (node (lf 64325255864357) (lf 7084360466799689891884) (lf 64325255864357) (lf 64325255864357)) (node (lf 52232104501263) (lf 14496784432) (lf 52232104501263) (lf 52232104501263)) (node (lf 202317522370608) (lf 114359276011542) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 100615582834823) (lf 954875284275494988) (lf 100615582834823) (lf 100615582834823)) (node (lf 12416639129) (lf 7822320306140008218676) (lf 12416639129) (lf 12416639129)) (node (lf 135804250415303) (lf 5460875831733246869512) (lf 135804250415303) (lf 135804250415303)) (node (lf 3350935) (lf 14497120324) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3293509) (lf 1071971071664439334) (lf 4630814725)) (node (lf 10773348927598900822020) (lf 6346391615862070296604) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1663171) (lf 882790748243132424) (lf 1663171) (lf 1663171)) (node (lf 23623114846) (lf 1098997065461956616) (lf 23623114846) (lf 23623114846))) (node (node (lf 24740957888523) (lf 3449251) (lf 1098997068683182136) (lf 24740957888523)) (node (lf 130303739125901) (lf 94568603549726) (lf 130303739125901) (lf 130303739125901)) (node (lf 8560262142083443769540) (lf 11006861348) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577847527) (lf 1071971070053826574) (lf 16577847527) (lf 16577847527))) (node (node (lf 15944596496389) (lf 954870334929666092) (lf 140753864622196) (lf 15944596496389)) (node (lf 134702859460773) (lf 7822338316140471222316) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430150867) (lf 114362363895876) (lf 14430150867) (lf 14430150867)) (node (lf 7852564533) (lf 140751448227862) (lf 7852564533) (lf 7852564533))) (node (node (lf 1253401) (lf 15033720928) (lf 1253401) (lf 1253401)) (node (lf 417819) (lf 7822284278442500816950) (lf 417819) (lf 417819)) (node (lf 119311441764505) (lf 8707538817509052563464) (lf 119311441764505) (lf 119311441764505)) (node (lf 3391763) (lf 16376266868) (lf 3391763) (lf 3391763)))) (node (node (node (lf 4764803079) (lf 3539277) (lf 891820483057057840) (lf 4764803079)) (node (lf 88859811120685952352403462) (lf 7822194192156302082076) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111747289221) (lf 828747552983023628) (lf 117111747289221) (lf 117111747289221)) (node (lf 843843) (lf 13959790604) (lf 843843) (lf 843843))) (node (node (lf 11611119757) (lf 954852741401444376) (lf 1107999870696734788) (lf 11611119757)) (node (lf 25841409253391) (lf 819741998834958366) (lf 25841409253391) (lf 25841409253391)) (node (lf 42336231399437) (lf 15838961772) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726091) (lf 134150351650836) (lf 15906726091) (lf 15906726091))) (node (node (lf 99516339658901) (lf 819754099167117364) (lf 1153055660864077932) (lf 99516339658901)) (node (lf 93696104730989123407855638) (lf 7379562416274619760686) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704738771155) (lf 140750777180230) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577781975) (lf 127554355527716) (lf 16577781975) (lf 16577781975))) (node (node (lf 119309428007061) (lf 7084261376612771282968) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362575917) (lf 7822320312737077985344) (lf 4362575917) (lf 4362575917)) (node (lf 778323) (lf 7305649318299359805448) (lf 778323) (lf 778323)) (node (lf 3522847) (lf 17181802604) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13356032135) (lf 3473751) (lf 130855843250224) (lf 13356032135)) (node (lf 12416491657) (lf 7084369465202851627036) (lf 12416491657) (lf 12416491657)) (node (lf 127008023044231) (lf 747682759824424974) (lf 127008023044231) (lf 127008023044231)) (node (lf 8929278100447367282850) (lf 936857583540027404) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10671480971) (lf 954870333855924252) (lf 1071971073811923014) (lf 10671480971)) (node (lf 3288719405) (lf 954849988058923038) (lf 3288719405) (lf 3288719405)) (node (lf 130306960662733) (lf 1071946881670430756) (lf 130306960662733) (lf 130306960662733)) (node (lf 130307833036972) (lf 1153049057888632852) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 30238650343447) (lf 900825483422752832) (lf 30238650343447) (lf 30238650343447)) (node (lf 1515577) (lf 117659421818926) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 1062977065811017832) (lf 1761367) (lf 1761367)) (node (lf 17248936127) (lf 13153894448) (lf 17248936127) (lf 17248936127))) (node (node (lf 1286173) (lf 7822203197156533583896) (lf 1286173) (lf 1286173)) (node (lf 4228309023) (lf 13422411848) (lf 4228309023) (lf 4228309023)) (node (lf 999920077649821850) (lf 891787497708060680) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3522861) (lf 9076680879959936892964) (lf 3522861) (lf 3522861)))))) (node (node (node (node (node (lf 90119) (lf 3522863) (lf 9002902910864219226148) (lf 90119)) (node (lf 846763051944411276) (lf 7379508360984463310872) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1581247) (lf 963882476215320652) (lf 1581247) (lf 1581247)) (node (lf 6241820749) (lf 1098953083654111240) (lf 6241820749) (lf 6241820749))) (node (node (lf 9740205143286557491204) (lf 3440987) (lf 129756868476976) (lf 9740205143286557491204)) (node (lf 127555698213028) (lf 7527136358968959959068) (lf 127555698213028) (lf 127555698213028)) (node (lf 1035945575395639430) (lf 114359612325902) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315693605) (lf 1062963870664851468) (lf 7315693605) (lf 7315693605))) (node (node (lf 96217938911371) (lf 774708756708950046) (lf 1062968272603676742) (lf 96217938911371)) (node (lf 3691421747) (lf 117658348077086) (lf 3691421747) (lf 3691421747)) (node (lf 130305886822541) (lf 118758397141030) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449960495) (lf 107762206408726) (lf 7449960495) (lf 7449960495))) (node (node (lf 47832446984211) (lf 12885426211) (lf 47832446984211) (lf 47832446984211)) (node (lf 4362543159) (lf 7822239241346715402292) (lf 4362543159) (lf 4362543159)) (node (lf 12618104422856248672326) (lf 1071986464089030764) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 135255903944894) (lf 15972810800) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 972885282792177702) (lf 7158066364012550996100)) (node (lf 8191210140077751713934) (lf 109961363914776) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115624304824) (lf 13959913595) (lf 106115624304824) (lf 106115624304824)) (node (lf 15101321431) (lf 1153030365385375752) (lf 15101321431) (lf 15101321431))) (node (node (lf 13490135177) (lf 3285391) (lf 972886383511781432) (lf 13490135177)) (node (lf 1417261) (lf 123155772080156) (lf 1417261) (lf 1417261)) (node (lf 119310502125705) (lf 1062934734143586324) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047274567) (lf 8781388847497343172622) (lf 7047274567) (lf 7047274567))) (node (node (lf 10134659219) (lf 878297596391964716) (lf 135254427435126) (lf 10134659219)) (node (lf 93091568025198314593337380) (lf 7896026213243641315372) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12322920488879339945998) (lf 882806692436803640) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 111830139851395719213236274) (lf 140747555078166) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 118209782145171) (lf 117653516173379) (lf 118209782145171) (lf 118209782145171)) (node (lf 864792845495992472) (lf 954862082686828596) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 135804653068487) (lf 9002650693891923230728) (lf 135804653068487) (lf 135804653068487)) (node (lf 3178761) (lf 17181474884) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000375941) (lf 3293511) (lf 1071975469710950438) (lf 10000375941)) (node (lf 12148056197) (lf 711654508266242076) (lf 12148056197) (lf 12148056197)) (node (lf 55531042086981) (lf 1071941932593037320) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709890961617) (lf 9003074032256896827400) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 42334217805837) (lf 3219847) (lf 1153051259327840312) (lf 42334217805837)) (node (lf 846771849111306380) (lf 7822203200455068467230) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8560262142083443753096) (lf 13154345028) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15503777959) (lf 9076870019049658892302) (lf 15503777959) (lf 15503777959))) (node (node (lf 46731190509573) (lf 810743601377476654) (lf 1071986468182671468) (lf 46731190509573)) (node (lf 9002857885867424759956) (lf 8265105209906579554348) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309182611) (lf 1071964473856475204) (lf 16309182611) (lf 16309182611)) (node (lf 134706416615604) (lf 8707908120375079010326) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1261038683667218452) (lf 6420169582758764707864) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1548459) (lf 7896107283534492270646) (lf 1548459) (lf 1548459)) (node (lf 123709622493337) (lf 107761266884616) (lf 123709622493337) (lf 123709622493337)) (node (lf 3490073) (lf 15973679214) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4764917767) (lf 3490127) (lf 140750642249776) (lf 4764917767)) (node (lf 15503646887) (lf 783712102304301084) (lf 15503646887) (lf 15503646887)) (node (lf 8412670172895966150788) (lf 118757658820620) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876163) (lf 17181016076) (lf 1876163) (lf 1876163))) (node (node (lf 112711552835717) (lf 13087473688) (lf 1098997069488488516) (lf 112711552835717)) (node (lf 91277957943850287122169870) (lf 7822284265248361283614) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12249124496039062568972) (lf 16509788278) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1071986469458493610) (lf 9002839851673342902292) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 99516339626117) (lf 12080021539) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802102669463) (lf 8265006131814288850990) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510599237781) (lf 129756331729004) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986913337) (lf 107763280150566) (lf 7986913337) (lf 7986913337))) (node (node (lf 972878684850667656) (lf 86871619387416) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953559221) (lf 7896125303430559924288) (lf 12953559221) (lf 12953559221)) (node (lf 104576584825608356753915930) (lf 1153011673687425032) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3309861) (lf 17181884534) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 9003074047650059616292) (lf 1204357)) (node (lf 8117414155484147122316) (lf 98966247473176) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819226783) (lf 123158993305676) (lf 12819226783) (lf 12819226783)) (node (lf 15101305037) (lf 8560117987306438590472) (lf 15101305037) (lf 15101305037))) (node (node (lf 1188989885655097348) (lf 3318163) (lf 140753058463792) (lf 1188989885655097348)) (node (lf 127555698196616) (lf 105563585773596) (lf 127555698196616) (lf 127555698196616)) (node (lf 57729259986953) (lf 1071941932995690510) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906709733) (lf 936831195394785294) (lf 15906709733) (lf 15906709733))) (node (node (lf 14026924173) (lf 819744752982736926) (lf 140751985492038) (lf 14026924173)) (node (lf 16308936883) (lf 7379481350381815316524) (lf 16308936883) (lf 16308936883)) (node (lf 8707800064226900869260) (lf 1107976778201088038) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911023) (lf 127553416003606) (lf 16040911023) (lf 16040911023))) (node (node (lf 84023517546404981246148614) (lf 918844288233209928) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825639449) (lf 7379562419573154644020) (lf 3825639449) (lf 3825639449)) (node (lf 12618104422856248573974) (lf 140753327317100) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3187075) (lf 14497022008) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 3473729) (lf 936857585284857894) (lf 2483101701)) (node (lf 1368227) (lf 963853888912998424) (lf 1368227) (lf 1368227)) (node (lf 140750441906360) (lf 698134917183275016) (lf 140750441906360) (lf 140750441906360)) (node (lf 14967038111) (lf 1071971069651173384) (lf 14967038111) (lf 14967038111))) (node (node (lf 11476770955) (lf 3457393) (lf 1044949475108126776) (lf 11476770955)) (node (lf 59926672416805) (lf 7084324430306089467934) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912455598217) (lf 747682760361295894) (lf 114912455598217) (lf 114912455598217)) (node (lf 7986798663) (lf 118756785651726) (lf 7986798663) (lf 7986798663))) (node (node (lf 14161207443) (lf 878301994438541356) (lf 1099005866386817128) (lf 14161207443)) (node (lf 134702591025331) (lf 864785691690139692) (lf 134702591025331) (lf 134702591025331)) (node (lf 15101206733) (lf 1062950677531951160) (lf 15101206733) (lf 15101206733)) (node (lf 16577880275) (lf 9002839852772854530070) (lf 16577880275) (lf 16577880275))) (node (node (lf 118209782145159) (lf 14228414548) (lf 118209782145159) (lf 118209782145159)) (node (lf 499739) (lf 8265096207105371308084) (lf 499739) (lf 499739)) (node (lf 8191327264458147414166) (lf 7305577260705321746440) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3522827) (lf 129755660517446) (lf 3522827) (lf 3522827)))) (node (node (node (lf 13221666949) (lf 3424585) (lf 882806686598234160) (lf 13221666949)) (node (lf 125905692565637) (lf 86871887822876) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926681115941660810297348) (lf 698139315498287116) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9445746397716005191888) (lf 1153055654153191432) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 13758472331) (lf 810737553325326360) (lf 972886384317087812) (lf 13758472331)) (node (lf 8707709974640019669132) (lf 7084360459103108497438) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5167996939) (lf 1704091) (lf 5167996939) (lf 5167996939)) (node (lf 860233) (lf 91269397528596) (lf 860233) (lf 860233))) (node (node (lf 86321931657363) (lf 864786796906020910) (lf 140753864687732) (lf 86321931657363)) (node (lf 1499191) (lf 98967723868206) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 114362498113606) (lf 64327135043605) (lf 64327135043605)) (node (lf 134705476960436) (lf 1153051257046138902) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 101715094462613) (lf 7526974227183351070744) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564827) (lf 112162400469046) (lf 1564827) (lf 1564827)) (node (lf 1008925627905638552) (lf 127552476479496) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3473693) (lf 129757942218856) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208302727) (lf 3391829) (lf 1062958370958917680) (lf 11208302727)) (node (lf 8486322024707295297670) (lf 7379508363183486566428) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 56630687899719) (lf 1098963530625744908) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892547) (lf 1153012773467504652) (lf 1892547) (lf 1892547))) (node (node (lf 25840603750411) (lf 810737553593761820) (lf 9003074065242245660740) (lf 25840603750411)) (node (lf 131403384938639) (lf 7896107270340352737310) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082829) (lf 90170355744804) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315693613) (lf 1044949472692207636) (lf 7315693613) (lf 7315693613))) (node (node (lf 6641530511650192507012) (lf 864791194952532022) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135801968320663) (lf 918829986730311726) (lf 135801968320663) (lf 135801968320663)) (node (lf 134705007206597) (lf 17181573275) (lf 134705007206597) (lf 134705007206597)) (node (lf 206716105818168) (lf 127554489745446) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 253979) (lf 7527046284777389129752) (lf 253979) (lf 253979)) (node (lf 12685058205) (lf 12885540928) (lf 12685058205) (lf 12685058205)) (node (lf 1810587) (lf 936839991085285384) (lf 1810587) (lf 1810587)) (node (lf 3227943) (lf 140748494602276) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204359) (lf 3408183) (lf 114360349753382) (lf 1204359)) (node (lf 10551960982613777399830) (lf 8264961083723387158552) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11806208975238779568176) (lf 15033172046) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 14832738461) (lf 972885280778911752) (lf 14832738461) (lf 14832738461))) (node (node (lf 10268778631) (lf 3473761) (lf 140753461166128) (lf 10268778631)) (node (lf 7181033515) (lf 7822338307344378200092) (lf 7181033515) (lf 7181033515)) (node (lf 114912455614661) (lf 738675560972320788) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443613413) (lf 107761669537806) (lf 16443613413) (lf 16443613413))) (node (node (lf 114358739894408) (lf 900827138461597726) (lf 9003074066341757288518) (lf 114358739894408)) (node (lf 8929043885775664726162) (lf 8264925065921484406828) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 43435743043599) (lf 108862053597232) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449944113) (lf 747680004737122326) (lf 7449944113) (lf 7449944113))) (node (node (lf 87421443301511) (lf 13422362691) (lf 87421443301511) (lf 87421443301511)) (node (lf 101717107974297) (lf 7896071253637961613364) (lf 101717107974297) (lf 101717107974297)) (node (lf 122610110881991) (lf 140753864188020) (lf 122610110881991) (lf 122610110881991)) (node (lf 3260675) (lf 17181376568) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630618117) (lf 3178821) (lf 1153030367398641702) (lf 4630618117)) (node (lf 10773132750418740527108) (lf 8265105198911463276568) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 680003) (lf 738675560167014408) (lf 680003) (lf 680003)) (node (lf 193520556818524) (lf 1044953869933412360) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 13624500363) (lf 3252619) (lf 1107999869891428408) (lf 13624500363)) (node (lf 90673421238059478307651620) (lf 7822194193255813709854) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 119311039013001) (lf 1044920335768289302) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577798375) (lf 1153030365788028942) (lf 16577798375) (lf 16577798375))) (node (node (lf 15944596496403) (lf 918841537910636588) (lf 1099009164921700462) (lf 15944596496403)) (node (lf 101716973625493) (lf 105564659515436) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839167571) (lf 1107986673805738040) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 118761215672342) (lf 2007157) (lf 2007157))) (node (node (lf 7896026202252887867526) (lf 14362001475) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516123) (lf 7379562420672666271798) (lf 516123) (lf 516123)) (node (lf 9076798001593970114710) (lf 82472499068936) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293453) (lf 15570960488) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1006706695) (lf 3391821) (lf 1062950674377408560) (lf 1006706695)) (node (lf 10847144912193109418018) (lf 7084324429206577840156) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 112713432342661) (lf 738675560435449868) (lf 112713432342661) (lf 112713432342661)) (node (lf 1153045214564909264) (lf 90169349013516) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 10537246853) (lf 900827138058944536) (lf 1062963874422947908) (lf 10537246853)) (node (lf 26941189316623) (lf 98966650126366) (lf 26941189316623) (lf 26941189316623)) (node (lf 15772246155) (lf 1769595) (lf 15772246155) (lf 15772246155)) (node (lf 7449976939) (lf 14496727060) (lf 7449976939) (lf 7449976939))) (node (node (lf 117108525670547) (lf 11678277678) (lf 1153055660595642472) (lf 117108525670547)) (node (lf 65424633159703) (lf 7822239238048180518958) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726246480931749908) (lf 1071965573368102982) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986667575) (lf 108862657576996) (lf 7986667575) (lf 7986667575))) (node (node (lf 119309428007063) (lf 6346391613663047041048) (lf 119309428007063) (lf 119309428007063)) (node (lf 855787295240175770) (lf 117659958689846) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 778333) (lf 17180983304) (lf 778333) (lf 778333)) (node (lf 3440927) (lf 130857722298476) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355835527) (lf 3359063) (lf 14497218608) (lf 13355835527)) (node (lf 12416508041) (lf 7896017197248293535772) (lf 12416508041) (lf 12416508041)) (node (lf 98531217821732469624815622) (lf 698140415144149006) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925283) (lf 1098955282677366796) (lf 1925283) (lf 1925283))) (node (node (lf 43433863667727) (lf 918841536836894748) (lf 118761216065606) (lf 43433863667727)) (node (lf 1071961176664260750) (lf 7822338308443889827870) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510062301381) (lf 118758262923300) (lf 121510062301381) (lf 121510062301381)) (node (lf 130307833233612) (lf 1044953870738718740) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 7822230220957683957892) (lf 12215148598) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076626847213796245654) (lf 11677581358) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9002984002601856041108) (lf 134154915373172) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1007723) (lf 135251071254566) (lf 1007723) (lf 1007723))) (node (node (lf 1302683) (lf 7084333434206809341976) (lf 1302683) (lf 1302683)) (node (lf 4362592303) (lf 117660629778496) (lf 4362592303) (lf 4362592303)) (node (lf 1728715) (lf 1153012773199069192) (lf 1728715) (lf 1728715)) (node (lf 3391789) (lf 972885282657959972) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1335435) (lf 3522871) (lf 140748628820006) (lf 1335435)) (node (lf 855771350710796430) (lf 7896071238244798824472) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1441187619047669808) (lf 85221547401228) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6510338079) (lf 936857583271591944) (lf 6510338079) (lf 6510338079))) (node (node (lf 10268778629) (lf 3162467) (lf 8560172056890246201400) (lf 10268778629)) (node (lf 11745452171) (lf 10469621788) (lf 11745452171) (lf 11745452171)) (node (lf 119311039013063) (lf 882790749048438804) (lf 119311039013063) (lf 119311039013063)) (node (lf 16443547813) (lf 129751902421006) (lf 16443547813) (lf 16443547813))) (node (node (lf 13959790728) (lf 10603749406) (lf 127557846040680) (lf 13959790728)) (node (lf 64325255864341) (lf 7527082324569524437036) (lf 64325255864341) (lf 64325255864341)) (node (lf 61028197523471) (lf 127553751547952) (lf 61028197523471) (lf 61028197523471)) (node (lf 202317522337840) (lf 118757322522646) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 118207768879239) (lf 13691543628) (lf 118207768879239) (lf 118207768879239)) (node (lf 12953526453) (lf 8265042163909842763828) (lf 12953526453) (lf 12953526453)) (node (lf 119311441649815) (lf 6051171642093026263048) (lf 119311441649815) (lf 119311441649815)) (node (lf 3449251) (lf 127556503011396) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9463472261) (lf 3342661) (lf 1098992669428711462) (lf 9463472261)) (node (lf 88255274414894044026257412) (lf 6420178592157042720796) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1728707) (lf 891797947497889800) (lf 1728707) (lf 1728707)) (node (lf 23623114844) (lf 140751984984072) (lf 23623114844) (lf 23623114844))) (node (node (lf 42333143932939) (lf 3473785) (lf 1108004267937939512) (lf 42333143932939)) (node (lf 103915460010125) (lf 6715398556030482104350) (lf 103915460010125) (lf 103915460010125)) (node (lf 7969930299079227113608) (lf 11141341222) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911047) (lf 1062968268845580302) (lf 16040911047) (lf 16040911047))) (node (node (lf 29139004497941) (lf 11543085091) (lf 1062977069904658536) (lf 29139004497941)) (node (lf 134702859460757) (lf 112161729380396) (lf 134702859460757) (lf 134702859460757)) (node (lf 16309199059) (lf 118760410406980) (lf 16309199059) (lf 16309199059)) (node (lf 7852433461) (lf 1044953870872936470) (lf 7852433461) (lf 7852433461))) (node (node (lf 13745439023113) (lf 15033172035) (lf 13745439023113) (lf 13745439023113)) (node (lf 1007667) (lf 7896071254737473241142) (lf 1007667) (lf 1007667)) (node (lf 123709622509769) (lf 1153003977105915912) (lf 123709622509769) (lf 123709622509769)) (node (lf 3195157) (lf 16510484598) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1543626759) (lf 3359055) (lf 114362363183152) (lf 1543626759)) (node (lf 12282355879) (lf 94568469331996) (lf 12282355879) (lf 12282355879)) (node (lf 8412670172896167502018) (lf 882790748511567884) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 106994141370981130044981282) (lf 14496661516) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13758603405) (lf 954846689523949592) (lf 140751448604740) (lf 13758603405)) (node (lf 34637770711055) (lf 8264961087021922041886) (lf 34637770711055) (lf 34637770711055)) (node (lf 59929625468997) (lf 15838699628) (lf 59929625468997) (lf 59929625468997)) (node (lf 15906726059) (lf 135249863294996) (lf 15906726059) (lf 15906726059))) (node (node (lf 117108525703317) (lf 864790088797028387) (lf 1153055660998295662) (lf 117108525703317)) (node (lf 93696104703966975552176150) (lf 7527136368864564609070) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311307530389) (lf 14497218715) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577781943) (lf 129753378816036) (lf 16577781943) (lf 16577781943))) (node (node (lf 828746454143238280) (lf 7526983234382605828120) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362575901) (lf 8265042170506912530496) (lf 4362575901) (lf 4362575901)) (node (lf 778315) (lf 972867688592605192) (lf 778315) (lf 778315)) (node (lf 3178789) (lf 135255903092846) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7305658333200028598407) (lf 3490135) (lf 134154378182704) (lf 7305658333200028598407)) (node (lf 15637880997) (lf 7527091322972686172188) (lf 15637880997) (lf 15637880997)) (node (lf 1035945575462789314) (lf 85221681004558) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1876069) (lf 972886380558991372) (lf 1876069) (lf 1876069))) (node (node (lf 11745222795) (lf 10940022812) (lf 1098992671576195142) (lf 11745222795)) (node (lf 4362477615) (lf 963857187447881758) (lf 4362477615) (lf 4362477615)) (node (lf 121510062301325) (lf 91269867372582) (lf 121510062301325) (lf 121510062301325)) (node (lf 1067481769849749676) (lf 9003074038853966594068) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 47830836387863) (lf 900827140743299136) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737953558581) (lf 123156980039726) (lf 35737953558581) (lf 35737953558581)) (node (lf 47834326425623) (lf 1071984265065775208) (lf 47834326425623) (lf 47834326425623)) (node (lf 140753999085790) (lf 1703984) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 10478164998020038606868) (lf 7895990173451506008088) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4228243487) (lf 116561655005256) (lf 4228243487) (lf 4228243487)) (node (lf 1810525) (lf 114358336487432) (lf 1810525) (lf 1810525)) (node (lf 3359023) (lf 1153029267752779812) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3211569) (lf 1062968270321975332) (lf 77978150488493595035746308)) (node (lf 990878240020267148) (lf 810731501045317656) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819292335) (lf 13690847308) (lf 12819292335) (lf 12819292335)) (node (lf 6241820701) (lf 140746615554056) (lf 6241820701) (lf 6241820701))) (node (node (lf 1188989884648439812) (lf 3473755) (lf 130856380121136) (lf 1188989884648439812)) (node (lf 127554490237064) (lf 864776895597117468) (lf 127554490237064) (lf 127554490237064)) (node (lf 1646665) (lf 118757658837006) (lf 1646665) (lf 1646665)) (node (lf 7852564549) (lf 8707908114877520871436) (lf 7852564549) (lf 7852564549))) (node (node (lf 96217938911367) (lf 878296495940796446) (lf 1071975471858434118) (lf 96217938911367)) (node (lf 7717969971) (lf 123155906297886) (lf 7717969971) (lf 7717969971)) (node (lf 130306960629901) (lf 1044926383417786406) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449927759) (lf 108861718052886) (lf 7449927759) (lf 7449927759))) (node (node (lf 30238650327047) (lf 12886237248) (lf 30238650327047) (lf 30238650327047)) (node (lf 3825655833) (lf 7896026217641687826484) (lf 3825655833) (lf 3825655833)) (node (lf 12617996332616565440534) (lf 1099008061853302892) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 17248821441) (lf 16509747248) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1089541) (lf 3375425) (lf 8707745999584586399782) (lf 1089541)) (node (lf 303139) (lf 7822338305145354944536) (lf 303139) (lf 303139)) (node (lf 1153027620231151800) (lf 129752774959212) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1843423) (lf 118761215557640) (lf 1843423) (lf 1843423))) (node (node (lf 1006739467) (lf 3375473) (lf 8560181064089500958776) (lf 1006739467)) (node (lf 26941055131685) (lf 6420241643651337650206) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147913) (lf 1071941933398343700) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047274535) (lf 1153011674090078222) (lf 7047274535) (lf 7047274535))) (node (node (lf 12013707411) (lf 810742494416699427) (lf 17181638864) (lf 12013707411)) (node (lf 93091568025198314593337364) (lf 8264961094718503436332) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12322920488879339913230) (lf 891813891691561016) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577896691) (lf 936849887629606934) (lf 16577896691) (lf 16577896691))) (node (node (lf 100615985488007) (lf 1335374) (lf 100615985488007) (lf 100615985488007)) (node (lf 516157) (lf 963869282075787316) (lf 516157) (lf 516157)) (node (lf 135804653068439) (lf 81372987424776) (lf 135804653068439) (lf 135804653068439)) (node (lf 3211529) (lf 13960265798) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074117765) (lf 3342663) (lf 9003074048749571244070) (lf 11074117765)) (node (lf 15369412773) (lf 7822131141761518780444) (lf 15369412773) (lf 15369412773)) (node (lf 46734412128261) (lf 1107970729612066824) (lf 46734412128261) (lf 46734412128261)) (node (lf 141302345474265) (lf 1153051256106614792) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 9887797121270128132100) (lf 3416479) (lf 1153052358839484472) (lf 9887797121270128132100)) (node (lf 1062952877763674276) (lf 7895990176750040891422) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1663051) (lf 13288824902) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 1153052356020912142) (lf 1908841) (lf 1908841))) (node (node (lf 46732801187861) (lf 878300895061114926) (lf 140753327816812) (lf 46732801187861)) (node (lf 9002839869819446395028) (lf 117659287601196) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8929188018558074372242) (lf 1098986071620747332) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 134706416484532) (lf 1153049058022850582) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 10330428896601853558792) (lf 6641530511643681980440) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1548443) (lf 8265042165009354391606) (lf 1548443) (lf 1548443)) (node (lf 119311307448473) (lf 108860778528776) (lf 119311307448473) (lf 119311307448473)) (node (lf 3375389) (lf 16376332404) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4765048839) (lf 3539279) (lf 114362497417264) (lf 4765048839)) (node (lf 15503515783) (lf 7895990175650529263644) (lf 15503515783) (lf 15503515783)) (node (lf 1630279) (lf 1044920335097200652) (lf 1630279) (lf 1630279)) (node (lf 1876131) (lf 9002749775282748817420) (lf 1876131) (lf 1876131))) (node (node (lf 112711552966797) (lf 878288799225069596) (lf 140751985475652) (lf 112711552966797)) (node (lf 96218744414351) (lf 7896071241543333707806) (lf 96218744414351) (lf 96218744414351)) (node (lf 12249124504285601153036) (lf 2097307) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1941613) (lf 936857584076898324) (lf 1941613) (lf 1941613))) (node (node (lf 117108525670533) (lf 12080930868) (lf 117108525670533) (lf 117108525670533)) (node (lf 100617327796375) (lf 105564793733166) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704738771141) (lf 130855843618926) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986815033) (lf 108862791794726) (lf 7986815033) (lf 7986815033))) (node (node (lf 972878684850651272) (lf 6420241640352802766872) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953559213) (lf 112163071557696) (lf 12953559213) (lf 12953559213)) (node (lf 1827037) (lf 747672308155727880) (lf 1827037) (lf 1827037)) (node (lf 3326245) (lf 1153012775078117412) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335429) (lf 3506485) (lf 1153052357497307172) (lf 1335429)) (node (lf 1302559) (lf 7084369463003828371480) (lf 1302559) (lf 1302559)) (node (lf 1564847) (lf 963886874261880910) (lf 1564847) (lf 1564847)) (node (lf 15101304989) (lf 9002839845076273135624) (lf 15101304989) (lf 15101304989))) (node (node (lf 10268778631) (lf 3375457) (lf 1071986461069115440) (lf 10268778631)) (node (lf 1400875) (lf 7822320292945868685340) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 1107970730014720014) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443580645) (lf 8781325797102559870990) (lf 16443580645) (lf 16443580645))) (node (node (lf 14026924169) (lf 878301993499017246) (lf 8707908146763358076998) (lf 14026924169)) (node (lf 12282388627) (lf 7527055302971760164908) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898132620) (lf 140748629696550) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407344877742) (lf 129752439291926) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 87421443301523) (lf 109956397858883) (lf 87421443301523) (lf 87421443301523)) (node (lf 4362543129) (lf 7527136372163099492404) (lf 4362543129) (lf 4362543129)) (node (lf 119311441748167) (lf 1099009161364930670) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195139) (lf 129754720993336) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630585349) (lf 3506497) (lf 972886382303821862) (lf 4630585349)) (node (lf 1400995) (lf 10201186328) (lf 1400995) (lf 1400995)) (node (lf 565315) (lf 698136016694919176) (lf 565315) (lf 565315)) (node (lf 1826975) (lf 1098992667415445512) (lf 1826975) (lf 1826975))) (node (node (lf 13624254603) (lf 3482023) (lf 1062963873617641528) (lf 13624254603)) (node (lf 59926672416781) (lf 7379472335485979164702) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107668906181) (lf 882790749182656534) (lf 128107668906181) (lf 128107668906181)) (node (lf 7986798631) (lf 140747018207246) (lf 7986798631) (lf 7986798631))) (node (node (lf 14161436819) (lf 864785697394393132) (lf 1071986467645800556) (lf 14161436819)) (node (lf 134702322573477) (lf 7822284272944942678060) (lf 134702322573477) (lf 134702322573477)) (node (lf 15101206729) (lf 1062950675384467512) (lf 15101206729) (lf 15101206729)) (node (lf 16577880243) (lf 936857584211116054) (lf 16577880243) (lf 16577880243))) (node (node (lf 6715326495144419672198) (lf 14227767363) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1007677) (lf 116560312827956) (lf 1007677) (lf 1007677)) (node (lf 9076798002144061571222) (lf 936830095480487944) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3178765) (lf 135253218738246) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221798021) (lf 3457353) (lf 891813885987192880) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 6420241642551826022428) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115943859833552900) (lf 698140415009931276) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1013431976714764496) (lf 9002650696090946486284) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 95118293049483) (lf 819744752580083736) (lf 1153030369411907652) (lf 95118293049483)) (node (lf 1062952877763625100) (lf 7527082316872943042590) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5302214667) (lf 1704059) (lf 5302214667) (lf 5302214667)) (node (lf 15638257865) (lf 9932505108) (lf 15638257865) (lf 15638257865))) (node (node (lf 99516071190675) (lf 900827139535339566) (lf 140753998905462) (lf 99516071190675)) (node (lf 31339772698647) (lf 7084369475098456277038) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544200348022960848916) (lf 118760544624710) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2023543) (lf 91270471270436) (lf 2023543) (lf 2023543))) (node (node (lf 119307280507029) (lf 7895909108658213191704) (lf 119307280507029) (lf 119307280507029)) (node (lf 1466539) (lf 12214452278) (lf 1466539) (lf 1466539)) (node (lf 977398781112287384) (lf 129751499767816) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3522845) (lf 130857453863016) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355786375) (lf 3424597) (lf 1071965570347876400) (lf 13355786375)) (node (lf 12416508069) (lf 7527082315773431414812) (lf 12416508069) (lf 12416508069)) (node (lf 56630687948871) (lf 1107970729880502284) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892515) (lf 891789696731316236) (lf 1892515) (lf 1892515))) (node (node (lf 43432789794827) (lf 878300893853155356) (lf 1153051260133146692) (lf 43432789794827)) (node (lf 855780147877691534) (lf 8265042151815214858270) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130305886871749) (lf 828752501791981604) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315497005) (lf 1062963871201722388) (lf 7315497005) (lf 7315497005))) (node (node (lf 7822122132367603810436) (lf 864791188510081078) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7010591510958326464662) (lf 7896125293534955274286) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002018649834406084) (lf 127557845606504) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 206716105719864) (lf 129753513033766) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 221203) (lf 774702704026288152) (lf 221203) (lf 221203)) (node (lf 12684992669) (lf 7896161332227578953792) (lf 12684992669) (lf 12684992669)) (node (lf 1827027) (lf 972868788104249352) (lf 1827027) (lf 1827027)) (node (lf 3309863) (lf 7231952429390097743908) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335431) (lf 3424567) (lf 118758396264486) (lf 1335431)) (node (lf 10551960982613777399822) (lf 100065759117336) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11806208975238779568176) (lf 117661971955796) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1008927826794610844) (lf 8707745983091911983112) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 10268778629) (lf 3490145) (lf 1108019656671526960) (lf 10268778629)) (node (lf 11745468587) (lf 7896125283639350624284) (lf 11745468587) (lf 11745468587)) (node (lf 119310502125765) (lf 747682760227078164) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906676933) (lf 13959806990) (lf 15906676933) (lf 15906676933))) (node (node (lf 114358739894408) (lf 107212987547678) (lf 1153051260267364422) (lf 114358739894408)) (node (lf 1482805) (lf 95669054717996) (lf 1482805) (lf 1482805)) (node (lf 61028197556239) (lf 13959913520) (lf 61028197556239) (lf 61028197556239)) (node (lf 7315726385) (lf 7305658333195195957270) (lf 7315726385) (lf 7315726385))) (node (node (lf 100615985504407) (lf 13423370312) (lf 100615985504407) (lf 100615985504407)) (node (lf 12953526455) (lf 8265006135112823734324) (lf 12953526455) (lf 12953526455)) (node (lf 135804653084887) (lf 936825697433911304) (lf 135804653084887) (lf 135804653084887)) (node (lf 3293443) (lf 108864805060676) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483200005) (lf 3195205) (lf 118761215803430) (lf 2483200005)) (node (lf 10773348927599370608674) (lf 117657945423896) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1614019) (lf 747682759421771784) (lf 1614019) (lf 1614019)) (node (lf 193520556818524) (lf 1062968268442927112) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 7453250302387237781643) (lf 3408249) (lf 1044953873154637880) (lf 7453250302387237781643)) (node (lf 90673421238059478307651596) (lf 7895981169550786134046) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128107132035209) (lf 1071941933532561430) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257863) (lf 118761215606798) (lf 15638257863) (lf 15638257863))) (node (node (lf 29139004465171) (lf 94568939372588) (lf 1108016364176457838) (lf 29139004465171)) (node (lf 134702591025317) (lf 7527172396562072010796) (lf 134702591025317) (lf 134702591025317)) (node (lf 7718215763) (lf 140749837656120) (lf 7718215763) (lf 7718215763)) (node (lf 7852679253) (lf 1044949472826425366) (lf 7852679253) (lf 7852679253))) (node (node (lf 7896026205551489900678) (lf 14362894422) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1007679) (lf 7527136373262611120182) (lf 1007679) (lf 1007679)) (node (lf 123709622509781) (lf 6124994647185017716744) (lf 123709622509781) (lf 123709622509781)) (node (lf 3162383) (lf 15839395948) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1543577607) (lf 3457357) (lf 1107986671322202160) (lf 1543577607)) (node (lf 10847144907794593103878) (lf 7527046286976412385308) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 117111478853765) (lf 747682759690207244) (lf 117111478853765) (lf 117111478853765)) (node (lf 1153045214430691536) (lf 9395634188) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 11610988677) (lf 918841536568459288) (lf 1071971073677705284) (lf 11610988677)) (node (lf 61026184060967) (lf 7084369466302363254814) (lf 61026184060967) (lf 61026184060967)) (node (lf 1053954476615417994) (lf 15570526312) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 109412288176133265261412394) (lf 127553281785876) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 117110136283283) (lf 11677491246) (lf 9003083094431732973676) (lf 117110136283283)) (node (lf 93694038668630720082395158) (lf 7896026214343152943150) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12544308438262509764628) (lf 1098987171132375110) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16577880279) (lf 13959987236) (lf 16577880279) (lf 16577880279))) (node (node (lf 101715094446217) (lf 6641539518842936737816) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548349) (lf 123157516910646) (lf 1548349) (lf 1548349)) (node (lf 761939) (lf 6125057697579801018376) (lf 761939) (lf 761939)) (node (lf 3473695) (lf 134156257230956) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208417415) (lf 3408215) (lf 127557308317744) (lf 11208417415)) (node (lf 15637880999) (lf 8264952078723155656732) (lf 15637880999) (lf 15637880999)) (node (lf 127008023060679) (lf 10403037198) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990851) (lf 140746883989516) (lf 1990851) (lf 1990851))) (node (node (lf 9961448981879698046982) (lf 107212853329948) (lf 1044949476047650886) (lf 9961448981879698046982)) (node (lf 1071961176664227982) (lf 7896125284738862252062) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130306155323589) (lf 1044925283906158628) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307833233580) (lf 1098997066267262996) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 7822230220957885309060) (lf 12214362166) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9076653869361651826838) (lf 7896161322331974303790) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002017000365523092) (lf 135254427000950) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249001711) (lf 17181229094) (lf 17249001711) (lf 17249001711))) (node (node (lf 1269907) (lf 7379481339386699038744) (lf 1269907) (lf 1269907)) (node (lf 4362592287) (lf 123158187999296) (lf 4362592287) (lf 4362592287)) (node (lf 1728667) (lf 828737101985349640) (lf 1728667) (lf 1728667)) (node (lf 3457325) (lf 8781532974780047196196) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1597579) (lf 3359035) (lf 936849888703348774) (lf 1597579)) (node (lf 999886538786652302) (lf 105563317338136) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1441187618913452080) (lf 90170356359204) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 6376054863) (lf 972886380290555912) (lf 6376054863) (lf 6376054863))) (node (node (lf 1253513) (lf 3309923) (lf 8781532985775163473976) (lf 1253513)) (node (lf 15772016811) (lf 8265096193911231774748) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035271) (lf 891797948303196180) (lf 128107132035271) (lf 128107132035271)) (node (lf 15369543845) (lf 130851414065166) (lf 15369543845) (lf 15369543845))) (node (node (lf 1204243) (lf 13087522846) (lf 129756869296236) (lf 1204243)) (node (lf 64325524299813) (lf 7822230229749414133804) (lf 64325524299813) (lf 64325524299813)) (node (lf 12322920488879339946054) (lf 129752774836272) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 202317388120112) (lf 1062931982679670806) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 118209782161559) (lf 13690830915) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115288703129) (lf 109963242962996) (lf 106115288703129) (lf 106115288703129)) (node (lf 135804250415255) (lf 6124958618387998687240) (lf 135804250415255) (lf 135804250415255)) (node (lf 3482023) (lf 129755526299716) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000343173) (lf 3162439) (lf 1107999868683468838) (lf 10000343173)) (node (lf 12148121765) (lf 6641539521041959993372) (lf 12148121765) (lf 12148121765)) (node (lf 1613893) (lf 114359612276744) (lf 1613893) (lf 1613893)) (node (lf 123710025179345) (lf 8707908112678497615880) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 42334217674763) (lf 3506553) (lf 140751985377336) (lf 42334217674763)) (node (lf 130304812884133) (lf 7084333437505344225310) (lf 130304812884133) (lf 130304812884133)) (node (lf 8560226109437932765320) (lf 1269808) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911015) (lf 1071975468100337678) (lf 16040911015) (lf 16040911015))) (node (node (lf 46731190542357) (lf 11544059948) (lf 1071984269159415912) (lf 46731190542357)) (node (lf 134702322458773) (lf 1008900880974069804) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295916691) (lf 118760410144836) (lf 14295916691) (lf 14295916691)) (node (lf 134706483601589) (lf 1062968269382451222) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 31337759301653) (lf 15033983072) (lf 31337759301653) (lf 31337759301653)) (node (lf 94905178124558540946620442) (lf 8265006136212335362102) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 123709622509721) (lf 90169080578056) (lf 123709622509721) (lf 123709622509721)) (node (lf 3277077) (lf 2097360) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2617368583) (lf 3408207) (lf 118760409694256) (lf 2617368583)) (node (lf 11745419399) (lf 6715398554930970476572) (lf 11745419399) (lf 11745419399)) (node (lf 7822338331541218279556) (lf 891797947766325260) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892581) (lf 127552744914956) (lf 1892581) (lf 1892581))) (node (node (lf 13758734477) (lf 10200834072) (lf 1044953873959944260) (lf 13758734477)) (node (lf 61026049777679) (lf 100066161770526) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 15973179502) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 17181081620) (lf 16040943819) (lf 16040943819))) (node (node (lf 99516071190661) (lf 864790095440904244) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407757334) (lf 864786791201767470) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704470319301) (lf 14497218683) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577650871) (lf 135250937036836) (lf 16577650871) (lf 16577650871))) (node (node (lf 972861642219094152) (lf 711652309242986520) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4094074925) (lf 109964048269376) (lf 4094074925) (lf 4094074925)) (node (lf 1007711) (lf 8707601867903835865096) (lf 1007711) (lf 1007711)) (node (lf 3195173) (lf 17181818990) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1122313) (lf 3539287) (lf 135253889826864) (lf 1122313)) (node (lf 15637717129) (lf 7896026204447548293148) (lf 15637717129) (lf 15637717129)) (node (lf 963880284776317062) (lf 828747553117241358) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047258181) (lf 9002902897670079692812) (lf 7047258181) (lf 7047258181))) (node (node (lf 10671480967) (lf 10469531676) (lf 1107999870830952518) (lf 10671480967)) (node (lf 4362477613) (lf 10603839518) (lf 4362477613) (lf 4362477613)) (node (lf 130306155323533) (lf 882796796832153638) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307430383788) (lf 1153051256911921172) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 47832447000599) (lf 918839882200645667) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772813337) (lf 7084369478396991160372) (lf 31339772813337) (lf 31339772813337)) (node (lf 65426781003799) (lf 1099005862830047336) (lf 65426781003799) (lf 65426781003799)) (node (lf 140753999085758) (lf 1769520) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 10478164998020038606860) (lf 95667712540696) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953575607) (lf 8265105225299742343240) (lf 12953575607) (lf 12953575607)) (node (lf 6510321749) (lf 118756382998536) (lf 6510321749) (lf 6510321749)) (node (lf 3408175) (lf 972886382169604132) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 1106053) (lf 3244337) (lf 140751985213476) (lf 1106053)) (node (lf 990895282651873428) (lf 7896017195049270280216) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12819292319) (lf 116561923440716) (lf 12819292319) (lf 12819292319)) (node (lf 6241755165) (lf 7231952413996934955016) (lf 6241755165) (lf 6241755165))) (node (node (lf 9740205143286557491204) (lf 3490139) (lf 135254426697776) (lf 9740205143286557491204)) (node (lf 1044936279761125512) (lf 7822284264148849655836) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57729259987013) (lf 1044920335231418382) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564517) (lf 1153049057351761932) (lf 7852564517) (lf 7852564517))) (node (node (lf 783713206178758790) (lf 878297595452440606) (lf 1098997069622706246) (lf 783713206178758790)) (node (lf 12282405043) (lf 6641611587432091074604) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898132676) (lf 1062940781927301158) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449731119) (lf 13959872534) (lf 7449731119) (lf 7449731119))) (node (node (lf 47830836371463) (lf 12885450816) (lf 47830836371463) (lf 47830836371463)) (node (lf 35737953542169) (lf 8264961099116549947444) (lf 35737953542169) (lf 35737953542169)) (node (lf 12618104422856248672278) (lf 1099008059705819244) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17248813248) (lf 2097200) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 872488965) (lf 3408193) (lf 8781532975879558823974) (lf 872488965)) (node (lf 319523) (lf 7896125281440327368728) (lf 319523) (lf 319523)) (node (lf 140750441922748) (lf 130852286586990) (lf 140750441922748) (lf 140750441922748)) (node (lf 15101321375) (lf 1044949471886901256) (lf 15101321375) (lf 15101321375))) (node (node (lf 80396297311661228071944203) (lf 3408241) (lf 1153030368606601272) (lf 80396297311661228071944203)) (node (lf 26941055131661) (lf 6641602572536254922782) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311039013061) (lf 10403102742) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449927751) (lf 972868788506902542) (lf 7449927751) (lf 7449927751))) (node (node (lf 14161191059) (lf 810742501865848876) (lf 1062977069367787624) (lf 14161191059)) (node (lf 101716973740197) (lf 100067101294636) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709085556937) (lf 114361558589496) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443662547) (lf 972878684648570902) (lf 16443662547) (lf 16443662547))) (node (node (lf 118208171532423) (lf 639043) (lf 118208171532423) (lf 118208171532423)) (node (lf 499763) (lf 12080234548) (lf 499763) (lf 499763)) (node (lf 135804116066455) (lf 6051198663690790535176) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293449) (lf 14497136710) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221601413) (lf 3375433) (lf 1153051258119880742) (lf 13221601413)) (node (lf 99517413499013) (lf 7895918118056491204636) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926090784102505085681668) (lf 140747891343368) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 141302345474257) (lf 9003083039456151584776) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 10537246859) (lf 3383707) (lf 1153055657374416952) (lf 10537246859)) (node (lf 1062944631225090188) (lf 95668115193886) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5302231115) (lf 13288562758) (lf 5302231115) (lf 5302231115)) (node (lf 860263) (lf 8707538824106122330132) (lf 860263) (lf 860263))) (node (node (lf 83417800140907063963435012) (lf 819750800632234030) (lf 140753462034542) (lf 83417800140907063963435012)) (node (lf 9002857884217955877012) (lf 123156845821996) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1744981) (lf 1107993270875504708) (lf 1744981) (lf 1744981)) (node (lf 1103514964915290292) (lf 8781713111068560949270) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1261038683667218440) (lf 6715317487938654404632) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1564851) (lf 109963377180726) (lf 1564851) (lf 1564851)) (node (lf 123709622395033) (lf 13959757832) (lf 123709622395033) (lf 123709622395033)) (node (lf 3391773) (lf 16510550134) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9597689991) (lf 3342675) (lf 118760543928368) (lf 9597689991)) (node (lf 100617059360903) (lf 95667980976156) (lf 100617059360903) (lf 100617059360903)) (node (lf 47834058006599) (lf 1062934733606715404) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925351) (lf 1153011673955860492) (lf 1925351) (lf 1925351))) (node (node (lf 7527046286980775231620) (lf 878296495806578716) (lf 8707908145663846449220) (lf 7527046286980775231620)) (node (lf 131403384971431) (lf 8265006123018195828766) (lf 131403384971431) (lf 131403384971431)) (node (lf 12249124504285601103884) (lf 2097275) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7315742797) (lf 972886381095862292) (lf 7315742797) (lf 7315742797))) (node (node (lf 117110136348821) (lf 12080144436) (lf 117110136348821) (lf 117110136348821)) (node (lf 135801968418967) (lf 7527172397661583638574) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311307415701) (lf 134154378502260) (lf 119311307415701) (lf 119311307415701)) (node (lf 7852597305) (lf 13960003622) (lf 7852597305) (lf 7852597305))) (node (node (lf 1269787) (lf 7084324427007554584600) (lf 1269787) (lf 1269787)) (node (lf 12953559197) (lf 954868679756595264) (lf 12953559197) (lf 12953559197)) (node (lf 1810643) (lf 6789149491433807593480) (lf 1810643) (lf 1810643)) (node (lf 3162407) (lf 891802890870849572) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597573) (lf 3522869) (lf 1153055656032239652) (lf 1597573)) (node (lf 10551816850382935736334) (lf 7527091320773662916632) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564831) (lf 14227767374) (lf 1564831) (lf 1564831)) (node (lf 14832804045) (lf 1153022668803866632) (lf 14832804045) (lf 14832804045))) (node (node (lf 1122439) (lf 3408225) (lf 1099008059235991600) (lf 1122439)) (node (lf 3154485291) (lf 109961632350236) (lf 3154485291) (lf 3154485291)) (node (lf 1477237857281687620) (lf 140747891392526) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 15638241477) (lf 91268994875406) (lf 15638241477) (lf 15638241477))) (node (node (lf 14026907785) (lf 864777994370547742) (lf 1153049061244076102) (lf 14026907785)) (node (lf 16308953267) (lf 783720898397323308) (lf 16308953267) (lf 16308953267)) (node (lf 8707854107422429315212) (lf 101165472088112) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449976937) (lf 135249997512726) (lf 7449976937) (lf 7449976937))) (node (node (lf 100615582834835) (lf 954873085252239432) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115288719541) (lf 864790089736650804) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804250415315) (lf 1108016360619688046) (lf 135804250415315) (lf 135804250415315)) (node (lf 3219847) (lf 134152767569976) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 3522881) (lf 8707755006783841157158) (lf 1409392645)) (node (lf 1466531) (lf 8265096191712208519192) (lf 1466531) (lf 1466531)) (node (lf 581699) (lf 698140414741495816) (lf 581699) (lf 581699)) (node (lf 1843297) (lf 1107999866670202888) (lf 1843297) (lf 1843297))) (node (node (lf 11476787339) (lf 3506545) (lf 1071971072872398904) (lf 11476787339)) (node (lf 59926403915789) (lf 7527046288075924013086) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595131529) (lf 891797948437413910) (lf 128106595131529) (lf 128106595131529)) (node (lf 6912794663) (lf 936849887092736014) (lf 6912794663) (lf 6912794663))) (node (node (lf 7748434236364146507923) (lf 900827139401121836) (lf 1099008065410072684) (lf 7748434236364146507923)) (node (lf 103916265447573) (lf 7896071249239915102252) (lf 103916265447573) (lf 103916265447573)) (node (lf 123159329734856) (lf 1071957876786708536) (lf 123159329734856) (lf 123159329734856)) (node (lf 16309182643) (lf 8707754997987748134934) (lf 16309182643) (lf 16309182643))) (node (node (lf 7895918115861830975622) (lf 14228676692) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516147) (lf 117659824472116) (lf 516147) (lf 516147)) (node (lf 9076770979996205891734) (lf 8707529810309797806088) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3195149) (lf 17181491270) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7231862348606289805445) (lf 3539273) (lf 114361557778480) (lf 7231862348606289805445)) (node (lf 1368103) (lf 6641602571436743295004) (lf 1368103) (lf 1368103)) (node (lf 117111747322053) (lf 10403020812) (lf 117111747322053) (lf 117111747322053)) (node (lf 1153045214564942040) (lf 1152999579327774732) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 112710479093899) (lf 864780748853870616) (lf 118761216049220) (lf 112710479093899)) (node (lf 1433647) (lf 810734799580200990) (lf 1433647) (lf 1433647)) (node (lf 15772262603) (lf 1769499) (lf 15772262603) (lf 15772262603)) (node (lf 15638241481) (lf 108861583835156) (lf 15638241481) (lf 15638241481))) (node (node (lf 117108257235091) (lf 918841538044854318) (lf 1153051262549065832) (lf 117108257235091)) (node (lf 65424767508519) (lf 7527091332868290822190) (lf 65424767508519) (lf 65424767508519)) (node (lf 12544308438262509879316) (lf 1044943975603830854) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7986896951) (lf 11006246948) (lf 7986896951) (lf 7986896951))) (node (node (lf 101715094462601) (lf 8264843990133075312664) (lf 101715094462601) (lf 101715094462601)) (node (lf 1466523) (lf 116560447045686) (lf 1466523) (lf 1466523)) (node (lf 1008925627905540248) (lf 134149546344456) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3359007) (lf 135255500439656) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10134610055) (lf 3490133) (lf 1098987168514752560) (lf 10134610055)) (node (lf 11208532105) (lf 810733700068573212) (lf 11208532105) (lf 11208532105)) (node (lf 47834057990151) (lf 140747891376140) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990891) (lf 114358604922892) (lf 1990891) (lf 1990891))) (node (node (lf 25840603750407) (lf 878301993364799516) (lf 1153052359644790852) (lf 25840603750407)) (node (lf 1071961176664260774) (lf 109961766567966) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 112713566560397) (lf 882795697320525860) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307900154029) (lf 1098992668220751892) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7822230220957885309074) (lf 107214598160438) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9076653869361651925158) (lf 112161863598126) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8117540287063797563540) (lf 127557845344360) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 206715971502136) (lf 130853024677926) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 221195) (lf 7895981166252251250712) (lf 221195) (lf 221195)) (node (lf 864795044384964764) (lf 116561118134336) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1827019) (lf 8707610875103090622472) (lf 1827019) (lf 1827019)) (node (lf 3326247) (lf 7305739405685070168100) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597575) (lf 3473719) (lf 1098969576328527910) (lf 1597575)) (node (lf 86441664369572064459407374) (lf 7527136356769936703512) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1441187619047702584) (lf 123159530176596) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510338135) (lf 8781532959386884407304) (lf 6510338135) (lf 6510338135))) (node (node (lf 1122437) (lf 3514795) (lf 140753863868464) (lf 1122437)) (node (lf 11611234443) (lf 112160655638556) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147973) (lf 85222083657748) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676901) (lf 14496677902) (lf 15906676901) (lf 15906676901))) (node (node (lf 13959807116) (lf 954849988058832926) (lf 1153052359779008582) (lf 13959807116)) (node (lf 31339638464533) (lf 6715425585324827770924) (lf 31339638464533) (lf 31339638464533)) (node (lf 61029271330887) (lf 13959651376) (lf 61029271330887) (lf 61029271330887)) (node (lf 202317522370664) (lf 828744798566744086) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 118208171548823) (lf 954875276826345539) (lf 118208171548823) (lf 118208171548823)) (node (lf 106115288719513) (lf 105565196386356) (lf 106115288719513) (lf 106115288719513)) (node (lf 122610110881943) (lf 8707493781512778776584) (lf 122610110881943) (lf 122610110881943)) (node (lf 3326211) (lf 13960249412) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630683653) (lf 3227973) (lf 1062963872409681958) (lf 4630683653)) (node (lf 10773348923200854310916) (lf 123155503644696) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1630403) (lf 85221278351368) (lf 1630403) (lf 1630403)) (node (lf 193520556818524) (lf 1071975467697684488) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 1155085) (lf 3424633) (lf 1062968271664152632) (lf 1155085)) (node (lf 130303739125925) (lf 8264916051025648255006) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668906121) (lf 11007123492) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257831) (lf 1062963870799069198) (lf 15638257831) (lf 15638257831))) (node (node (lf 46731190509587) (lf 107213927071788) (lf 140753461969006) (lf 46731190509587)) (node (lf 134702591025301) (lf 109962706092076) (lf 134702591025301) (lf 134702591025301)) (node (lf 102158438002440724053245970) (lf 891820488761327684) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679221) (lf 1098992668354969622) (lf 7852679221) (lf 7852679221))) (node (node (lf 7896026205551422750854) (lf 15033172003) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 417835) (lf 864791189248278582) (lf 417835) (lf 417835)) (node (lf 119311441764553) (lf 7305586267904576503816) (lf 119311441764553) (lf 119311441764553)) (node (lf 3244303) (lf 15973613678) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2617319431) (lf 3490125) (lf 140749836845104) (lf 2617319431)) (node (lf 10847144912192639614982) (lf 774704903049543708) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125908377247941) (lf 85221546786828) (lf 125908377247941) (lf 125908377247941)) (node (lf 843877) (lf 108861046964236) (lf 843877) (lf 843877))) (node (node (lf 13758472325) (lf 83568118751256) (lf 1098992671441977412) (lf 13758472325)) (node (lf 61026184060943) (lf 7379517371482252951582) (lf 61026184060943) (lf 61026184060943)) (node (lf 1679437) (lf 15570264168) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 129752305074196) (lf 16040960235) (lf 16040960235))) (node (node (lf 86321931657349) (lf 13087653934) (lf 1153052362329145452) (lf 86321931657349)) (node (lf 93696104730989123407855654) (lf 100067235512366) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311307530437) (lf 1107994370387132486) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577880247) (lf 14496858148) (lf 16577880247) (lf 16577880247))) (node (node (lf 119307280490633) (lf 6715326495137909162008) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362575925) (lf 7527172407557188288576) (lf 4362575925) (lf 4362575925)) (node (lf 761931) (lf 6789140484234552836104) (lf 761931) (lf 761931)) (node (lf 3490079) (lf 135255768875116) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355901063) (lf 3424599) (lf 129756331606064) (lf 13355901063)) (node (lf 15637733513) (lf 98966515908636) (lf 15637733513) (lf 15637733513)) (node (lf 118210990497927) (lf 738675560569667598) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990819) (lf 8560117989505461846028) (lf 1990819) (lf 1990819))) (node (node (lf 9961593105863866925062) (lf 954852741669879836) (lf 1062963874557165638) (lf 9961593105863866925062)) (node (lf 35737416622125) (lf 112160789856286) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912724033677) (lf 1062939682415673380) (lf 114912724033677) (lf 114912724033677)) (node (lf 1067481769849749676) (lf 9003056024455457079316) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1237015) (lf 13087719478) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 116559910174766) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002018649834291348) (lf 17181638779) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17248936159) (lf 12348489776) (lf 17248936159) (lf 17248936159))) (node (node (lf 1269899) (lf 783709903281045528) (lf 1269899) (lf 1269899)) (node (lf 4228309039) (lf 112163608428616) (lf 4228309039) (lf 4228309039)) (node (lf 1663131) (lf 882780298319101960) (lf 1663131) (lf 1663131)) (node (lf 3506477) (lf 9002893903664964468772) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1335443) (lf 3391803) (lf 1153022670817132582) (lf 1335443)) (node (lf 999903581552459926) (lf 900803493592891416) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 141300197744825) (lf 91269867986982) (lf 141300197744825) (lf 141300197744825)) (node (lf 6376054815) (lf 8707754990291166740488) (lf 6376054815) (lf 6376054815))) (node (node (lf 13490135177) (lf 3342691) (lf 1153029269094957112) (lf 13490135177)) (node (lf 15771984011) (lf 116558702215196) (lf 15771984011) (lf 15771984011)) (node (lf 114912455614601) (lf 114359612375060) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892455) (lf 135249460641806) (lf 1892455) (lf 1892455))) (node (node (lf 1543675923) (lf 783720896249823267) (lf 130856380924014) (lf 1543675923)) (node (lf 64324987297813) (lf 98967589650476) (lf 64324987297813) (lf 64324987297813)) (node (lf 12322848423038629232654) (lf 130852286480432) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7986913395) (lf 1098960780235505686) (lf 7986913395) (lf 7986913395))) (node (node (lf 100615985488019) (lf 13691805772) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416622745) (lf 7822338320538517733428) (lf 12416622745) (lf 12416622745)) (node (lf 135804116164807) (lf 972855593964519432) (lf 135804116164807) (lf 135804116164807)) (node (lf 3547567) (lf 130855037943876) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 3211591) (lf 140751448358950) (lf 11074084997)) (node (lf 11611185285) (lf 7084261378811794538524) (lf 11611185285) (lf 11611185285)) (node (lf 46734412161093) (lf 118757658787848) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345490649) (lf 1153049057083326472) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 24740957888517) (lf 3539321) (lf 8707908139066776682552) (lf 24740957888517)) (node (lf 130303739076749) (lf 7527055295275178770462) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262138234951729288) (lf 12349300792) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577781959) (lf 1153049057485979662) (lf 16577781959) (lf 16577781959))) (node (node (lf 46732801155093) (lf 11543273516) (lf 1099005866923688040) (lf 46732801155093)) (node (lf 6936804533563976614036) (lf 11543363628) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309215443) (lf 1044942876092203076) (lf 16309215443) (lf 16309215443)) (node (lf 134705544077493) (lf 1071975468637208598) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 31337759301641) (lf 5829873772398985314328) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564861) (lf 105565330604086) (lf 1564861) (lf 1564861)) (node (lf 119311441666201) (lf 91268592222216) (lf 119311441666201) (lf 119311441666201)) (node (lf 3162391) (lf 15571026024) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4764852231) (lf 3440975) (lf 1044942872669356080) (lf 4764852231)) (node (lf 15503581351) (lf 7084333436405832597532) (lf 15503581351) (lf 15503581351)) (node (lf 8412634141899923931268) (lf 114359612309516) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925349) (lf 129751768203276) (lf 1925349) (lf 1925349))) (node (node (lf 95118293049477) (lf 10939990040) (lf 1062968272469459012) (lf 95118293049477)) (node (lf 91276186993368266130636814) (lf 7527136360068471586846) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12249124504285601153092) (lf 16509747227) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040943787) (lf 8707601874500905631764) (lf 16040943787) (lf 16040943787))) (node (node (lf 117108257235077) (lf 900827139937992756) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107957911) (lf 7822284274044454305838) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510599237829) (lf 127557308735592) (lf 121510599237829) (lf 121510599237829)) (node (lf 1112522164304265398) (lf 17181212708) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 972878684850667668) (lf 7895918115857467949080) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4094074909) (lf 918839882334961728) (lf 4094074909) (lf 4094074909)) (node (lf 680011) (lf 8781388844198808289288) (lf 680011) (lf 680011)) (node (lf 3227941) (lf 135256305746036) (lf 3227941) (lf 3227941)))) (node (node (node (lf 40133852209159) (lf 3359067) (lf 17181573168) (lf 40133852209159)) (node (lf 15637880969) (lf 100066027552796) (lf 15637880969) (lf 15637880969)) (node (lf 1035937878814244998) (lf 882790748645785614) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047258149) (lf 1153030365653811212) (lf 7047258149) (lf 7047258149))) (node (node (lf 11745222791) (lf 13087506460) (lf 140751448621126) (lf 11745222791)) (node (lf 1369129474381430828) (lf 116558836432926) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 130306960629957) (lf 891803996086911014) (lf 130306960629957) (lf 130306960629957)) (node (lf 1957999) (lf 1153055654958497812) (lf 1957999) (lf 1957999))) (node (node (lf 30238650327059) (lf 105558351306816) (lf 30238650327059) (lf 30238650327059)) (node (lf 3825655861) (lf 7379517383576880857140) (lf 3825655861) (lf 3825655861)) (node (lf 52232641372183) (lf 1108013062084804712) (lf 52232641372183) (lf 52232641372183)) (node (lf 140753998954686) (lf 15570108464) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 85837127663780156267462668) (lf 6715425574329711493144) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953575599) (lf 117661166649416) (lf 12953575599) (lf 12953575599)) (node (lf 6510321741) (lf 1044909887320358920) (lf 6510321741) (lf 6510321741)) (node (lf 3457327) (lf 8707755005684329529380) (lf 3457327) (lf 3457327)))))))
set_option maxRecDepth 524288 in
private def p37239 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8260f88208a507189c32652818a761cc293fc22d052e008a436c05910d9496e8b9925aa4fb0d3c12b527b87fe108a93cc2cf0e1945263578471885e11c285dd1490ece42ea93bc42f00ca11ca93ac05700ca3882939c1d3035d49c61e283d1058549be11586bd0cf149b68c187a2a4d704ac2c88544a4cf02143eec7dd24b3230c3d248079166201a92bc5570bf121b62178471107b02143d8c83d11821e8a282c8b910d90cb634986f30dea0cb428184ff0eee1dd43bc92590f62141432685650e960f141e88ce10eca0b0c19a8d268a0b1a4c37986f5065a140c3bc9259078a0f443c3850524ad1ec627f85030d261ec492bc74b0aca33423d8c6930f621e1c32685650e8219a43938cd48f630fa41e885048e4f12b43684505a4ae46d2196c6930de614143c587790eea1c9c37a82a30e661b9437f832d07860f3414a82b70e1a19a435886bd0d761d043a18569067e499c8b987870b821ec4934c2fb1ef508ee11291c504751ec61bc87b10d962f72933d1730f0e17045b486cb24cd22de1f984148fcf0fcc20b479b8f3622da3d8c76f116e1e6c4548716889310b42244791918220f23c5c5eb0bee1422196c5050ef21dd439386930de61bd415184d7065a0b0c1f483e50236045c3a1874b0f0e019c33486750b6a170424091b90e1a0b3c17592671cb23d547b386a5044e19fc01882370fb61f7c3c587910fce1ec412a80030189499e72e8fa91ed63d647cd8fcf044e1ab403280310d1208dc8c28254a4ab089411b432d8d260af41e98729065a1d0a282c7770e4e1a4c37984f10a0a332c2fc92550ab21d02932c2ed0e19498e12e870ca4bf1ac436847278d261bcc37a916b0eee1de439381f5078a17ac2fa85f70c9a14243c380e3084645cc3a5856f24b70e840b547278ef21ddc34986f50de6496c278850505720b0432685f907a61e1c393842306561d0a92dc7790eee1a4c37986f524b619a4394925f0c16183c3c391730e9549868ec87dea4bf1de43bb864d0f0e0f9492ec70d052a0f4a92dc6930e821d0c30783e90c9a14243c385f30ade0cdc21152598d2613b427f87770bf21c9c2ae8740a4af0cd416152558e4e17e2929c3170cfe00d411c5251881e4902927c62d081e1e028c5c40723154936307844f0a11492e314875d0efd49260f583f902f2084a923c1eb07f603cc10a52458c6e1064921c895112e20b2920c1f3043d48fe312923e89cf0a5417944e389c6175c273523f8f0a100c3c0442b8b0e05d68e787d282df05bc0058174885310ac1df84288f1f012c22e478d800a1e3c3c6523d8dba1352241c07709051f0645c87c0890710dc2d386bf090548ee2068782a4731a3c22d52378cfe08da909c437242548d6204877c8ad715742b585f8a4670c3c1e952318c1e1432917c30706dd48b60258170a45700640d75229824606ca23ec43708f9489e249920aa44b10d4114804d0045488e29c85f8a443125c90a47bb91861eea90fcc8b0bf1487634e804d08bd20e64458838a437230c3ee52198e4a1d7a23ec59b093611f290bc49d242b1ad490552138b36126c2405211824a0f4a907c049067a05c23f2c5990ebd1e663cc87e4816b07dc05a520d886e11f2905c43708fd482635d92078d860bba8fec43723f9481611f80228f3f1f6431b879f113147c600c81b68f9f47c43e752038a3e48063ce87d4a3ff09ac35e86c10f0547f6361847ea3f708ac13551f9825206b28fbc123035947d6293864ca2d318348b451f387da081a42dc85b23e3231c44651ef82ca054c01151ed829e057c01142078c22081a8f5c60f0add47a609483d2a3cf1afc8f2c4370905478e1d091b4a3c310dc3618482a39307c48e451df84561b0c13551dd87ce109a8edc5390ae9476645987b0a38f07c48e351d78fe2228e463885a8f7b228c3de51d58e4a1d028e9c60b0a11203e3cf880ea3a3230c41a4873918e21ca430c7c7111d1e763ce88608fe723143f9487b912e21ea8e7c79b10ed473643d88971031472e40a88b910bd472630991c787ce08228e2c83911161f8a8e1c3e5235d45ae309916aa383202c45c87c8a37f1b5c37a4fcd9f961c447e651bd852a0bba8ddc6b30da146e634687430cd21b428dbcfbf0ece3e2a455c79d115546d61f28422a3670e842115171873a45c28d8c22d045e0f4a8d7c295059146b63f388c1106546ae26885f8a353209c20b51a787e2463a8d2c8270f8f23143e351a3847a0fa416151a187b22cda8cfc12b043d46764138809918a20228cdc439087617e28ccc5330a9d465e2998586a32b0c1c8c8519387b62a3a8c8c29507d20f4a3fdc3eb02b210723d0c209040a0fac0b843b7904a1e843fd881105c60edc1ac518f86060d628c6c39903c5462e0f98195043d462635891878d1a1b428c2c7db230723043f3482f8f3e20ba401c79f1005226e3c5889b0cb51ffe45687fea303231c3fd517f8246008a8bec1f3044145ee29c8570850f090c1435179904a45de46387ce8faf225c3eb51758bae148a8b9c39b22e30f8c211516f87d20b128b6c3b1056945ae0f880e522d30fb410451678c3218da103c1f102b6081a8b2c66f0cce07cc10f8197032a1d7a20ec1f1040d106e20e83a50835458e0f4860107b607ea8b0c1eb0c360fd4109515f814607928aec2fb0e0e1c6a31dc4cf0a0d18e631d85d30c71) (ReplayFast.packedGroup 6 0x1ae42d8489d80ba22ca3d0c1f10f410cb636b832c912f08ac8ff4895a36e3f12445c43526ad2226029933e910f015c9734885886a4b1a441c06526191aae21786aa908301944204881844a48da0fdc1e903f5083e0f5820e842b07ac10a4235844a08d2119c225046508e6112823883fb07a40fe41ff83d207fa223c42d088d1136216844c90630dec8d3421783d6085a109c1eb042508460f5821084b3089c12c4251844e0942239c42f08e50956113825484a7089c12940a79062029a40dc83110351f6641887d88f9b20c43e647b9912e1ee2437c8971129218e44b886e90af225c4314823912e215a3e1c8970f851e5e41187968f53208c3d4479591161e52421c88b10851ece44587b290ab22b442a484d915a2132425c8b91095202e45c880a8e47231439147ab918a1eaa3c9c8c50f250486462812090a7231442946d5918e1b5240fc8c7103d204646388108f5f230c3d7478991821e22391c8b10e451b5645086d48cb7227c32d487f913a196a2f1c8890bc5219e44185e2904322142f1481f90fe178a3dcc8870bc51eae44085e28a6f219c29b43bd90420ef23c9c81f077904863dc8120814f1eac05340058f2600123c4c78900091e563ca80048f2f1e5c00252d18d264b429afc66f0de94c6e0f8931aa6bb1aec23d531f80be4c7a9adc60d25054aee2da92baa5db01949764349886e0d22135c22b04d54a76114929c846f1a0c11b526b887649aa8a4c065229148f621c923ca48f1884923478f886a1e3a9acc3ff236911f603b847ca47310d491c521380ee484a8b4c1f122d104be0fa812e854308b415044d588721352101c1f1040508160f88204841707c4105424d8452093222ec43508b9118e21a8462890310dc2404313845e0c4a2a2c43b0a8908760f9821c844707cc111421b83e6086a22fc43508bd116e21a845aa6631afc998524b8812492a8efc07923bd487621a921ca6af13dc22f5355879a0f241b753538a7216a29a8c18d00450b3607c8022858f0b1c1e182cca69f04c40ef42c185820f4a9a6c06d26971aec9054375894610dc2cc8374a6131a549845195880a46523f7c8230fdd4d26268850c90ef178c43b85868dfb184c37e52b38d7e4aca9a3c88f10d723144354413a34a104a8f0c07923c14d1611382dd04a9112e216844a84af089c12b528b80ea08ac1b5928aa6871a4c8ea52d3844e4b4a9a0c5e310ef21dc45c8882a67f1a94973533d815a17e299dc07323c94ce636c85f8a66f1b5c3795305a4da02022d1c5a326094cd635a848524154b0e03b92c2a667156c2fc5331886e01dc2d38480a65f183c2b8532d8d6a11fe21b806d08fd1ed646087b4a62b074c98a532b8032041a974c68f25d14ca624286d0a64f189432852e98ace4ba2992c6b70da12076463881d07791c9e3478726a5f71ad497d52e7844e4b9a991c70d0cde1d7a990c68b01154c7e353851b08e14c76337870c90830d3497647b7880645ca252c4370d6a129423f45778ad217422b9c5730bce15da230c43508c103de07b87b710814c6e3088204a633197c386531787860bb23dfc8c10f7d4c2621a804726114c562ce836303614c4e197832907a549f6113927ca623047c0c552c38d6a10dc25092c2a61f19ac3368022a61b10bc1a986ab25da4b6696c8842a61710dc3458047092e4c26281845ea60f140427785f8a5f71a3c97d53058b3e17e2981c59d03654c063148780a5ff006407352fd844e015c93ec6ad24f9022e36b86f6811310341e940018112000404552fb892e1b4297cc42d005a112a97bc6d70e1948a60e59228a5eb096c38652e9886a4ba2967d2cf0de54bce3e387d0a4b30a741e94835a4b220d2978c20102e54bbe11386ad06a6095a974c04b25d14bb611386af04ad4bae207862d0efd4ba62568460a5cf0b4c12a52e5859e041a971c40f25c318b492052df8ace05b296ed1d1107d4b6e3af86b9247d4b6644587eca5af17bc28345978b2e4b562c885f8a5a70b5412a52d18dea4b3e33787408b631c2433c45af8b5e17b42d852cd80f247f2965c5b9259314e42d652c78e4a1a6433c52bd86a64af2355c6ab0b0211ca3d3c88b0f4d0dd635f806d09010dce1b983c706e9494e1129252a57b089c95e52c5880645c2459c22705a6095407a87eb0f6f22cc3db52c38b361202960c00b000e06b295fc007035d4af6352806104ad11ee21b847a869301cc23f434586920f041a252bb8c124ae6311864ca56f065c31585aca56b056c3088570a567166423d52b18a4e1d2a957c4a90d1e1b42956cb9725570f5c1ec8b1ea5531794953c4090efd06d67c581c11da506c60da80130361373e7f08f5f063e3b726d2cda51b9e0c7c6de52a587ea186c92252a3824605aa3a5c6090b8219323a2c74b0cc21d1237ec019019e1e8237cc6fd0cbe1be23fac8ad0fe94a8639d8bee8ff320c43fc529f851e0b8a94ec69d04994a6e392874284430f141df862704414a668f4929684d7101c205826aa52f18943265295880a0db2949c67700454a4609181aea51f1c1c75c4237844a00c41578236843f07cc2009173043e41e60918170a0eb41dc83c870f20e9467e0f9919f0bf14a160a99284a51b08ac945c6c104d54a263c28652a50f0ffc27351e9886a182430584628cab47a410f46538caa1794329481591722052942c6110839)) (q (ReplayFast.packedGroup 6 0x540628f94ff8f3a21e2a7ec62b032e4902a7dc407034a086aa7cc8610c6d53de10a87cf8f9e18e2a7ac5f30bde16b2a6dc79f042943462dc94da9c4f4344713848921e953ce36c84d4a9c70f6417b94e2a9e30f0c1df947184ba51c29f0c62927c153be34986f50cde1d22a76c69b049953ae12e8280a9d30e64130828085eb18a43bf42f185ea0f2417854e782b64c6aa5cc3eb2971539604e828aa9c70a3c15a54e18a66207aa6fc25b06e552f63ae94bc96ff0e241c18b7ea9bb1d343bf54db82b615baa6cc25b26ab4d5417754d78d220932a30c38928c153562068780a9a70f6417e8414a9a318343fd54cf81b60812a66c6230b7a1932a65c73b17f55326a048118a98f150409754c587fe46caa61c64f0bce16b2a60c2f9051e1bb406182b4a97f0a3c07982e2a97b06741b854bb90160c8aa5cc159040552de079942785c6509c29154b587fe45c2395c72b0a890a961528320a64f1e1499354b1a9620b8aa59c52f226152c63eb8800a8531824a1445db89ca176c31854af87860efc1e0825b05de1dd41b754ad8bfa18c28e4c0db239152ae14782f9056952a612d83990501529e26384e4a94b0e7c0f254a382ee528604e81daa93f188c328549d8c4a1e0aa4dc75306b15266133929485730ff415c5497872a108aa4ac631292721bc45e548f87ca523aa48c23d06120cfaa47c40308455236295860b0c99522606a9488a9170a5420682f2a91303240115487847a0a02a42c69508c1520e3a98830901f203c438548181ba046aa3fc4c709bd51f60bb81dca8f720543e954798d32117aa3bc60d083951ae1f6946aa8eb042c94b54738a7a04baa38c0ff05d951be3e68870a8db20bc45f546b8c1a507aa34c62101e6085aa33c3e5080646caa32c3e52885518e29c85aaa8c31cec3b5545f81b2080aa2ec4c70a4550663309418a8b7019c083545990de18c2a2bc3370e8951569008522a8a7189c8c55437881650daa28c6bf08f5511e1f29446a89f04ec0fd544d8d161bcca25c6670da151261a383cd0589511e2018785084d4c7691f86092852100c312877f25b74b6c35c931ca88b059c20e544387fe109aa20c3ff05e515662ac85f8a87f119c2c5543d82fa0d62a14c623285150ee1ee8603018650e60a281fea86f040445854358b8650ce304864ea8630e84214542f8f0a50b620191dca8571394a1281fea85316d4327542790062192a12c8550f95508e35f847ea84313542fc541f81b20822a0ec2990de5506e02588c2a83319bc37945698ad21d1278ac25b05d937a630682089b6f01dc9064db59e2a36dc03280631b6936de78a8de900c236da78ac05500ae016478a54178d124edaa0ac0530101504e0e093b50fba0002a08c69124bd45fe037917ea81f1abc12a540da4ce4edaa05c125062550260389396a41f15a4907532b80de4cac0db54078056499c9fa538da71a1e92a02c6250efd500e039934aa803011408d4aeb8a962baa40ed1d100ae089c016867d0f1a112c22484cd05b7180c291879d10410b6633f802b0d4a014c3d287a32436460c44082391112469c12b830307ba0b6416d881d0fe20ad293cd27904a94ffe334931c84670c5c11951cda39a161a9fec7ed090a1e9c04253fb8d0e0c7c04087dd04714fe6315917ca5e3010c97853f7808e11729fac67f276d4fce34e804d08c54fc61fe9170a7df02b491e53ed8dbe0a829f5c02d010d4fa601393e780a602129f2c123066605c29f1c5930b1a17e29f0c4e90bf11f863f08238a7bf124c44553dd8cfa4f5a9edc5670f1d4f6634784a91117011c44553d788961124301853327ab13949e9c85510414f4634393b6a77b1a3c9de52d38d524b4a9e7c07924414f363548886a78f0c649e353cb80ee48529e4c68908914efe35a93bea7871aa401393c2a78f1a1c11c53c5860e0dc23f0c7e102914f0e16e93c1810a49b412a53bf893a0d229dec49708bd4eee029931f0f62020a9dcc3fd22e54ede01882a924a94ed601b831704714ece030834d04ad4ec62828866a75f17942d653ad87d246ba9d5c191025d4ea62f6864ca74f20ec3cc8238a74b019435792d2a7471a2492a91c508954e861f28423273f0f2416444a580da12923f0c7bd0fc14e760ac83eb2737184c20e539990260d62288c787083e1e0a285c50b0bd214429cbc2eb0d7a47ea166c123059a4a42999c5430e5a04ba2b1c56326650ae61cb842281570ae436d80aaa72b0ff421253938c6a1eac44740f780be4c7c16b80f6a723048c916538f860e0cfa9c6d1d108914e2e14e8678a7131dd47fa53878cce1bca9c2c6df015702ac15053838802109a9c0c6b125ed4dfe20483d2a6fb1f1c8b1537b878608229bcc35f03654dde19b856ca6eb1aec8f253738c1215ba9b8c40f26df18b48be536d8c16141a442c6d711092f0e0aa812e95d71a142254ad795ae2bac0bc8bc295af05f40bd8ad6a6d70efc1bb536980824d9e347845ea6cb17bc328536387ce10729b0c309025d4d5e5b8818916a14cfe316821ca61b189c10e52d980da4832963c4d1016948de67885f8a3ff1e543f651b780ba4cfa8d3c6a504a9231e96c92ec918b1a2c368484580be1abc16988452291230e34a845e918310141b748b9818e008a459c4071163189c8be48ad8f0a10a2450c60d0409211642287ef04a9227e36184808b63) (q (ReplayFast.packedGroup 6 0x12d48c3498b9896314c62d83c50bd60f3c2fa8c6b068e15d44c540038006313a620c05903ee07cc08382eb18aa2ce63578d408007000c24bc71519a9000e1568499066a00941e283d1059217dc0f885eb079e2ce411882250d064edc3ed87e30f4e3104633850d000610bc02c940d0102122469c8d6700960d1c64f831f149e2c6c05d81330f11000e358807d004a000c242811528063262001c683276e1f8c3d387df23b20ab4a0693e90006031449b8c831a96125ca014c6796721a0c9db87e30f4e126419a802503ee07cc90b8cf7281a4fa402c80571902319c67f4cf78d62121464c848919ee4abc69d4cf78bd61ac42fb87270a1e3524654c6490a5d32661e282ad07a20b246a685f70bd61c9c2878d3709ba2cea620c683276e1f7c8ec82ad004a31040628003281a12148c44c418d0600946208c99090a12a424b940d00b2352a64cc4d7247215946ad8c958d624aba620c4dd0d1a1a0c35889370da2121424e940d00b234da59cc4990d620ab419a8025078a0f4416485f703ea17ac2fa81f7188232a491280490d22090c13d850f06362ce426e89371a4633f464d81c100ae02043d1918324fa351c39287470da212c42b74b398d622c6c8c384851672325464d8c9900ae1a041c5938d01012ce60f88a550bd617d40a2813b167227ac2e2856e863717ac2fb850f167613746918d4519360c6c58f4ca9855a0f141e882c919521ac42fb85eb1eaa2cec957850e99db20d40424ca98d62137467792af1ea9310624c8c41194707dc0f98c6785d6041a620c07d0221262e2a5831f1639253e90d880492630d84960492f83ea07cc0dc81c1037633b465483610359241630d94da9207240c08844998e22337219ac1f503ee0cd424c8229244a262c0118c41120a0ab468e49058bd617dc28783d103e20f2c6338d83120a0bbc68382d5129e030c474490584e21c4c6bc4499866a0f141e882c903ea0f2c0fb8499194630dc498890505de08ac011892f19ee34763888c6899ef1374695492f986e07c44738c6719ee03044974905986e07d40fb952d1a3a24146c18cf705aa00c4683822b125e008a482d52d03ee07cc08381f503ee24d41158023086a2412695c4350e22350a68ed52d03ee07cc63482d7020e312261bcc372a56319a651c499066a0f141e882c90bee07d41e585eb03ee143c21a802304560bbc48189352a5a30dc6958c66986f0aa41568cf6926b24d416b82d31a1124d62fb85f10bd617d463c82d5243d240e0fb81f3020d126619a83c507a20b242fb81f5079617ac0fb81f31a3a315c68f8ceb186e0abc2878435004608ac1778cfb2a5a0b740838c7a866b0f141e882c90bee07d42f581f703e60cd468e8c57131633ac1578c370a1e10d4011822b0cda240c67d8499046e344c3ed86af00ca460c12a82cf020e24d40798c7a986f33ac15781f503ee24c426e8d151a2210d4011822b0cca328c22f498b98ae34742fb81f50bd607dc11492250046143c688843709ba1a040198d131aa2262c22480a1107630dc3d495329aa3121c2448d1b04fa30da695cc551892314c16982ab2a590cd619a83c507a20b2469581f503ee310415582ad18a608a40118c5f055a10dc62e81f703ea0aac629922518b631546a880650d5e0434615802d091235026a8c6710cd60f441e592649a8307dc0f98107059e4f02644d26d010931061e283d1059207d40fb893d1282008a612c3db12670fd420b493183ea07dc4988933004524de62f84dd1a7124160f98937126624140798c7f09ba312219ac3c507a20b2469581f503ee319c6838335004608a4332866d19ee31046a084991aa2322461287e924364fd43688d78994712a42558284991308a405082850952358224cd20b0932125c1424c419a0e08a467b8c670cda505c3ed91831ac230946a8920b242e02841424c2583ee07cc357806518490cd61e283d1059234ac6838c670dfe07dc0f98435086e35046a880330d5e019419a8cf705521a2492a8c890fb50cd668384371aa2019435784351a8200cc33181f703e6093419a8d7904fa310424480850f4632268c18c25a5ce09549728c88866b341c21b8d5100ca1abc21a8d41006630941e881e703e20f2c243867d066a328c41c88430896112423884730c061364299861d0f56217429180e905a60bb447480c31245328e3f691b7191204346b04335886a350421b8d51090e1b146838065006631041448333066a02146518d850f4a47445754d2b83ea07dc11580232a5e319ca988cf704da09c46958d790eca362c3ba8d88aa6310d46a08033055224be4978d79086a35043448033086e354413b8c41091254c2497c4371aa210d46a08487110224bc3f180a10f4e3104a99c059010954be2f585f7086a143ca9782ab128154c602c940caa5f10d4a9782ad1266137467782710e2a34faa97cc5304e21c54632552d83ea07dc4918921004554ae1558c52aa5305ec1085527818607f2a92c25b07320a22a91c161073e0782a90c5ff018607f4a12950caa3f1a54349856caa3b0fc41aa84172a37205441455198dba17e2a8bc611016217e2a8ac601289d544e0d081a7004554462d785b30a72174219ec33d29d9543e14d82f2aa1b17fca53550b880e18ac0d49240aa1319a432e8746aa0f130c25d86b523c9541620381950435540e31581970439) (ReplayFast.packedGroup 6 0x17e4818c3d1a46352c02c9225197a317c02f8d5f03ea07dc1158b391eaa0aa413a8d27240e498401184351a7212246c5526180b2498402584891a71481e6938c9f240e08ce4c58232a4c30aa4042940d0f4a1a2490d8d390466498259cc90300be09c46af478ba5ca000c36b805f1206348c6af86b10e1a30f46a58059244a0f441e5878b05da2ce4680478b8006017c4818d5f07a20f143c5827105851e2e345932124de1e2a972c90300be357c00184851b0948960fa81f718a6489461652938d164cda939c68b237d49be21a86b103ea07dc115802308a61b42223c835088d348e481805f1abe17dc48185eb244214240018d2307a20f1413882c30df1348e6918903187947f6042926d25a5348e691890318bd348e691933523f949860258c9ea40f327c0e08d26a40b015c98292d2a3fb32f44818d2300061a2c21b85f707a207d41e285eb03ee47f428492070dae1bdc16182292409481e0138d0100ae02143d1918325a635928fed2211a45240e02f890319a946260fa81f100920ccc0ec816a9b271acc3c14d9198aa342467f80f718f1363692191669207240c0884c2d804e00b462d4903878a0f4448182c3185a07dc1e883cb03e6041c13882ee920730b40018d8d0a521a2c1e883cb12064c941774d8f998212246624b0b96160bf45ac4d8d8df2000a6c5c68928193626345944b0ded360693080c4985b000c6168d811a4535366a684891a75314e015802718a536063458d8101153616345925e9b031ac46acc5290da1348e02f8cd498771214244934b1a9d0cf6024833c985b017c6168cd498731dd46c04c2d80060f141e882c30d2e1b5c35886d10a521bca02fc00307a207d41e281f700be30b46918c39244a0b0c61a4c39890a4d2c61c848d091630fa61ccc3b090e30e2691cc3d00be30b4242848b1a96500c08a4d07987a123469c4c47866a327a616cd07197930ae3898d4289b30f441e581f703e6041c9038348879f1e94040405f997a07d40fb805f199630ac9128c2d004e0f3c6238c1f0d46016443680850f4a1e8c8e887911b06044430e81e701d21c4c6138d430cfa112c22482db8a66136416d4d078e263372623c3cf197a332c62183d1079607dc0f9849b24161b0c1778c45820e04420c5cc8b194a32d4444811f037634240c5834b23f5310e3898d709883014c02a8c85242631ca60fc7131aa50f3e66581f703ea30ac9128c1f187e017c65e8c2d004e000c34b83cf0932310434f86bd19fe015c6a0808519021e8c8c18888988319f436b80270e1a31043d291d10892135c3794c41804e4fa40428c8100ae0bac67f43cf8006332c6158c1f188207dc0fa92250d8a35341e7934a98831b5c34b82290be20f2c6208d4d086e1aec33c91e50eaa1dfa620c4991ab130fe69d84991a6d307e02f8ccb185630b401381f703ea48943518059010a1e8c3c88d830af2307c69d81f503e635243ba8d470eca1aac69192731959307e02f8ccb185630b401386a310da016404287a30f22360c30e87a523a219f422584490c0614cc26c81110dfe079c0fb81f301d2041c6a0852305d6217460f87aa985b07dc0fa922500061b946318c5b005a2cd46348499185a31743518059107a360a616c02d093230b462e4c2b999632f402f80030dca0f441e282c30e2630ac6318c5318d200ac24c8c5d0d46016404287a30f22360c6168c5b186b1a546c24c2d80b21a8c60d81e710da021430e87a518824744624851327b930ae65e87131996017c6158c2d00b2501c65b4c2b997a30ac24c8cdc985730ac6794c33a3fa0a12617c4a709ea159422d4c2d8d8a17dc2f885eb0bea48dca03871300ae014c02a8d5319fe3204657939706c20a2a615d4070e26015c0298d711a06328c6424b358e2632f202fccbd00be1c4c62140f7814a146c07b405f8006311c6838c39187e30ac65e8c3d0dae1b140fb81f3093230ec3518775188a30cc61a810725ee30b435e805f0d5611cc6178579166930d66c4806500be30d41758c2c9b1307d40f986ab08e630bc2bc81af2a4a06da619c0330cfa20fc8e8921b08924fd426b8c331ac31a5c3794d07997a000c1e881f5078a07dc34a922505861c4c8df8c42879f000c34b82290dae07d42f583cf0bea07dc6b084bf00461aec02486790eea15bc68387309b0b13d40454c8f80ae0212646cc8f0eea32326c1c05908e534d63ba8d349af335e46c68d910eea364a6bcc69326864cdc6c74d678dae49ba6b0c435086e12fa6a8c1f503e217ac2fa816d26ee05aa695c69518cd34760fa81f30b3606ba683c3d1078a4b443a28cf7848e0b0a64cc1f503ee19d49494c6b8d2a129c633c4f508bd31660fa81f7261d30de34584b10da12cd60fa83cb079e07cc0d781b703a60dba4c5c7dd0101000e0018cbc926f0dc48fd40038006336224cc49b26950cd602a81bb0101000e0018cd0863702940624003878a0f4416483350932000c6188937008233042f585f70082143c01e803f055a13744c58c9f09ba17ac2fb850f078a0f3c259934b166a32742438ca10d62461c1a3827f0635262e66584b326962cd44c58b1b998a121c66a498b83e2295401e803f078a0f3c04d827f13d60cfc09d8b1a926f17dc1e285eb079e30ac020803f007a143c61b871518ca262c6338937013609fc4f58c59067e0e2c58d4c678d62)))) (q (q (ReplayFast.packedGroup 6 0x21b43d287a323061e4465386a308e618742178cd90dae1bfc0f386ab0af630e48d392ed059e060c9378c291aea20746358d469873342c3ba8d0c9107353c6328d051966009c3578883010a35fc3d1926124dd1e2e66c86d7000603dc037807112be30e461e878b1a9e3414659888324de35fa3c5c95f1872000c028800718921fb43d38085000230b401380290372312c3c58c629893257c07b8c39187a336436b800300de01c49378c4919fe32bc95e8d569893000c07b806f00e2340465888831ad130f6001807100a20b3c61e8d4f19fe31248d34c3d8006014461e8c651a0a009c35793c0987b000c0288c3c9893000c02887ed0f4e02140138c4e987b317c68080271912469a61ccd5f0916352a132cc65189a3154636848b110503de4af826501ee353c6408d1318ba336460d93e90f46460c8db8cff0006312460f4c1b9a96121424693431a6d03de66c82650d2e257c0018051000e03dc24586a31872306c013808510da1e943d191d10f22314c63d8c3d0e26322a61ec07518e61bfc61e4c53800601d466c851b187a32d4624c6d70d7a498a61ec05119b21a5c3558c3d18a631246b88d3b18b71b5c27a86f298a735946b487751ad531260038cd918d6350c6a387751a9130f633e84490896135c2a38c4904da30f2624ccd90ece35e261ecd2f1a6a34ca60dc6a3091633640f38c1b18924d5c3d287a323a21e4423884730a2614646318c5f18d630b49ee8c5a9873000c0038cd9187230b40138c5f18d6318a61cc07d000601ec351848b00a217dc2f885eb0bea07cc04287a323061e442398579187231ec63c92d325da487c1a581b1191a02143d1918324fa32140e98c7c9873122c351800300a202143d1879108e615e48c187a523a20f2c1e882ed00fa01ec0038cd903e64c7c61c8d1f19f61b5c976834b24de06c4690927d1a32074c6874c39891633648db8d911a021b5c6818c6b0de633f426b8c358cfa112207bc00300a2001c66c8d1b18ca321c01393c3010a1e8c8c180f7196601d468288858d5e221a07bccd91a36321c6328003000e4f0c07b8d7b00a2009c04287a30f221aac61c8d7e84cb257c001805119b20f441e58c5312f602143d2921b110a099412e82ec910b353c6898c3d110233c2132c00300fa0a14132805118a633644af897b010a1e8c3c88885186a31dc9c694071a4530d697b8cd8910b000c03e828504ca01d40288c5319b2257c4bd80850f461e443d2921b002a346c67a8c65190e32cca0b940d01ee1aac69f86871af635fc4428d7c92f749c4001800712f630d424593c3a72e357a61acd4f091a352c69b8c35183d4e5e24584891ada31ac69f4c7798ee4c7c67c538d92f6344c63d8d1b1a3e1a849bbc51b10d946263ae85b292bf000c03e807912be0a12684c4931a552ce668d848d1a21257e1e5800300e60f4403c82ed00ee014403e8cd905124ddc02f8b3912be347c6888cfb18f6346c62b848d2785257e4af8d0919161c4c6434d09a6ae1e8c8c18cad11124f346bd4cad9a0a1c4c6844b3989264d0a4afccd9090a4d0c6169397167212344af8cfd195a46244448c9b0fda1e9c19a4b39a72e30b46328cb31a0a2ce4052938ca72f321c2468c7ea6ef000c03c807300ee01440038d1526ee320c242807d19b2357c6838cb118be3404a428d5b004e0294169856701ea327c3d18334a71b03d46b687a323120cd4650537780a201e491bc07700e6320c6588c5f1a024d5c01380a505a648da9abd3e9189d4d0e27a921ca66b364467d53218eba0dda987c6bd25ed4c160848002a5cb0b7428d9357158125360fa81f712994b7e0fa81f70ce219cc011526f8d721c32933c4850109498616792608fc31a1c18f87e0a4c3460c12a523781ea1e8a912c2d3037e0d34a0a926d04a1481e8c292548f6b07d40fb822b00f2008a32cc6890072499c92a40f5844e1ed48c1825504a203d432c817f0f11362e2e385bd08f532fe0038106993301c40834c759a2a35949698d00961745e420b497b9a36122c689495f891a34ea4a8c7f51055234e1e585f10f011e2e0fa81f125bd017e35d92f68007017c050800300be332c63383d1078a0f2c3c589510586090411f823d0dde08a413e827918b2326433c843708462c6c4af897b197e02741c388d292a3000c02f8ccb197a07d40fb895104521a5c01f826f04fa0934011843718ce0f441e5810d18ea0bb48b98b1b19760b4c58549518006017c6658c67198232f402f8ccb0f16313c26b8033196e0aa4a0b87df23b20c6c4a84d2780721a24693941692a3043463a478b80be025c0fa81f70f162536331866500451e2e001805f07a207d41e281f71b16008c338894d04fa1e2a4a6c1f703ea362c011867100061bdc0fb81f51b16008c21b8c590006017c6658c67197a0f441e283cb058609bc903894d1a6e33f491282ef1a86043416a895118fd481e1e883cb240e10dc6a78d0507a20f2c1778d7b021a0b5464389518a3625424a6c43707a20f2c91b82ef021a24d44a68487183d48de62c922587a20f2c903c10d05da4bda6c5c00307a20f1411486730f15319e34a80410956319a58dcb1b1981349e8e284489a471c4c6344c3d8bee17c42f585f518ba0aa491b4b39990e0b4c682490399d20b4c63b478b85861bda02fc3d1079607dc0f989030f16017c17781070229) (ReplayFast.packedGroup 6 0x1efc0f3802d03e207dc15f888301cd079e02c87bf01ee33640f881f7120624bc0f3889b09fa042c07382a3057e02143d1879118ee196463f931f1a85079e497890300b21efc07b878b03ce02143d1879119064c7c6b241e784e208ac05b81f503ee01c4011843500b202143d187910f4a47440f38d65184634e47aa86a727921a244368473098e145c9eb493584b606da3c5c78b1a0124be4818cd901ee1a2c36b86f30dea13f415182bf1eaa336428184fd125d24c632c8cb6925f016432c8d389207000c66c80f7120624bc03780710d621b5c02c80850f461e448c1870d059e503c65586ab187124be35886d707a20f2c93286b10dae498c00149039206016404287a30f22460c65e80f7126224bc49a86570d4e31a4a06827118ed24d643689351aca12c46b849358a36320c2588c849263016404287a32306000c038893125a634042588d02926301f46b884b10235240e66c80f71b0a016404287a3230632f43458903264a24be2329335126a503a481c059010a1e8c8c1800300e233749698cba913712a4695488989ae30a2443c68b26511efe003800301aa035c37c8cd88f17015c12780850f46460c63a45f19a7212246a542d98d124ed2132c6b50d16060e24e86d081ef01f466c80f7030612149848b3904ca122c2468d07110634dc16c8007008a30ca16cc43719b207c40fb87b501ce33f408582a3057e1a9463f8cef110e00ac8c2888084cb060c07b8cd9090a4c2459c807d03e207dc69f84891a9e357c21b84fd04ca1ed449842659ada357c2448d4f005a12141e883cb000e010c61d8ca11af6136464382f300a6099404092050f4634143df86c3113e477c909857906964c446594265837206ec68e8cb2831708a402280228307335407b807d19b207c40fb8265086e060c012802d005600a43da88830f16039c444895e8307099407b8cd90306062c16c892f031610dc23287b5008e30fc69c42d981ee09940c1843705b21ed40238c2b1a210b6607b82650306336416c88891aca1c4c68a42d99a2233f42f8805705b20212444c69527bd0b6668889351135062e66c8883016e079c0f881f7000e014403c807301ce222415f8d0919de02146108cfd05b231fa0c1c26501ee33641e881f1079607dc0c1818b000e014403982ed111213f402f80e705460afc042865919d6240c44d48899a2a2224680418b8306099407b8cd9031624be59a8d0100ae24ba59ac3d10796017c4bdc10b05d924be352892e9113320c6448888925f33641e883cb00be3504176418b8306099421b80f700fa062c67d8d1500ae24bc0228284925f336427e81f503e207dc01180e704520a8c32c8cea831717c449a818b00a6021444dc7a32306469c65645f181d2062e38985f0830703dc13284370f6a0114021807919b2060c64b8c93193e1c4c27e8ca5194631c4029865905461be20c1c265086e1ed407b80450cfa01e403e8cd9166a1e943d191d12436460c3df889b08962bac0c18ca30232336424c8cf31ae6220434982a30115060e03c84370f6a011433e892f008601f41e881f10796060c17991df05160e641b0818b19d6345468c8239093605144e4418b8d8625ec03c8713188635940c5849b0af2227a0c1c0e90be21c4c0c14b358d8601e4042805312f6328c59a85f092f7014c6208c828be317dc2f885eb0bea487c0858d64925f24bc09f82389263039c40ec2bf05091e2e6778c9b0d2e0afc12683330511099607b82650f160094016802b19b207c40fb888301ce0afc7aa8cef18d633ca3c5c81d19b224c402c80850f4a47443c5889b89ae226a3c5c059010a1e9490d91d119b21b5c05b81f103ee039c15182bf11021e2c67786950de524c666c81f103ee352c27e810b01ce320415182bf00a633c404287dd1101207666c86d701aa035c40e489b986a220a40ec0450086011c05b81f3103a1e94042800100b2015c02a81b91a6e32746788cff195e19f4a0989311a49207666c921b103a326c677867f04721bdc18f86931a8920768e88cd90f1632745758d550d261bda3c5c67d085a079c02c86a3010a21b43d1879108e625ec3b88773183a089444d426581ee1e2c40e8c1f016e33640f381f103ee0164351886d010a1e943d191d124361e442398713184e306c4bd8d4304ca140c4408c298546039a4bdc61d0cfa25ec2244c1b984e187405b81e7008e01146a18cf90cfa4f244bdc4c727ad257e15f8f54910713f42818d38903b3364012802d00561c4c132c1f103ee350c1328cf88f1703dc66c81f103ee060c9c68025005a00ac6888ceb04cb140c15f80e68307042c68a40f7800603dc0388265030632b467d4183800603dc038826519b2257c3c588830306009c6918c5683071a940018051010a1e8c8c191a703060b54689870710d9060e00180510d4a02143d1918304ae1e443d2806f01d2001c03e8cd903ce354c65a8c271ae210bc43684730c3a15ec0c1811b18d620746a148838006014468d8c651a0a35ec01391fc8f17000c003897b0f164f0c6a7478b8916306a132c95f0006001c66c878b04ca25ec9cb8c1b1a9d099607b8cd90dae000c037807112be0144441826518ba33fc6578027010a1e8c8c191a7257a0b3c9378d5684cb000c028895f01ee01c40378cd90dae1e2c4418007185209943ba8c6e98531a8c0748027010a)) (q (ReplayFast.packedGroup 6 0x4d4602180450689357e0218d5ea66b183c91140af815e4fb24a8c95126314cb63a9943ca65315042fc531987b21062988c7d326171f040e15305867e1a6c1a14cfb851e33ea67accf507a534ae69582b4a5ff1a5c8df4d5b82ba356a978c61d114621cc29185df0b0d0dc61838370a5cf1d7c65252df880245f2967c62b0352088a67dc70719f54af63a985330312161a95ac30718e9364e3588d92a56715042d552a7a34a105a94ec7530a6610ae30f842aa51b0a5416252718c0a49c293cc60507b649c609e81faa4cb019c03582eca4c70664a4c5261890e386a91bc30706d932ce0348cb2a44b3b840dd8f229ec34904037917c9d233d8474882dd1f05487e3a08340a3fb0f3416151a78d6630da644c61119114346365871aa17715142fc50b98a8a546278ac0690365364620091729b1f4214840870f210533f62068cfc9b0b10f42a64d7f81be0b0a1b8c1a906e135f60bc83589af705dc92041678c22059a6bcc3f10702105a6bac7871f0d35ce3c38f929a1718b42078d0a9ae30f341a34d6d8eba1e0a6b4c70b247533f6385870919f93596365876e92a32544a714d5f84860cfa6adc2430689355e206870b05de1b046524b3984b62ce26aac15d067d354e37f874d1949353e0e992408e3b1b2c38e4d4d833611dc2d74d4b898e119c4814d498bce17cc2874d4782c20c2469c4d45845e33fa6a1c5fb0ff5350614c83d299f3064c9a840e581ca33e269fc40f01d24dba69cc18d28e534de2dc8539256934d60fa8309232134ce2df81e29a0f04146834d2f8f0e4baa695c7f50f95349642b882c9a4718b48c54d218e820d0a68fc15102c6008a68ec7410689346e1e682ee9a2b469420c4d1387ea0e345858c1e9a2345e410a4d0faa264902686c6d70589342e44b807126dd342632e931899e30f4c14c870c94670f341e183d119e12786519818913c1341e08180229a0b05340114adba482467c0d94a1394262f440bd8ada9a0722ac4154d018f8620b267fc309004533f61f4919123620c2c33c4cfba48e0feca584cf98c26082a650c75b194133d626784d1054133ce02384c299e346c49c583d299df0fd41f88ada99d7469420d432787a60c9c1614ce986160f4a66ec6610cba1d7a655c3e91955335603a8896998b2c2c9244cc1808e118a65dc019036532d693792ea9967019c99f4cb1966a4642657c0af054132b6975926f249d32ae162832707a53296316840f0f05059e0b3820a99471c2c33c4ca18eae19e261fc611187d327e30f8214993b0fd410a4c9b905e106264bc38d082d324e0bb949a98bf0fac62f4c8d8312187c1094c8b8be6141a644c3e902ce03941054c87848a0a2a642c44f0ae5320e1f5841c990308f41454c7f806a4fea63ec057244931ee0f8951698f30f84a9046fd80121bf263bc617232d220e343888298eb1024a5e4c73812653a2638c53921a131be30f9528866b00a419a4c6d87be513a635c03927451c8e09493788dab017497345378ee61b520f7c4330a6d07b63b88722824307b409040a783de029a624c3e1189131a601c93c898cb0194a074c6387da507a62fc61128891aae21b92b280c7018c3554c5d880222c23b2d0bb0ec21d9485c4c5787ce081a498c69712611ed621b87b498ab12bc9b4489f80f2227a629c04d2539313e20094fc989b1034385825f2379312e2ff86369893181ca934c478c0e104ca934c438c0e105c8d29526988318041ef863510c2545261fc41d041202a48f74c3d84b64a5261dc625254d30e606c94b89867036ca734c2f82f24582616c787249d30ae30b8c298c0218d2613c38d083510ae215821298470f241df82c498430fac1034c1f8c3e05ec1094c1d880a3c5260dc4c70c06178a59cc195080e0db259ac3cd078208f41624aeb80e24a324afc613041124c602282bf049913fe27684ff0bf10d763498d6686b70d741d7835a84d709ac92043b987760ee4410492f875a0eac41049038c3a14cca8085848403010c10092ff25e1231602b91a6911312bc996488780721a24225418b83ea07dc0c54883863e08e23dfc695185d195e037810681ef03dc32b8c308f170e8414046a780ce4c1232bc08f0006043c66545f18d1200e4575831f274d145e3578065230649e20f3c0390d124f2422584d70a8e4b3a0c1c0390d12495207bccd9030603dc0f386b7110d079e66c80f7030612146c28cd90f7e060c0f380f70a2e353444d8d5a8a2f33640c181e7090a03dc03e85170be24c24974800300a204540378c750fda1e9c32b80270052312a32bcc471961145e66c87bf0306079c07b889b1b1d079e0c1848519b203dc35a88c48307336407b868b0a2e079c35a81828a2f145c0f3c1e71989145e28b87bf01ee336421b87b52616220c3c58889198210dc3da81f703ea008c11486a703e200b404287a523a2350432b844909ae039c15189308d4f1a9c67e488980ae32ea3c5c4370f7e1ed43c5805700a631e23c5c3cb086e1efc3da83d105da220c96f851701ee336498586b50e1a1e2a353c1f103ee33a435388890cb1220e28b80f719b24c2c21b87bf0f6a0f441e5805100e60bb43c586b525ed1e2e69c8c75005a3222353cce919fa00ac67693c88a2f079c65e87bf0006014400b8d4b0f6a48da0f3c0f703ce009c0148517185a312c9748c628a2f079c0158cb719b2) (q (ReplayFast.packedGroup 6 0x4dc4920818d1a0d585638c88ab1125584e20b9611a48618e2b07c37b0829583643d88bcac173ecc7d296098d6a11eab03c3590eda1c4c1d38414ac0b57bc31c551787ae545aa2ac0f328a9417e1ef81faa0b3417c246848b20b14af630f92bc89b3500c26c46fd83e21bf2affc3db2bfd54061cc95009ab70e7c6ad4d39829e34e2441c035110554561f293828a870f7ca8a43118622150aaefc3d101ee1b941e282c8aa6b00ac7aa40f580b603d20f3c69303cd0b3603782cc988f0f84623508588aa2f0c011504387b6577a80ac1f52a6912062cd84809d7b58140734ea7a02a3a9c75e82d51d55405682190852029581600c816cac07180447f560187c207f2affc3e1166557f6008800701cd57ee6248b20abbf4a9c0fe53ab829a4eaa86ed05b1bf61224832506987ea307a660c30b0e7a1cc2240c07709011b8e2818cc0853f0a7c371505fa0be12248344e33a1ba384caef8e32abf337fc6fb84871bf157de2f985e90ae157d61f081faabe713747bc55f1878e0efc1a055efa486106aaf6c4dd1cb157ae093816cabc308a4af055e987c649ea0b3c3eb02cd2f0e29e8bc2abcf14f40db456186161582af2c48d219d310e1f08c42abc7347c20e55dd87b607f286ed5dd21ba122488055e1845a0b12aefc4871c395776245848d2195576e2fe89aeabb31b9407b53ab8a824eaaaebc19d246d3a0e15582a91d05575690e845b0f1e1a641a255d38d1e1182ae8c5fd17dd573e8bc9318952718042ff85fd152557362ff85fd133156e611495b8ab97090c02755c99abe039aae3caab189228faae2c0d70045570e183840906d92f0e1848bc2a7570c249d555c1836204ba3cfc61b0f3e0842940c6010bfe2a5a2b0c73d250115662b08558ab7f32942079331248156f630085fd153d56ee05081189a0b010c68255b984560a02adbc7c7189156d6879911b09163892a24c3e9289156ce34a845a99831a54660430f88121d5c18755b1800617e2ad7c3db07b2296aad6c61b0f3e084a688c3f51a214dfe183937eab57185c31a55a983ba0ccc0f155a780de01c491b55a58bfe2bdaad1c5ff17c956862998b40ab3f0fac0f88cffa36233fc1e9559d80da04627b7c2d705a63dba821c2d705a6410a842c2dd2109566e334865d0e81487e114822f243d257e06d895ea43f19dc332921eab330fac0f8866f195e33a2acbc383155156561f993191571564e2ff85fd180d536e30d83f529b54c161a187251a434c146904cbb802232eaac8c6750cd61d7aac7c61118c55636009800702e5469662491a526311d1e33a86630e8d562e04e8118aa931cecaa4558982f64c4460f555d8e665572509c7452a86425a4f0c9e1142535f61fc8d7cab0f1a6c3a15543aa862ec2638c61118e156163ee9254ab0718441044b01872a0e6c18949e196022782ac0c6630de535fe11f8d7eaaff037c0ab8202aafb0e8c7c9557b86c60e8aab8c3672ae155e60e79240aaef08bc00f8015035e0ddaabac2830502028c36855738c525352ab8c1290e5955be1cf824301360a02396c72d0625503e1fc940ea8730f7c3029438949307a40f58a48aad3184c0ab9568aa03063ca804d0f8c56343a072c3ed01c9083e0bc820eaadb05dc94a4a9d82762a7280dc2dd203555ae1eb8324aad303841025567827e0c92a9ec8092a7955963a28fe0aac704fc8cc4d7d8fa620546be5561851e0f743c9555f87ce4e0a6bec30306fa35f2aaec1310649556e004801902e1556660586ed168d555ea1e951b06b5555618183f1287a546c1ab55538b8a457aaa8c83106f6546ca1e554f8712106aaa6c1451db1358616186d71ac155261ef9548aa973e047c1870f1efd55268e094448ed71d4c3b5554786fa0d62aa2c60f0bf213bc2ba55438e76305aaa0c707284d54fe3948742aa4f1d749654b95aa7e549c5ca553f87120dfc5de553d82620c82187c30f06dd54ee1818322aa73096c20291bc8a87150c398551d86060deca8e553788ce4282a9ac31107a554c61be8320a92f0ff4a4b4a9d827e2a72a97c387254e31b2a96c22904560a0a8e0c1452381038e11f80e3058d46ce20091b2a3ff10bc8ff54bb82f6070a1ded4bb077935b62048d6caa571cdc39c865aaa53051439d8324aa4f0e0c5c352cf880e4b3a9c5c25b183a0bc41e6938aa3ff01948ff8c649a37549c60e4355842205dca6f8c3d0eea346a107c3f9102245dc1aa820f049e03a41765527879a30f2985d30b0f9154863568254aa2f0e2420b5501861a30f2a74c3d3015f0ba405754e3804a4a8aa5ed24f25d6459493754b185da093c1aa549b826a05043cb549984ce0bb2a3dc36505d9513e34882c6a89747ac2f9924ca88b0f7c302814503f550f61f88416991b0fe4646541f8cba1d0aa09c7c703f5202e3e4880b0641503e0c4861f06b251ec10953fb8d1a1d0a8e0d1c106494fb62f78508a7d306dc0ed4ca38e12328a59cc39f16714f7e003816c9aab090c6aa53dd8c1e143c2f98574a7af121463453cd8df23f629e4c47509814f0e27e86f8960305f40bc8b00a76b19bc333875ea74f16dc29c91eb889e47aa9d1c6930de94e5e40d88be8d8353543be86290d821d7a9c5c77527154e363148782a7170b9c1b753798a7216dc307844f0ad94dbe33386f4834b06940cf8022a6d301d41764b39860e2ce29abc5390365) (ReplayFast.packedGroup 6 0x2c04b6686090c1e5a1c4de56cda85a19c4b50c66b23361c341e29442a85b13e4338866b0cc619d421a843b0bca1ddc386942d296a10a43a181d90ae950b631289bd0ce218a42f28b010c6613e433185cf2d0e1bd4283c439086a14a42834ccb8742145a580d66107ce07c427c86710cd610dc010801708761c34580919b0c2223cca21927b0eea0e841ca96a10b952c063bb942c8c6718cc66583ed080619c4335870d03e20a541e980210cea2c049ac56898cc619d43a089691f71332e3198ccb0ce219ac386840d18c60fb40f886710cc6184c37996d4999718ccb308e988c6718ccb688ccb1d331e1c7de4ccb9d32103431983e5052a008433a935919962c041e94e998ce219ac38646338ce219acb66863291e719c433596cc8c6719c43358e990e1a1034b6889bd0a5223cc48a96d30c6622644179688adab0a541e980210cea0b24162810b05da096c11e8312ad130a54479891d2d12262447f94db07b603a4b1a82ed04b625dab44c295004219d41f283d31602108a74cd6d10cd6198c3688e990f0e59bc4ca4e99886e10d41f28403084626543658f9b1f523a64b4456d3802e000c06e84f90a5e12c424bc0f7092e32f2b68d65f09f157b67cb95ed1f695856b0a8638ad0f5a1c47f56c385fa5b0a63cc3e1055a07f249ac6ed18f1145e1f3842289f313e44ca85170a523ec228bcfb1086e3e9c338866b0e1a12e4b658021002e10ec7e487750eee3f1c2d485172d9e06bc78485811369145e21a8f99086e3e9c27c86710cd6008400b8dc900b200b404287a30f22145c0318f69126a3c22b67c09f0a5d5b3638696cb82024dc2b64d06922f224cab63c17b1e2124460bd89b4920f241c17d8910ad8b10dc21a8f971f4a121c7d956c38c020f6c952566f886a59bc7d156c19352491c4ab56bf8c0217f447c56bd89163842b5dd2f12d73223431856b788ce1472b5ac4850ba213e2b59d5b7111d4626314843708764622b58c437087626d44bb8629231306748c456af8dfe147248ac6190c362452b56c1f10c26466ab55c60f0ae95aa6204862d24824bac1b1842891e718042ff88f2ad4f100c1e956a58cc619d43a18c5f0e814b9e338866b0c5a103c9b8918b2482040438692e6a333181439d9198ad475114a37854ead4306b42d954e9862653a2b4fd58f02e2080ab4ec0b7294d5a6e06d8166ad331b94287569781b2468ab4ac40d23794e561c79394ad2718442ba56918c5216cab47c70d19494c0e010801706c64c0ab46c75f29fb103ca7e568b8c5a17e2a67c613299d5a262448dcaa81f0c0c1bf8753281d5a1e4cf9685128159be21b8faf2cde121c7e85685989226be4308638868f10d41a38fa2842303a410843478042003c0b689af0a963b721a0c34703b20d02b41c88f0c6112e625c866b0cc610dc21a96830ca61e1436884bb04fe028c7c48989071a238ab41c4b90cd6198cb40c52d0da159860f89660a7f333648cd44b9886e10d49fc852d09714fe627c89949e373c6c8334fe788024fe2736d06b1fce0abc736567f89fa1bdab3ec2a9129e505ab3dc60d0c9d13e621a967f09f259bcb3d44f9acde13e2ac0c2ab030534ee155964a89f310d427c967f1f7e121c86f87152cf913e627c966f1f7d13e6ac0967f086a1b14b3e84f92cfe121c69d84350e2643843bb90e4ab0319c4ac053b38d524eca4a7c94f05fd59fe21b86cb2cde44029c5c409271559f6840848720b959ee8678487223559e682e848920cd59de31485f8847700e411d4969935e1cec4b456759f323e9c2448dc8a5cf19ac33a819725cd59ce205917cacc31834b304f6b8c8a17e27acc6470bf134ee21a8d3a9d33043c086827904e63dfc72e8e991eb23dac154964aace304f4769566f890a59b633586630da1498624692609ae30fa411e8d712345575e1c995d68a37146c38b565facbe332cb348fbcacd708f41634d3b9a76466ab34c6450c7e466ab33c7c90a0a1532b32c38d0fcd598e1f18426acc318948cd565f8c923394b2bc63d0c86466aafcc54b089933ce01d8cf2a10f19f4246965725f13c6e84385811e351b6e36b86db05e5476602a802b037e021a82cd0592bf120de8ec8837089959762b794790ae159263419648acb718243265659911e459ab2bc835191d4f0602b93c0acab016401481c1010d47fe11391fe84b3089c38f83530cb61fbc12c53e580924f92b29c9310235594633e848d25f12dfe5bf8bb306fe2e2a463c8c724ed593e09181cd03654fae24693eaac9b166c6db564b8d5e1b548c28182ac930aac92a564780221352b22c64327c5590e34c917a84d70d84135564187ce080ab1fc6b10d7a0a12b1ec697057a46fab1dd1a128d6464aa3dc3cd28f558e609e930b24e158de1f982fb08320ea41714cfb81e633eab1ac383287958ce3138401248158c60bc924906fa4c428c8c02d0d02112a11dc689047533c61f4919119e158beb17910a8fd71b5418d91d90fd558be71d848921c958b60158084a4ef1abc93b562b8632435ab14d4370e19345668a9162ac4f182c32756258c1e143a1b6c89f06d9588e1f39582ac4317cc2f4856cac3f183c2b6423b847611329efc01327bd47168e2844cac3b4d1c3194d0f8802343ab0dc1792a3f0fe4ad6517b8c1216d48bd5339aa3e4ce437952f398da4bcc60f561985fa4c62b0bc40b0c5a))))) (q (q (q (ReplayFast.packedGroup 6 0x5dc1bc8021068e10d4b0c8d1b125510d64c4961912450d1e21c948b12ad00864c484b9137a005e30083f50c360f6c17d9244801f003c1ab84b9137a2624b4488e7002e580ca6d4017801e23cc21c80e929161bec474400f802e19d401085e50ff612e43a3800f0f0e25a47f04021868e12e400784390f0e00821abc4b92c2226f21a3c35713120e0c1a34357897226f43148017086a16e440a84370c3618d444c882f08722624a6d80e9231225bc07996891292522c49543478c52005c21a85b9102a10dc4848177068e1d3425c89bd0c3618d444c882f111a20444c483f50af2105c20d83a707ae10ec1ab96b0887712e44de8629002e10d42dc8815086e10e44c494db01d219ac33185bf0da2093c16982f1128a02741cf8288886f005c21a85bf0c52462425c89bd11e6262400784391226243436583830c72224444c879b105e1db420d874d2476241a21ac629002e462425c89bd11e6262421b843b0b5216ac3a68177086a2054484890d07e20e0c31c888d113220444178359074e105a484c4b9137a23b44c44815897226f4ae696ad2d7d10d621d84370c5216ac0bb84b9137a23cc4c48435102a15bc2fd891d11db0fd4ad64815887610dc31485ab002e23cc4c48161039620547c583891211205625c89bd131210ec21b86290b5605dc8b09177111a1f4c40a85a90e9a005c8c4861b086a26a44768c712bb618da4d4c4b9137a262421d84370c5216ac0bb916122ee2234477c61b185123b64c488ed106223ba4d0c5811f4d267e1ed963491e74b9c00b467598be005c33186750e8623ca25cd65f09712626007898893331d3463b4995a6fa223a4c7c1010816139a4bbc3d7070e105a49cc62b09f12446312877a91ff21849384017802e265447f89bd097219ac00b86630da210dc21a96c51636595a47fc62f11fe003c3c3966e91ff005c4ca48e38e223ed200bc01711fe24e47e44347886e10ecb4840178a5a12e42dd85c10cc619d43a080170c4a1944306834680431e043bd84092b21005e25c96690042005c0f981af11c624744888ca6928310243c0493988723f747de84b11fa21c4c7c349158c52518a47fc00f0f0d1bde07486f6801f003c49c8914801f003c9b689bd0bf6180463188fe9273100c8f1800e922b4db44de8939122a24e448e936d137a18dc4469177080610e4471961b131e03a44a086290f061d744bb498f801e10e494396c09283238c63789b49273100400783e5084610e4b658ca50c5a4b9c9209303087226a44ab87071f8500761fe801c91f30e3c91748f59d5a406c84948e59ee63f6c16e8e9e91ab0f94a6246fb91ca03cc47a46f79ede3a42338c0d90585003e37b936d137a003c30086710cc61bd44a089af0df51ea644786388df73124b00899f016e5892007c00f11fd1bde00788ff0dee1ea49b696b513291bde9b689bd0dee003c3d496b50df65afc294894126da26f43d489a907c2186449a88d529f249c237dc939131e23e42948999126a2682350c3e124e100761c793c4801f4db44de801d23925b4400786630cea1d0433886f50f52238c7ea86a1277225a200ec3e703e21bdc21c8671004219d400e84010a2e5b2c3168ca526e20a84928810b07a60d8cb20832906251a86aed89772c362472007c611086a10ec00796a50ad9003e30891c918be1bdc8e3810b188a1214b68800f0cc6093408786710df612c421c84371f9637347e98e9b1eb63eac350802b26ed356672b8f53055e3eaa3d4c3a1013a1bdc9b689bd0cc6003c3d483ff296a145c126828b0cc619ac36885292d0d1ea637b866b0cc64c7c6ac87a8a63f0e8404e866b0cc6005c007828b051209349f891fa8f530e8404e8017001e007420192e70a2e1ea2622c6f726da14ba3d4c0e718891bde37b93f92cc2121426b84390cc610dc00b800f086a00747cb8fa51f6e1ea47aa824d01420e6c8b995e9272a04623d4cc69007220cc41d87910f524c7c74a81092a66371ab30c9952cda5b129fcc43527f2142aa16c2af055241da212c3ff08491bde33886630dee5b329cac401020d4db621c923ea3374d048cb4347868e3f82580c3e3272923ce21a843b02b65a4a319c9af0a85141e70c8b011c4513e60809672887350b431984f9001e10e421a801d0a0e59848cd80e70a564db2283c8f30a0e18cc4de8639113220bc4c4891d12825a261fa9618a85b18cc9fc4b01890e38fa283c5072d1250b427c8b010c5250c42e553f98ce2198c37a4b018a0e2c04b44942d0c6613e49fc8fbd0a5250c42e85689a85a18cc27c96890ce21894b50519b8ce2198c37a86252336182c32196cdada23ed28cdc6710cc61bd421c84352336143cb688cd8ad1319c433186f50c16190cb689130a85b18cc58085070eee1e14a1693f98ce2198c37a86152da24fe2a16c8f30f0a26f42838b012b7a18cc33886630dea1ddc3ba84f9086e10d421d942d0b96174431c891d0b6614a444781770a161f1cad680b7074a07f447f542d8a0e100ca16852922e65a22a16c6330a0e1e143bb877509f219ac331843708761b442e485b303a60744338866b0cc6003c38695e9049a0a2a283cb010c6619c43358663285a5b343c286f511e65b4c8cd8cd92da2141c3688496ada723fc30785fb137a25044cf891d0c365acc31856d192821bb44cf5625887210d4b1256cd8c66) (ReplayFast.packedGroup 6 0x4b841f8830319253aa64cd860707120f6c1fa92f311be0d043e3882712650d064cd860707b6199400681fb288a04c44d586090b864a5c2b9852d08bd0b2e4cd838911b224641fa940f12e610248d882cb188624f2165d5d92bc10ad64d888fb056a0fa446c891907ea187c1a082cb0f8a45dc8348c8d0426237c4b981771d510b2e4cd860707b619cc332822d045207f405b82ca86830ad41f4822d0452037416142b591f624f415a834111be0bf41c6841b104e1f1c93c89ab13620f6c68989190c4a19cc3368665002a08a437a8f211eb602dc8f289a51ab24ac423389909eb723ec49e82fd2086175c2e9943712a60a3c9b889a501d25502790c3f3286e254a3fac3912b3d0ad617e83db1336312406191a50f960ec43fa8f8d05690d063128341291a19b433285c70c92264436886cb1f650d06312866d0cca19dc11782291e42170c3a08341077e1dfc3af8ea9072607341a24f218c4a589a72fc22f0452397a19dc00d003e113c8f59621067605aa78bc6730cda50dcb474ea9845608bc1148393246e0efc72fc33f02c2487a72ac5bb0ca5394eaed8e5f2b9a394a4a3c3f107e6242c47b89469ca7394c1558e5492d7186c92448d983e623624b0c189253925661ed92069297101c115822f03524c82496c61b0c02249e921841692170fd41f8890a8c97188c2da864a91ef08ac116840b124d23ae368828491b3103c8d848c991d6232446c48eb91d623dc4b04921882e51b43b648cf919e25644b5838711990d3e1a7892105fa252a1a7c2f905f624b21a6cea9069a0d3c78b434d86a60d348084ea9a0aa0d347904dcf8dfe23d416b82d51d511e2e201878a997b3e3449e49438a5a1d2a3c5c78b12863d6c49e8cbd07c60f9c92d8fe91b9e237a92dc3a11eb532f649e878b045a08bc1e98229196e0aac65e4fe9801a007c0ea816a9b9f08a44b28dcf11f53e36376899a9eb73d6c4a14dcf8276373a7add52d0cda1994766c0a10da13b2676482af055a3fa2764ce65055639ca4a1c78b128608a449e8f8705563d7a6e7cecd05563b224a1c78b045a08bc4a183d3045232dc65e82ab1279250e21095b8924f0404176478b81ee46c43c583e31b9e19cc115822d0cee08a4a96892727f624340848f811f1a3d6c7b68fd505da3a6c18c82d31285373e1f383e3001a007c210925b12ca199433b87430452373a3c5c3e707c61994115800d003e19dc11482810f16108492d87432c4a08a4af1562591be2594339866502761bd476b478b845608a43c549278ce6243433b82291cbe3e347ad95db27f6249c18c8fd4919708b411783e52bc257641e948c99196051446442cb8de60b2a47bc13b11ed585e339866522d60fb437995e0918308ac11788c0ac070274adc52278cda005491348eb827a04fc475552f8c3e05ec973495d87be54ba467c95d06fa0dec467495d91960e044ae55f3a486106aaf1cdcf11d53446688841aabb757347ad82a91f01573615782ad1e9d57164b2873b1355551e1819546ab4f1ad499d559f84b648baac8c86f103126a617989a905d9463e0c4837f0ea60fe48c74b0b9616084aa2ac011000e5152a99c6271ea5544e30e852588ce1492a65c17b2b59526620581010435522617b88b6a8ab189c65080fd04394fe634691d4a77b0ffc8b9400f81f2003a273c3e70c1a37a4273841ca72b45f47b089b4a723185ca56454f8e76153a9bec7590eaa19e2921d2430c694dde05b91a289cf58cc8f68c5c886b0a5427382ed235e10d4161536d871a58e2680c6250f0a100c3bf41c98392340420b531f887e137a988c6290ef54c0e31388b1001e4902973c3f525ab4c4410952bfa2ee491a953d455248d4a1e1ed838d240f4a9c9384f138c0a3c4a80cc52d0ca53c4e0a296a284af00ac02b920704ad0ade15b82bd07a51ec63578d830f62323a1a6c351069a40621a7cf21069e3c4a93fc033089547be15680c4a3db02a4021800ea38f45f48cfc3bf04114626039920ca2ff1b5c35d8678a10b142c6298f54a037103c8cf4f6f8c464d4a7a9c60b0a561942740c18f033210ea6b3d37f0ebd357e36c80ad09a9003e007917e9a8b003cb0b4d0f801e343a68fc00f2109341e00795e29a0b003c6a24cff801e33fa67ec00f2b3d33e60078d049947003c68f41a5801e0692650c00f19f131160078ca2987f003c6834b1b801e33f2519c00f146526f60078ca0936b003c61f49a9801e359a1aec00f06b92626007951292df003c8f64969801e47ba4abc00f29110b3600782cc8b63003c2d84949801e49fa33cc00f0cf1008e0078022928b482c33384d49257485c00393bc9247159c0e69390923b010422e491397421bb458f490d8d161bd2484c0572c59241eab0882691e747dc1c892a291d3500c08c402785aa009c9e048e78e7608e245cd4cb17392056093919f077e10723a3c1f30c1a4d6c96a92408df70e1cb6446758a7216d42b6466b852a307420283d3187a03dc03786e503160b12331c00f080a0a5418391951a6a07dcaef8d5f0046569ca4c44b988064e32223c3cd07860cfa21dc00f0196571221cc00f01a622e221bd5f31ca910d600786971acd062e007818b00050d5e016844701090d1e00592be861f003c1878ca28043447474084dd219d003e479891d097226f44c483f506ae003c30083db29b62424b1a841701d2)) (q (ReplayFast.packedGroup 6 0x3d60368fbb093e3f6c90b87131f9d017e0188fad00561a0c7d0805f1f9e1ad47e38fbb24264efc7878e9f04ca03d473048c59d3e1efe9df8fba80bf1a0c7d080311f5a1c543df87131fae0b3c02f8fda8d07015c0188fad0d063f3c46292d3236e3f6c74f940318d3124c7dd48c580561fa48c1921b1fd24fd4b2484851cc24c247eb468380624bec7d6426585a600c47d686832c923f5c3df8fcf04ca3eea3dfc057091a23148c18fe884cb00c41328fac8d070b4c02b8ce10fb61f8c8c187a725a609549f38fdb0d3e12147e38fbb1e4211ec9f1964509f614ba07ac03905a6505c05280f50fb50b6e64a8fda8063019416d8683006237442448fbb1f423f1c9ec8e61192a3f6c96987110fd23f5c90d87bf27a23f7a341d05505b61abc032802b1f7631a4730893d27821a0c48482cf1fae4e047ed4c6980560b6c9ec8fa10d12349c3ed88332c9249546348fd70546135c37c4d278d5e460c36a901085b701947e7867f23320b6c6e8893d1ede3eea16dcfcf23321c4c66f8ce31f76406c9fa87db0fc61c548c1879110723f5c8db914924ee319c30e8fa11a4e0b6c44351999f9e122c82acdd1006300c47dd501b9f9e3dbc24580311ba13dbe73080651ede37447f49183110a40460858e9e9fd300ac3d180849edf19fc7b787db10661c547eb8c671f4200e40c1888704720a8c2a3873b1f1b4b447ef4f6fa30604248db8e9e9eb7461c7ef40318d5e043c0868e611d3e0aa401886d50fd6592c3f484d71f42486c62a88811f9d2426484926d1a393c8605684eb24793b8e10e821b0bca467a279c45f08c213cc27492569db3002c00381b29dab192425885ce9d9b07d44ab95de9d53150c4308c2a9d3b0a5460e4435a46610d2748c3db248939be1c489269aab18a46aa4e5fa85a39ba649c3d71925254617b89509b9f18b480d496187f2258237dc3d70df536060a291989af700dcafc4d5f878e51ea67dc2f919f535560ce95268c9718243254d1d80ae4b4a68ac5b51edd23e61fe88f88ceb182433a4d0783964f92519c3c91465136603984d8993713c46af449f893e4d3256dcf6115b5324e1bd95548d831034360495187e62542642c3eb1a0d26ae115957692a70f5ca8e4947870a4cb249ec0312819246631695be91f70e7c6aa48ef8c524df43bf48cf87125812465c7872495003e970800f26e123061f985d30bae148ca1388650752326a353d2bf111919ae04e811a856b24f419d82b4875f373c76282d320910cee1f295e10dca03dc117c22d045e5a9a15ac2b5130a0bec4a942b5856a24f44658984856b24f44a3822d045219c447d8229045a19c41ed82b5075e24cc416886f11de0cea2d2c61b0c690ebe47b8918856b0de4114822d0ce223dc20886650456003400a801f045e54b4adc83af119e05ac60e88c1252a0ad408486a7253606bc2ce85730a720b1c2d284ff18a90ebe1bc822f07d219ac1d74947927a251c114822d0ce223ea4a3c8f7135625cc1c1894707b608a41168671067624b448c4c43873e397a338c3ed0ce126c633686652d0126ae1cc9602838f071c4c249a58e2a3f624cdc0311b0249524c8c52d0b8e4a0a37bc6f71d223a7416a8e8e91d719b4332822b045202742e388ea92cb181c82149598cda1994a968ecd2b71252e1bd83032ad5232e1ff88ca92430f6c68a490b88ca124246fc50b09a92336312878091931b2c49047c981e64a3a1a0c3db0c0e07ea19dc1c713710ad64b2801f001a05cc47d95c50cca19dc3a4954d1355071e006801f056a0d040e385b502da0cec46485b52b8a199433b87411db10cee1a082b5038e16d419d83790f9223ea1d7c38d0706233219dc665001a007c33b822902da34720e3c3af06820ad447d822f0452237c485838d0676071c19f813107b608ac1178417104a209c8bb87c703f6174c4d288d9123249249238b0b12e655b44a941c791f60ad41a083af11be0e3419d822b045e0efc1f4893d038e25cc3ae836e8677237c332800d003e19dc3a1816b12ca45ec09d95c51dc5071e1e2834111be0e3415a890b075e188c47d83db0cda0054a1e8c4312b220a44cd89ab0f82182c29c85f90676482c4c894630b5205dc3a68921038e122c85147c991be242c4ac89aa875f0ebc1bc8341056a23ec332800d003e19dc46f890b12b21f244d5874302d645ea485c3f507e224644a589728f930e44311837911be25644d585390b5a18241168015003e06b40f988d9081e17e498983312bed0ebe1bc8341056a23ec1ed800d003e237c1d7813102d60cbc3ae88d912e6242c48c8179133e2c2c41385d328250ebe1bc88df075e26ac332867722f61d0c19888df07b61d7446c8973121624640bc8b0b0c4226921d7c95907e21d744b94341856a23ecb01839f06f2199433b8743068226ac1ed8965288a55243e383af23510d062de86230c1219d48bd81cb28c6489cb2d42cb8c1614ac94b42b5936223ec15a82cb06821f2431285c329190d0616582b512ca199433b8743136223ec006801f11be05ac09d83410f92170464247c992ca57144d585331e250d06336866513221b443658ed48597199433b82b50e86259447d899b0c0e0b2c636834111bd0b2e47d89b1056a259433286770e863aa448c82cb077e0e2431287c50f9220443e08c9311be04ec6bd81c2992725941c4945312e6) (q (ReplayFast.packedGroup 6 0x14a408d44f384523f647c38f5f056b0aac15a433b905e325a0e3c33b130a071c3c384f31f0d19f61158229013a0a144d8811a8aef1ab4018433b86761e2a28cc62d081e23dc339866d0cee256438683a32d1a1e0a289c6090b9913ce17e82b489570fac4af449b8e0e03cc46094da86d302944cd436587d24dfa1aed26b0bf10cae20688cc85b71e1c7ec422f87ce07c411742d987d6310a132c5390b6a16b2123c2412519079e4b791f6811716ec95c406b848e341201fc289007e0a0a031c36906ca0f4a02fd2dd00c500d608f805b0f1100c67c2805f1f9e00d47d08031091a37447dd848704ca3eb2018cf8500623dcc02f8fcf0e263f6c35e81e71fae1b5c03582eb0e1901ae02f8fcf1f8e01ac7dd849b1f5a1a8c0f380351f42022c6e8802d19be338c74f93e70f4a1e8c43691d10f2214642899651186a360c301853327aa08de05b811083cf017c279403180d63eec0188fad09363f1a018c05f1f9e33840458dd1006a3e840168fbb00623d743898fdb00d6119425f87151fae3f8c0f38fdf0ece3e4432490870f62151c2a585791db607642e541e7ac7a192434b877925fe1e1c15b8423065654fa045c06b1f7612cc7e34087a59a0a22035cfbb1f8e01ac6e8808700be3f3c01a8fa1005a474461a84d719523f8a043cf85107e1e9401a8fa100d63744016805f1f9e1c4c9f38fdb1d3e500c7d680590d463f1c23993eb1f7615e40dc85cf0c923f8a035cfc701163dcc7c2806b03a2017c7e7826f1eba1c547eb82731f221d9c7ef8fe31f76192404385771db501ae02f8fcf0e2a3f5c1398f9100d61d9c7ef8fe30d261c4c7dd8fdb0c921af41ae91bf0ef21e1c3949359126d03d618694c68117349c7ae80351f42017c7e78cdf19c6022c7eb86971f0a03d47d687131fb61b5c7dd81e71d3e08dc73082bf2cfd08de33e91b700ca1a943f6884308e61fa48e888450a2614641698033014a49fc61a91ff113a180c299818110ed079e0868fba81eb03d47c2408b80be3f3c38a8f84810f017c7e780351f42494c3f1883903cd017e02f8dd1046e0b6c7b9405f846e3dcc0458683046e3dcc02b80351f4200b466f8ce300be3d7425582d90fd21fb48e887a71086021c7e381b9038206fc76d8f0f02464b0c9078fad1fbe49dc8a486850c3a112497c84c70c0615248cd44ab806a3e8401682371ee612247d68fc71f764b0c9df84ab1e1d0b6611b8f7300ae00d47d0802d19da0b647d6869d1e1e01dc90b8fba8d3b0b647d682371ee600d47d0802d1f764efc255cf8518fa3a7a16cc2371ee6015c01a8fa1005a20f411b8f7325da0d2c63282cf10823c3c93b91490af20b647eb938111ca329499542d98c3a00d47d0802d19be338c3409191089214cc30184c710ed017e02f8237806a3e8435b827704e209d46e88f5d1f2200b411b848509123eb47e38fbb25864efc7878e9f037e50543d2921b278e3d6a11bc2d91db600d47d082711eba1a2413b8dd104ea3e447c2822b09563eb402c893d1cc208dc3d2921b0d3a3eea11bc0351f4200b49f391d9046d1a7601a8fa104e23d743448f8504ee37442558fad00b224f4730802d2c92060c7eb82a3278512ae01a8fa104ee374401682751f223e141388f5d09561e948e8921b110e59240c193c70a8e3f5c1518f8c895700d47d082771ba200b49f388c485b300d47d082771ba200b413a8f9104e23d740e082d90fc61e9ca0a8e9f0f7e1224b2a42db84fa022e7c280311eb900d601a808b1f9e4ba47e3408b9f76022c2538fc6846f3c3c8f68e9e846701e49a5408b806a012c7c28fc70ace521411b405f9a4e3dca01acf851f7608cc7e780351eba1c4c7ed82370d3a316a026c2eb261d00d601a8e9f046601342798fd71ba23f3c02f8fad091601647dd94070216398202fc0311ee63f3c02f86c305d64bda026cfcf046e319c7dd403585b600d46e884ab1f7500d616d8485009a3d741198fcf1db600d402993e7280e1ebc3d28e611fae486c34a850311020a8c045805e8f5f08cc279c7151f9d0b6e0268f5d04663f3c16d8dd100a61c547eb93091cc2501c27987130916001c7ed934b1f590b6e02084f305b63982279c67f014a0aa44cd871509ae230c7eb42dba61208da026cedb0d3a013401780291cc237447dd84ab111508de38a8fd6809b01346e8826f009a374434e82331f9e3dcc8db87e90f5e3eec2558c67243a222c7eb84d71cc202948f7404d8d3a01341198fcf1db6338411b81c103763e447878fc704da3dcc8db87ed0f4e323c7dd8485091613cc7d685931b6d08de11b82db18d23eb216dc237090a1a7438a93bb1fae3f6c62d8fba846f487438a8fd709ea3eea119cedb05b63a7c7c282331f5a22246e88029279e3dcc0188f5d244201dc7878c7d0d0508ce7c282db1d3e3b6c7dd93d9095239840178f6f1ee608dc90e82331eb908de7b78f7327b2398405284d709ea3f5c8f787b30fc609c411b8f5c9edf4f6473084a90d5e00c47ae9343243a3f5c26b82ad0fd51a0e13d8f9085b73b6c7b78f5d04e23dcc7c2827d04f637447c880291f761a0c90282da9edf3b6c6938f731f0a3eec9ec93bf1cc23eb4119c2a9006a09dc6e8805904ea3e4434182328f7f1efc7d64d2780623e123f0c1bb023e1f82341c1c11f8e4ba476d4265893e017e3898fda806300c47d6805f1ba2) (ReplayFast.packedGroup 6 0x268e4d585e30d96124c4b789a306f20e0c216842f12ea0c1cae18c7504c6227c7d38f950e4e3ea24d1d2e31356178c47e891b07b6268c49949ab935612ac4b349aba2d624fc2f192e312360fd41c494d3134720ac426898c933703e411694ce931b10b4217852084cb188c1324989831232340bac1750b09261623d920d0cba001c22f493d81864f52472c5ab0d7e0d222c4c8e11366162448d48d783e2107410493ef0ac5138e9d8854c89bf178c26f84e307ea10b421786cb091e213c417961928d624fa2f1c4931325162630f88e502ea41a226fc4e311fa0f6c26b858909be06e44b785b51a2626ca26fc4e309ae162426f86210c3e235c2de89a289bf138c47e860709ae16240f584330862137c47086490b8633344d6881f0bc5137e47e84e307b6181c1fa81eb092610b4219842f0862339c3d58821104e212442e88550832137c49e87150a3a123c4c645218d96123a271c91b0a4210b447e860d1312261430189ad133624fc37684e3016e08142078165001d266e31383ed081e19f24c4c52111fa246c2498993131224fc37682fd10a6229c38e49898c1a0fb48b480cd083a037c207869c930b10b421884df09c21bb405b9169127d14864c28975081218941ed891b0a4250dc1f98954930b0fc41ed891b0c4a103c290c42f086250dc8be8955134e03a417d87070832349429047b987b60e1c2098c6c8b1326743dc85889257330c66392fb19ad1ee6249842d085e264c312965b0d963e9c7cc892b1f7d16262c48621134d162647e860707b60fd4249842d135a16242f191771146084c10a817701d21ee441387c703f649e409888e11986077404a845c8f730f6c1fa842f08625a2420c893f05f62554a4596af134d178e30383db085a10c43e2885103fa3124a2284df016e24fc4b386e52cd516261ed83f503d610cc21887b9103e178c41687c502ee24cc0fd927906f204c40ef88e08927124c48d852d0c4a1d2c27c840f26e24b8c7b080e901f205dc4d589850b8e16244b7946b086610bc4d389551366238449f83f30c3a0e34a69858510f620b24b7c96f11f9261627c852d0e961624249899b013e1464a83804b22be0de44c2895507b610bc21887e7104a228c4c489a693571894296874b0b7653f44cdc52d0b12124c4b7898493131c1c290496f935a25bc470498592364d6c47e49738e763c4a4b7c42d0866181409e966724f10e9e1d3894692d30bac1bb4959860e0e4c63a45898a5a261c2c493270c1a23f22c4cd010e9a1e143128493085a10cc217891b2c664c9c3a5865302ee17ec4d685bb0b8e26cc4708589027a21d4435854c92af20bcb44493d885a10c438884de926f4f4c27045e383d610cc21885e30fb2084a47bc52d011523be306864c91d7182c8fa4527813e0772249c527085a10bc7d38f9909263ec2444c09f03c1149e2e388e10b76170447589b30c3e239443e87d920d222244d685fb0c06261c4ce8527264d222630f88e510fa1f640f58889076a307a475c5bb11d6188430f89a291d721d44d988e5886610bc0bd85848aab18aca3145518aa217542aa48df86a6095a46cc619124d23361a78222918b4894702489d913a43a4244910e913b123424590cc911310c421987aa910f1014a6c488187060e141bf8a0090ef10e49bd80b4908b3a0c72f4843829610e241ec627034a490227ac4f52b65205639d8b888fdb07c440a85f88f7f008c0b58171019a560a3d9c3ed0411094612887b31392051451047b3827604fc546425194d6280c09e8b9883cf0b4c02e8250801b00340f347af801a3b323d3c00d11dd003e006800e8f1700348f64779801a51523b3c00d1d011b5e006917e8d4700349be469d801a4c0a33ec00d2729139e00684e68cc700343314439801a10e221dc00d08750c3e006830e8cf300346a24677801a343a339c00d1a3d19b60068c848ccb003467c45b1801a328a0d2c00d034914660068ca089e70034622434f801a30fa16cc00d13790b3600689b4856b00344c4422f801a25ba116c00d12d108ae00689568453003416641c7801a16c2013c00d0cf1008e0068022803f0184977401b8d52009a00ac203040a0efc2f29240801b08b411481c7045e003433888f7069e071c00a822f0c5e35d200ac9b9038e003411788d925c60fac4ac8f1706c61462006c015045a071c11486710ce6199411586f5001a14ac00d400d8cca19cc11681c7045219c437a8015001a036c00dccbd1f0100360e382b504561834312864d0cca19cc11682290ce21bd40f8800d003e006c45087a10ace237c2b1422b8456071a00ac2b5038e0054115c22d045219c411782d8802b08b41148671045e19b4332822b001a005400d860d0c4a0d3c20682ef19fa0bb44ac83a30cee0a1436889b10ca2022c27946778c4a1834006801f021204343d08651257613ce3ba89aa85b319cc33286f50f0e13ca15ac1c7056a08bc3368665045608b433b82292c2e55d43c382d9073218343a1869d2b8a1a8c1a7840d0cfa23aca3a82ec8d47199433986f5211e32f44b986a30a565332351c22b202e19b400a801f0cee06dc3af8f1f06a6425215ac2b523e6199433986f509e50ad6332867705b21d0c33982292b8a585c37a9159201e0ad484b469d8c1a199400a801f0b86539c0ad8d370ae215cc0db85ed03ba1934051888a8d07)))) (q (q (ReplayFast.packedGroup 6 0x333e2e388ea998f0f948d94cc58b86596a661c43f09c132f61c187e69973114c2854ca987da55fa535c61b14d5328e39585f899431e5443f4c97a88a30524a8c6ed12a1323e1f48afa806b04bc0114015802a00d212cc01504b1322600a952a990b0054a4d4005802a00123cbc0150f2d1e2600a878890ff005443f465b802a196a3cac0150f291e3600a878c98fb1b2c3b64c69a7ee1e3c4504c5b9f4631463248f98988b0fdcaa34c439a6a46540d94c3f8c322a6261ac6191821309e3a28fc4973318645154b85889e173cafb4afb99d2359a546c601154129f61c08cc494d7186457d4a218b963df2501ca7d18da2e121aac25b06a9280612d839506ab4e2c0748354907b101c41e80a9116127263a686ff0732221a1fec3fd072a145a4dec6210e0e03cc923920128b926ee6be92488a9f04fc2a749b3852a54e460e86ff01d251724d8c38d2c0926b617d83f32489126e17d849a93570bec20d49a387ea0bdcae7924693275acc62548db8d96457226fd24f25d610ce35c932288631afc4d1401591b6264c00a88db0c0207a4219843109be4e4a4d3c75d003922262e2888893474794241899d80e64cfa4cdc97122f9265e1ed943c930f171404f844f0a52130a4bac3db0312187c585496f88121d5c3c1496786060dfcaa4442f994a14e4316933f085e16b249fc70707f652fa495c4010c56265c7f3420b87da0364105491b8126008a47ec5292895088e31582b5044523868ce894a91a314e422791eb0976057c0a78477004610ec268924c81c30f5cb1a40cf819e0384011484f889e14a4b108508801f103c00744e3840e539c1e083bf01a6031c27144a7a99e036c30995690296213a24ac159275652e421c819b011a0772216c62b0a7218440f8821d238e4cf415a43b387da517a0bac5b91f9100560ba89bb002a23f421683b2885f16cc2db9402885b17f42ff899d135a23444c3842d1866261c0ba88e1085e232c4ba442f87e258444bb841712ce0f64644893e876700541d988fc885b0de41c18389071a25d44b392b511c10ece2538987085a10bc495891b0c3625bc1d98cd31986331c1c18389071a12544ba896711c24b3420495d69257129c4c394fd11c20e344c983b2894f1044216842f09be25bc48d892b29fa4b8c4cd859b094e3e524cdc4330862333c9c989938c32269a253c175085e17442cd84a71f49137e216842f19a6330c663849509be1b2c4c949978f16490200ac01513650dc6207875d06e126363c3877e92df10cc21881eb0c364e4a491d2010429245e2a081a102a24d8200ac01511f90db64299682802b0db448b8175002a315c0ad820729ce0f041df80d3018e138c491899d0bfe26ea491c1751376246c30b898712de25d44918989a94225fe0c781990871248e1bc83b289c734e44b885190435005648b84e3002a055c0a58923123525e64b88ee2924725c49b84015935a246c00a80d3018e25b200ac42f0862081410180150bca0efc0bb917d01d2240c4d344e386da245c46d897f0c3e07ac216842f12f224fc1f680d9040626b409881571246138a4bfc5fd0bfe265a4bcc36d11b6187cb5c861f03d610cc218881f12f210b42178cc3198e334c62893f3092a32e4ad982af19b525e6216842f01a6248e6618cc719a6125422e436d922e05d43098c3301b61fec10494cf2ad20f041df89bb06da248a427c209077e25c410d91c70326213c28c497181fa03e40114923801e246a1b6c617026215e4216842f03d626b42718cc3198e334c4b78495124607641b6897492df10cc217898889c710b421984310bfa138a4b6c51925c5245e48b88e090ef25542038611043645f40cf85ef087221dc438495581fa53ea1d9c433086218d41d9888d075a0eac40f4917922e05ec249891a876710cc218892707660ed49c948d18bfe2342495c91b130e18b42c1491791b610bc21986170b0a473c4488638921f1a849b848db82ea26ea438c22d2635213e2f788768d4303f44cd458387ce100433e449382ee4b8a0bac175130e124c91f8d010dfe1d344d389b3086610bc218861d0a3a53fc2c145898a564a0a249c5890926255448785890b7a1a8442785890b6a21c2350c5890b6a1a84438c9170b1216d42de88db092610bc6808785249616742cc897102f23c12350c90f1256181c2c485bd085a10cc2a688710f9a2384249890f0d42511c49f4955ac661674680492b8c4624ac7a9899c92571e14249490f91fa50bc24948d1a3922672427c13d11c1124e0ba897f02ea213c4878589092625e4207891925c6167497586cb1355213e0ba85890b7a234424989790c4618842178431131a211c8bb88a3249214744b686ff1ad916262c48175130d178e26780268b131e147e444df885a10bc49544158e7615420bac17509be26720bac17522d624fc17e8589109e20bc20a8c2711c110562c4884f105e05d48b5893f05fa0f64a68956912ce0e243f3841512aa0fd433c891a8b1326342f14175934605dc219842f059626c42c4896f0b7a246c4d983f50c3e05d410949b18bc61b2c3128493081e24644d849b99b261b424d5c625085a10bc32490c9135643d248cd371280624624dac52b257526c6216842f1f4e3e547d489ab9b261c9a4d1c9ab25c610cc16589a30b1223f44d6897312cd268e97182cb134616262e185b50b11) (q (ReplayFast.packedGroup 6 0x186c31b888d22ee30bca6d88c781e62f321d4ca1905c2536c0798a2c85c3286454882e1157e4b244ed42e195222b1c50c8629152215e456a8d6d169a1bfc1a592c90bfe18dc44988ab111a228c8c083f313ba131c8ae851d05f626b436583a9118e0b8256acad5169b186496489dc95ab17fc9648637113220bc95c89d694332a44ad18a1913e62af430d8637111a45dc9248e8316991ef630d95a30c6e22348bb8a1d24922efa002c7bd0009286674195a31522498431b888d22ee286456a924915d148be51f8c6d15952ede1c8823d245e098c6864ad595aa491c5db52618c32186c5704a19942e28644ec917d8bfe1a9a512c5ff0bfa2892789cc4918da2c626bed5fb14f12a469308b6f24c24adc5488b3b05ee45f2548d261256e28a478983f31afa186497d8a909afb4a046be8a96a4c34bfc95b926113fa2dcc2ff86190c6e223444c88a3105e4a5458a8b5707b235e2930d2ff256e4afc98192f3167e0bdc93052f3a5e6245c9555303945a17fc30c8637113220bc97089f0a5ff4adc78992bea5f70f6c97c52f387e617fc30c833b867618da95fd2bf16e628b49798a9aa5f30e34b0952f387b64bbeb089664a57f17fc30c8637111a228c94a8899105e4afc533899f16ad4afe96485ff0c3218dc44688a3252a226441792bea5c30fcc97049c393ca31244e152e185ee4c6219dc33b11314b761ec9634a5af0bf44d852c985f626c295fd2b91afa271a95cc383135549fe383927e9e2707cc3178f12a56f2fac5f295a3256d452606a80c922914a563158d6d259e1bfc94a52b78c3218bc3c3924f0c6e1bfc44688a31a7f34fc7ad527f8dda49fa95ac2b524814a861ec948898f718ac29c842d18f603f408588709e274b8c0d0862b081e245ca8583ed0f0e3c4a6b3c22b234510b6308862b085a034c8e349178c56245c6b380d3018e25c415a821c9acf18ac48b928f12f20ad44b88d66a53b08ac164529581d23d6a947c3eb02c6080a93fc2f90e3149de14782f9284d49b62ff917ca4c326c4516525d87e20fcc5ab517d936228a26b3d17d0792359c8e3429f89a60a7a23ac62b08ea16842d385f9194a1b74386525ba556249a89fc5b7259110be0d4875d085d44e635a85a88ecb1d9489f508781d205dc3cf4c7f80aa06ec63f4f3987ca525a686cd0d0e1923d6016908690db3e944368dc6875f0ebc47a4f138efe3c4c3c04ef188a612f23f0cef11e7244e43f08e309a1b0a6468652558c5e5444929c1772b5948de8c2964885eb49bc17a523387420a22916c6290eea16ca913c5f11f2d4896569873b15fd23e63ae88f8a4431a2ca27521f8bca4b5a7b9d2f71ee5484e3148d6ca4233524b0f520f9ef63ecc3898fb6a40f111c8d14f739ee61c32902c28923eb364c7ef51f3a51616aa8f7c2c9233e1bca8f6c4bb0982011c367846281eb068c07a4fdf85123f7c14051eba8220a028ecc4891f2d46de1208284836b06d46e445ef8bca17bc28751298cba4e1a893ced31f8a152c7cc5075a24e41d236dc3ff052a0f948e1919f0db61bca893d129224e1c4c89651298e221c5489451b383ea48428d8c5ff145146a631c888d22ee2b1c30d924916ad467e164869705851ece29c87b2a33b48cc377473580461cd405a519b8bfe2dba8ccc3df151540468088fd09fb703cc48248cd8c56065c46643518ed20d443b746a78d4e459a645c5e7191523ee7ed92ea81a323ec0684c6b9f4631ac7af51918d464c428bfc5390b5201dc9645169aa46028ca114b5187e20fcc5a85149856a4b8a85ec5d11f61425630c84c70a3d26be4d79444a0ab1e243d6501b8c022a2a80bc6010bfa2a1a808c4871f5d403e2d685a903364d2a472c8e526e13fa61ed8a769fc72f645409445171523960cb862b11ca4ada7efc6910da13c3e2cc8f0e9fb716749714fcfaa160e8c4408f9280833e947d9848709163e5c0208dc69f8f115425f4fbb8082230a7d6c1f526513e86020804b03b935f61ed89ac81a335f406880229f23094476e4f8d87ae26b27c2c4c109761a3c2314f7385320b22044c29501113dbe1fa95169ebb1e1c7e44f138eaa3c4c1898d410d453d6e30c945c9e3f0b24163804912913c5e3c390bc9e271974330865f0626497246fc6ad0d12237a787cca528064cfa74fc6dd1d0302c426a49ffa4963a7c440c9ff11023a02771d26f0f0127fe44089fe9db706ac0d180229d9b18bc3c38e9fa49655f2741c62f119527fe1c6838913fd3a06506838b16f939869508b969a6f34dc6384e5f8bce4eba713c5d11f9137461c893c49a6f51e469b4d83860e0dda377c6f10dde009a6becd7d0045037e71392612d7a4322066c0cd01bd35fe916803d097d233620588cc913b427c7078489214d141e44e85069afb252496340df81be0ad26b3c5e9016934e614a8d389a9b00642a094209a8b08fc1634d3987da35fa693c39f047a024ca754d1faa2e2e9a676c19b19d91cd606687349a1f0f5c73747b387da179c2a087b3083a037c0b848d987e2236267cc5bf1a9933b60c8802299d71864a564ce985860b1c345941c86db0db4a864ce78026001c0b84ce3871a33ac93c4a738e761dba503c38d0712281a3a7c41b071a27ba39ac0df004514d61ed83d714e507b609b87970cb61cd429a874f03d93386383929e99bf1c1ca2e4cdb87be07f266bc66126bd) (ReplayFast.packedGroup 6 0xea48b049ff80c618bc124801a8cb318bc124c787081a18a414a82a319ca27fca6a83e91a6a2c6c8cf824904560b147af805124ca1a2c34a8dd31fa23e8c24686589af7018c7414d2b871a571a40ac3d91471018e0318815003634ac31783ff024a145c0f885ff252a2bf430c84c70c62223c42984e5016e5904989829b0b6203fc08b8111012214ba695c01b00c620541fe83ff176e049428b83790bfe2bf430c8631111e20249128add15a62bfc55c830307ba559a675c745252a48947ea48158036018c1ff85170736006c03181250df20ffc67585170bfe2edc595961b179e49b440a8fd499d70ff40314bb783e214e43089623134e59dc063825d01fe48f4178412587ce07c414a80d9064e022433886db2c82049411f80ff0f7d269e1f39623250a10e2193c0d9064d23e6446888f22ee1f1c9248c6d18922c5a47acc6d18922c7a411c7c71045018e00d8063277a4bea031c01b0bfe018c173861b07fe492c625888d22ee2802173d61b14fd018e00d88f500c6186c2ff961b13262c9a031c61b0bfe270c31a888f0f8e312458f9213134e23e41f18307071e01d4173930300c523d600d88f50bfe270c9de8aebac362e2247ac7f711e9270e30d8c4091eb186c2ff8635111a223c45187c718da26cc5d3482398da312455347f7871e57a23d8c86f1001185659f8b410e0e1854675467d87ee1864263870724ed153e1f080c30dda153c3fb94aa8bb71c1c57e45d785f20a3c1fd84c70e0e52da2a7c5ff10de208c2ed44b388420f4a24ec179070a4b5223acc49018634aa170c0970509006e00d8b6f00360b8423a849d1fce03a42e985d7180a1c1c291879d112618e224ec5d30bae301438392a72b4911d600d8a2905c2006c23a849d180a186431a88910f82223c435888d11463f9c07484010c5649040bb950b09661c1c29185df180e2f2c2a783851742070c48b813d152d12ce200862b0c32160c54b8c4122e62e8224ec01b15ed11d61fd8fdb18090b5e05b9622803b41e4101401b85c212cc00e847507ce2b1c200862b24823f9c07c82b501a6590402482090bce542c9c18d0b05ae0264242811b050a12c424e85a90eea3df47d88dc91ed23f0c085801b1cb512ce170801d08ea2b1c20091f288eb0b5c17084b308ea0f9c3d884010c563f9c07c92412abe19f428b82b50132034c68582092c82046c2f38d07050a12c424e85a90eea46623d8c475003a0b5c31c8893115622344518afd24fe1c1c55c8f5b01b203a458346df8c32312c3838615911a228c7ad44758966007416b848505c215e4317862908061b7c0f98fe701f2342c92082b5004a026447a861508ea270c7b48dc90f623e9a4e1c59d0b2e48f425c48f58132151c29c85b708aa3ec47e48f691b923e648cc877511ea16a424e8fbe8dbf278c3db92f289670b841fe82e12a1600749dc92fa803b270c2ff801d12e906ae2ff8974803b0b844e192130dfe1d7431485ff0c3618dc44688a303d60b5c5b984c71eb614740748465003a05dc0d581a32b5a0ed49c985310b521b7c21c81110966045a36fc75d24260b8436f915c803b492c3ae9213003a16bc916915d0b6e179c2a083e704124d8c673843893870b844e185ff0c3618dc4469177248e2baa583c0a102212bae5e6961b1459270e1fe861b0bfe18dc446917707f6084c0bb875d003a491c46b497593fa586c5ab48d7953628b43198ba690db28e4553863313a51b864e8838b14ed10be31c888f0f8e31244e18633160d0b5e78782d705c20f9c31786290dc210bc7d885d10c22235a370c2e107fa100c8b983e70c5218bc3c190bd03e217442c78611250a59dc104872d015a157e37084d4885f18bc29742d792ea14e431c888d11460b8431784030c520b5c0f990bd085e14bc7f38919248245cc68580e901f23e948ae92ff1ece0ad435786ff1d3e009404b8f5b0bf221b46e3855f23b10b5e17089750a7218bc31485ff0a5e2edc16b87750f6e35ec047934b15d535ee08d81190152500c083806f24592bae6bd92fa85af2edc317852f05c2100c31492130f063dec7db92ff05ae2bac74a4bb7a4aa0b8236fc39b07c6100c5db81ab11f20c1c131870d0dbe4dfc981c1f72b92000a97fcf7b1f6e0b547b352fb93c64bce56992bf8c66292a95cd5fd02214ade37689f0a52b1bb455c526d8dda2c9a92ac40323e745cc8ae51999efa3da416a8fc2a2bb27f45338633169525d6317852f12e942f62978fb09e1f18bc6e8c52f1f7935ee1fd92549adb1b2c38e82d70e2d26568f985a892eb18bc85e46e18dc20f4a4a4c619189506f60de89948e6b252439a484f87f225d212cc60f109d018603082589a3f166c7874ca187d2524233fc67f047130be1eb91988feb10143fa4b4d8d0a35ea595c39b0e890c9e9ac829507fe577c1f2832696170fd458547478c461d1a12cc6ad04b12b561c2876a8cc70fa433149bf933e26fa548c3db152d28661ed833a93bb18041ed8926932f0e044cb49db98922caa221c6010bfe29821d4c3db22c606f449942f7888a110c65042e194320b8430d82f7233618dc446917713fa30bc31788cb16ad0bde50c82e113b628a41fa83a92502564c93682f725f22cec1eb80d902ce2e824edc5ff0753286417083f50c3618dc4469177042605dc44c882f29b603cc1d489db0eba10246e88d1e93b7))) (q (ReplayFast.packedGroup 6 0xd948ae83f3135a25dc7f44475882218bc3c392f314963394964899f158e465456e442f882218bc16b81f3081e1e1c975874d085e0a54080933f05da05dc03a824f06d6310c5e9853508e910be2ff8c35085e2864550442f87e62de216bcb03037a2a820b3c17d0ea6311200ec42f05ae007400d86e100362fcc2ff86170c6a223c42986f9166618bc3c386ed17d654348a280b702ce172a370c5ff17e6185c31a888f15161f1c6248b328c2b02bc168442588060d5421244df98922c52217c7b705ad0b9e6248aa085af007417382d70df218bc59986ed05b50b5e00d862f05ae18b49b885830df203a42e58fc12d961bb430a8b1485af0f9c37c842f09be49ec1bc85ff0c2e18d444788530dc233ac94a82d715f91b862ff86170c6a22443e086f9003618bca5d813126c618442e58fc112261bb409f8b4089bf17fc30b8635112622ac26f8ac707fa25d226fc5ff00c62ae493f8afc885f006c2ff8b032c360ff45e942e785ce17fc00d96cb26e203a4217861709be18d2217d37101d25b2c54c42e7803a17fc00d82e7085e185c5a48635111a223c8bb87c7245e31bcb0d80e91afa096c17886ff160d10be5448ae50c362c6c62542e7803a006c41185ff25f61be430b8635111e1f1c4469177080610bc17388f914b61b84376839506aa430a47cc5ff11e9208e2ff8b030c36312c44787c711f10b9e2ff863510460b9c97d442f8bfe4bec031842f14cd23e647a8aa089bf22344518a4722b906ae97193711db208a4101401d984e00743db81ab081e07cc00d84df052a0404568933e89bf06ac00d862f0f0e137a36dd219194906ae00d862f036206ac3c396c715d10b469da8ca4824b12c4297401d984e006c0928ba50bfe00745df961b15d1007606c83ed25c6563c76c801c835717fc5dd4125984e06ac09282d12d9617fc30b8635111e1f1c446917725f6532cb0d8c6f074a03a436d80b703fa29fa168c01b2d9629ac09285ff1896223444791770f8e280c92488f88357309c00d81ab05a217fc30b863511221f041f284030a2e3a5406c8379040604c4a5d81c302fa2b720d5cc2700360b442ff86170c6a223445181ab25f64dc48ae80e9148f337c46b41ab8bfe018c0d542d187ca100c2ff862f148e3a5406c8c63040617943088ce70b96288444b8f6923520b4416989051605291e5238b0326e203a454cca99111e30d46254a998bfe1f1c54c86df16f1309e3178c27196a1fde8ca8ce50fee1e1a65ad0bd184e006c5f9830707d21024317925503e635046168787196949562ff8b6523e7018c57450bda772309a5d2d0bd1749476611587af061a02228ccc1a525c542f62ff86170c6a46644474b498c2e18d444787c7245e2d24031854314bd309e00d90bd07fa309a5a4cacb00c62d22613c62f2b1e39842e58c26a17b006c85e85ff0c2e18d44478f3923331f1c8cc51a58e76558a8ccc5ff151631b45cb50bd9e722e96544863317252a6654c8c6d17493f6e06c8391047a468c22382970b62023c13094869e270fcc19d4343879a0f0c1a14f0f82fa1d4c2c34bbb95ca586c5dd4e958802036463196411af7179428b8f6124524902568d3691885291e2ff961b17a523e65238c6d15a1208e44788f91045018e1fd94ca8037018c00d8a28849314e4b3b401b80c635ec5c0801b0c5e092496b8b3a9af72e040318be4837b0f6c300861b07ea18d449381bd2b59218643091669abf0bf420d4b8180c628a400d893900c62bdc031861b1702006c30d8639111a45dc1ff83a8970318e4446917724922f2a53dcb810a8629ea520ca4118da2b325dbc6ed05fa0ec2500d5ef22cd24d65938bcd126a29fa23ac3812aad090e121828a853b3a7c14e84d480c7018c31584f900350ec61ec91a5076211d232cc0a10235018e32c806313c50b5e16b950c8cb3018c50086590bfe186c31b8899105e2874b4489f08cb3006c03186591403186c50086f9003610343de92b70a2e2edc51891731656282c695c73b1fa9280630d801b024a34ac9de85ff0c3618dc44787c7142a274450583f919b628044824d2b8bfe18dc44787c7111a228c00d92130fee1bfc4e888d71416131c2918cdb140303a405b86da8f7b27c42ff8637111e56dc4e846f3873610921d4ca012495084612d94df06de05dc1088d5e80c7018c31c41c787da03648d78e950de5018e44c882f1a5635ec3de83a900c6071c00d4e8385fa2aa20e3c40d0c5218bc3c395730efe1d540e38e831d2b0fb414a80d9233d19c614a86709d072b741c6943d07b22ae2695c0630f7a2ba2575c7890f450a7614e82ee94a305940a989ff81f603fc01147bd8bfe186c31a83a91af6186c44691772492226441787bd2d122c9c2ff8899105e006c14a80d907ea25dc8d18aea8f7b35ec03187bc886b10140f883ed052a036421a486dad1229421d4c06313fe21b41d48639111e22643e3882f2b8e34ac20d82fd1472267c55443a98c36312c30d85ff111a223c44c91770f8e20bc9248d7d11da5a241d48a5090db27fc031801b1d061d7431c888f0f8e571c3fa92d710d93a0e00d89ff00c6186c3ae92130dfe312c3fa8b078c36223444788931132228c42988ab105e2c6c58383f512ee396eb448a4e960f294c54286ed0e2e5174a8686cb01d202dc5838a8096372264417888f0f8e22348bb85ff1e26) (q (ReplayFast.packedGroup 6 0x2740ae81da88eb11d4923497987262e9239ac0d912e225e40c98734829b0e7c0a64ca187da32a406c82031532052c4ff497f92fe076a0a6c703029a3282661c8532d3a2a6265ad1cb06b1323e1ef952898ff0f7ca1c873b23813116a1c946f1b0124d649a88b498870e7c8af4c27a93204040c6819304562a625e4c09d1791300e3c38bba979331341cc825b2a4a54e47ef86cf061d2eee316840f29792e9661083070ff605641f5930525512d2669a8703852a1c0a58dc5c903bd252e0a2894a960f03cc66f4ad1816e08540748a99813a044254ac38929a51f9e1c487e6879f1e341e7415d829a0574011494b8e76252a381cd271acd1c061cc8d1a8dcf1c143808c888a6f08f41cf9206899316e49a94335830a2bac19a429389921c0c37382930a6d213e1c1884e92e714cc4b94a91800a052253dc61d28ba53fc8cb4a418c124c9a4f3cc7f1c51276ea1b923f1a021e1435c93ff2d521d7a4d3cc990509069e4588221261a0f240d381a1253925d6413893590d63602491ce9f1949241e30e94e091ef1b2c38b48f5a3024dc4074929e91af180c2638cc290ef0bec17c89e6907f187426396b68f9718ac95a45d78c42175a2b8c6090ae110de21b847a82a30fac6418151087208223c4c3f306f60c0c48392a08dc3181c37680c318925094a5346c785b21e0a30ac37b109d175630395dc8a3b119428e4567a4160d24ace4437a3121aec96682f084df09bc51b43b18c3a337a137c26f145250bc4e88607288e27c495b8c4901861f2c42a94a7145909be50e8a3704de28a421b86f913e24adc17e83b113a2159c4f18a47045a282c3a28d2b1461159e17e9689105622ac38e8a230a5a3ed221bc409145251ac4e883db086e278ca1b950b13fa22c451a8a2d05f60fcc074861d0832349466f44379452159c1fa8a2d0c423a744d980e9124509be50e8a29142a09bc4f1840f286e27f44588a2d05f603a438388c1086e1be495b8f80886f0bec1f88a2928d627441ed8419104e20ac3e388ab03fa1c6405b86e5086e3dec163852d243909be50e8a1507e228a413789f1256e0bf41d8961913a22094415860d22ee22ac6468a350e3a23dc511426f9452159c50e946b13a20f6c50a83f111ba28a42068295145a131c3108383133e25944278b0b104a20ac05b80c1017605fc0c29177114622ac3c4878d042a1e8c41f80e929160bb437f851d0baa1c5c3729415058e4eb413782710746382a2eac6c70d9611ca2b3c9fd137a28b2132c1770eba0992212c1f107da02221d3d2f111190e3e3708c6c835710941c7801d00360e9c2b38c0917961754207862d03564b8c9b896cb1ec232ec76c8cfd0543185415045d582fa24d42ea842b2b490e9e1c7801d0036159c43b88d7250256ac44c882f111a20441d38be491af00741c78bca90ef2f2454a8be3070a0fc447a89dc8acf1edc212c38f0036159c43b92e319761092168c2a1270a0b42212d3710c5a103c1c7801b084a184456d8e9f05a213522b3c8d7071e006c0d8801d0c5e302457b817b12ea2f9421286110a8e269c9b180511e12159c2e78f03090a02441ab8db291af0e3c00e801b25023024ad5888f0f8e2904b0d8a7a871f235c1c789db148f4b8c4aa9371033e10e4947897093b70e3c46b822d084b006c31785cb003a1d147e28c070e762e821c7c01d15ee00744ed801b071e235c6048c5f2b26532c1fa8be4871f007457b801d11ae276c1c78a470c7222348bb8c1f07f6185c1f5842516dd291e00e8a19803630224edc8d7003a006c1fe8c0913b6006c00e88d718120ff449a4a03872a10924edd5a52b4625d637d8ba091eb186460148d7803a2a5c940801b003a23d460495ab113220bc30b88d717ca2a441c8838d11f21f9c17e8b6f0cc62cea46bd2810036007460495ab111e1f1c46b4935ab5622348bb8af720d22f9247cc38d2be523d69dc8877a502006c00e8c092b56223c3e3887711af31b45d04877803a2a5a215c3f90ea610aa411c3c318391b8609d838b2615124e3e08493038514d60218ebc89bf20948c0929e88eb45e4950442f95f60f3467843ad87ce510a1d5c9db150908b64aa887701f20b34438822d0782034c21c81a528e50d962338ee686832d149708b7885cf0f6416bc2fd254904ce17e8aa4803b007496b82d70266007400d82e70c5a2d141a084f916290d062ff86170c6a0fcc447838d0676496c59f83ad0756317c26395a10f550b9e2ff8b450c2e18d4446917720d22ae20d5c3ed01b206aa16bc133003a104400d862f2b1e04e62e58f5c82670d9400e85ff00360b9c30b8635113220bc099838d08360bf452d4133803a0d9400d82d705ce10bcad785ff0c2e18d444c882f1af2223c3e3862d081e104431783412bba04e409980bb08ea0e343c388f5126a1dfc1c8825b0862429c8ff901e88eb17fc30b8635111e1f1c26f442fab5e17fc30b8f1285cf304430c8c4b111e1f1c1738b4485af0d9400e85ff00360b5c30b8635111a223c8bb87c720d2292c6248ab8874f0fc41d3963486cb006c00e842f0bfe185c31a888d22ee41a444c882f082218bc3c3847503e6103c92792eb0d720d9414a8c8f082218bc3c3924f0dfe22344518d3f11ad0d9600e84110c5e1e1c00d842f0bfe185c31a8899105e22348bb906908ea4bac92786b903e64ffc937875f0532) (ReplayFast.packedGroup 6 0x459a218c62d081e3d8421d868284372e4c5be8b8f14d2185c3a987070c025aea0a9c195003a065450584310cb60f94a4b819508624dc407492e302ee472432d866514ee18bc68591cb02a6172c51096711ed20b545d48ba317061d4c10d466581ba4dc407c862d081e542c3e58d0b01c6025c11f86f102360a1429489b88cb710c48e4937101f203a497181950c5e29dc32d872f0c1e054c0d280d708b2180458f8ba705f21c1c3509615098a5a620a9c60f25c618b420791cb15b6054c26786650cd2507a397ca0b0c5e05bc2e596711759196e0ca84310c5a4dc407c80e9081e1f2c50591c914ee18040f9865b266a13145d386a18c321c1c8b3885b0a45196e8e48a7701ae18bc0b78097023614a42e896711efa0be458e421b874e196a0a9c62d081e183c5028ada822708b4350815304363c5408943138e5e0c4a32dcc2b14ed10ce3f7865a8863065410e8b968543100428b4195832a0a821b8c43126ea32920cac19526e2342c97180f92ade146217ad3710c5a103c65780af22ca3292150c40f043a45cc15082f507d218bc3c389c485eb103c8b9843285430a84207917314390a86207917306e20a840d592e326e218bc3c3924f05ea46fc0cf8cb9251d0a861b888ff26e203e4207862d1ec20a821b8cd9106e2006c48b862f11fe1e1c17a4a6385f21c1c30c83f719c21bbe42b8800886718bc00d87870ddd0bd6316840f03e6493c97582f5086523fe80b8a8b2bfe2fac5f788ff22cd28162f9860f170a15d24e2c40f03e6493c975926f0d720a6457d485790de215c8ba863092572e0439ac61326c624ac104421d843a2d2c208862f1806087400e8a050c5a087420881f30c5e2714a67890f0c264b8c3c387350246493c97586b927fe42e438649c5a592271239ac4110c5e1e1c39a4a5d85f6185c7484a05843a115c1ed83f325f228124d6c383162d1cd62088fce88af18644d6442f8766318c654814b0bd21cd200ecba1003a282a10ec42f08ae2dc495a821d032a110c52e83f1070653f49b892e314ca298c07481770c2e1d4c318888d1122226440892f10f3620bcb0352b588ae291a5b8c4570c020f6c5238195081e18b4a7e93711ec203e40ae8b71111e22643e3882f03fa267c05b8b4f018614dc5844b71ab562db44a48b70a4ff20b443795ab16f1291e0d589fc88af291c22b4d218c5e300a22bc4ab14ce49fc1ed84110c5e1e1c22b8d21111e1f1c95a916288af493c97586b90c5a18040f9860f27fe49bc97b8d210dba546444787c703fa02dc22b850f192a155c84491410e2a451295ac9fd027a2dda93fc371081e18ac20881f30c5e1e1c92782f513fa2ddc5ab83f1250d42ee9ff8e9f217534863008635185618645b8442f885e291e3178411180510be93f801b081e10440f9862f0f0e493c97586b9085e49fc00d8d21148d49fe69092b5095610443178787249e4bac35c840f03e649fc217c3e9085d49fe1f982fb24fd4ad6208862f0f0e493c2558d210c5a103c0f986ef05ea4b5a690cd2125694af6b08899ea56b18040fc92b48ddf0374975924f0d721d54377966a9a43104431787871a42492c95e4d21882218bc3c392eb249e1ae499184110c5e1e1c927862d081e07cc17a83f3135a18645169287181d291e9b880f90c5a103c7b081ab13a20a8652385b10c5a103c7b092e31db234149b883eb18be56641508d20974b025c08d4195aa0a0e4c0ca895517494ad60d5801b13a228d41ed92b485eb4cd426782f4a4ff2a8430b927f121e56bcb088418a5af56f4ad783f305f6491430c8a9aa57b26b430b8c34997314a407e8971087632e24d6c3db0c0226b25ccc61717310dc61c88370a56b185c4d6421d8ff652e406980c704394a763008a76a2d318644d648f98c3223e22aac1970c5616e496591690aa94a3e31792858b9e3f2293fd5af2b7a491293dc3d913e13a463008e90a4ef4a8c021803d02210a860f9872305420f4a1afc40103e60d7c1b1842107a602bc6524323864608c414586c50edd496e18183f72ac24e6292ac3fb28d148c68c793970ed525fea73815b12fd1d9e51982ee83ab1d9c8bc843a806b02540ea8034a37f4bdc32e91be84b3113c12c924c8bc703cc6704259899e142c9d18258885b1a8421644578a1648c422b85e2a45f0f049b552198016001c0db520780de48ac32b51d78096117a3a4d3ff1a121d2265fc009197d024604c80910045431eaa190c6801f05a400751cb9db24a8a0b5c00702d54706299934125791b6e0ef81db013e17220ccc199031e08aa332c70d0db5087628c85e70bca490410e83c701fa25c4332812ea353491c07987d522ee1ffc41287072c6d463607d950ea2f30c340a79472a2bb3eb421d42a587ba202415287929d7b10ec75e50bd8a5256ea7f4c09d23193d7604e81129e270f84a60487b87c21bb40618cdf23ae52aa0bec3030ea605f44a3881310321e4c43d85e10b0d3c0e294850a901f02844074ee782f20e14b1c4a7d87e229f2647c09f101f14a408943059b02203c64741ed860a07b24b7d3ff12dd3af6285850d08b213440114dc1813a07720bfc17f013a0cd46e04db3833a1c026b3c39f03b534ce69982149a7f084c699d177104a5862695c0b71531349e1c6952e99e331cc14b815c9353027c699430b879a0c2c4d44ceba87605144054ba581f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc2e9d588cc8127351c28c80230126548a02fc05f062a018c31787f700be0c5403184e9052a022400d8b992d2e13dc193805f062a018c27482951ace272c31b888d111e22648bb87c7105e2764507830b191a271c9bb85d489ef006c193805f062a018c27482951ace288451388ff14220e0c6258899105e3094b4b89cc864f017c18a8063064e13a460f8d670112006c5cc8637111a45dc51a89e3191a2852185c9bf13ad02262068d3507d2037418595df011113a618a80630c5e33843c3805f081a34d40d583e919ca0224185c3e9052a037485c8cc70592467c185802288fb17f45184267880a099c6c1435782ee266212fd16715f1017e02f81ab0df218bc51492b719c20b6a0b4c1ab003628d202fcd271f7a017c6939143251e18bc18a80631c4e14e43078fc919ca42e4167810d021e3a8473180a5011e05a408e8bc302aa11f42ce85971dba3ebc2b084cf09d200bc8ff85751eea1cfc12f802680bf349c7de831500c6349c8a1928f1f9218bc713805f01fe374c307854719ca42e426b8169178611f42cb8faf09d201647d1848906ad017e6e9860f0a8e339427e811902223f6427584f7266a165c9f18fa30b2a3c447d7802d0d0200c4244805f0895450e69385291f7942e614d80fb09a2032c05a50698a52024408c811b01fe10ea82ac52924990c2e07f830a82d310ec011845902d2025cae5426981fe09a27edcaa1191a29fa535c61714d528ce3858759097109a6a2082f104d228ca4e5c6010bfe272a7e7d413111d3cee5db89ee9b23482499d4243812e090a50bc31109e5283e4e58a0f133e285a6c7c3e10c0207ea6b3c3152d96018a4f5ca1705fa27aa660c6cd0d9e009a29dc4f30a763302693c62f19c21e1a67bcd8f19ee1c44389913a99ef450c38a913c89fb046427e811099831dd466084f299c30c549de8062850f097c14346f387c61bca663c29507d233da657c07706e132a63878f3a983f18044e84ba993c628543e7c7cf1919018e3db8062941b254454d4063970a216c0a98063141a28745d483f30c2e0bec74889d09753287462f89e3146217f447681891fb62852506ca0d1752307c0de89ec983f185c1f982fb1d22292a506cba9203647ca4ecc9d9191a28325d4d16b0355018e5c2885b02a6307c0318877143a0fccad78419104a45dc4f192471459018e60f80630c02299480d8a5b05f60fecae7906880c7018c5d44c1f983e21dc65483fb143a32bc62f8a30995f185c2fe927b2489307e6548c5f07f6307c8bb888d104a018c9c895d125c22d02654cba918be28125d4c9892b562264417959515d12e8e08c8117011a10ea5c2c7b70e9d2e0e30d94f6970333ec516491b812a246a5b8c5bf0cfa14a404f868302322c763c581e2932b477c4ca4b1786f2076a584c5fd18292bee0798b3e952352b45f74a658c02292a526c11728b6046a40ad2451d222052522c6010bfa2912510c1ab13bd28162fe8afe93cb037416348ff8356286a3a7c85b11fe054c3a789e5002e27b624d8a9a93cb216c4e9ca8b0c021a9c5f549c592a22faa4d5c6a7150925463e7924691ff054c42d874f15d2292c22b8afc8e9f23fc30d874f138a12ac61c81ab144e286c62582fb113220bc20d83831fb628423a7c8ff13562fcc3a794b9273a02dc5a2895118111d3e62f83fb0c360bec60a85fd295a491444c83d9105e1d3a4d5c61b13a627949d58159184252e49ce959301a6031c21c8ced011a18d40ed889906f220bc4d549e593a6006cb4d83fb0c36126c17d89e5105a21bca568c0e93a7274c1fd801b2d36574448280f317d5279698c841b071a27b247fcb0311fe18bc4c48c39003603643c391a32cd60f2414c86f10f4d23fe47f89c59872271247fc8ff13a74eac0ac94b901a6031c21c8ced011a359a47fcae92c2223fa4e2c4ab0035262617d82f9155523fe1f9931908360e344e9485b81a22d2a341c09f0d05200e04e94868e0b05644c494b88dd7415418d467d8b7e457a068c7b701a10d060ae81e4832b00bc54840d182a606540688ac70c362d945bc83f50682299c4278c2b1d2227745ab888f05fa0de43e38b1522c60fa411e8131271d0d066108c39068249fc33e4537a2c614dcaee442b831210aa068c19502a62b1c5b2861b275603445b7919b1896223c44c87c7105e19f41f48c3914ce0e7c04e823d1902577405b8ce881a30fd430d939d14ce18044ee8e9129b60de41c182fd01d22d5c58a8307013a521c13083e901a114de09880b70a6d07b6365871d0e361ba4375870503da21fa3f7c1b9090a027c2df8529010638920cac19516951cbe8b38ac08cfb2d94b448b14832b1edc0ca43418bfa2dda0cac153148e18bc3c3819516ca27f4563834107d24e6c0988ac70c360e3469392e716f205e49258b56832b0654b4d8b65158e27f41a0c1bd14cd0656317878716ca2b1c4fe8b7707ea186c2fe94ad2c36532c44c882f032a492c1a0465b87b20bf42fe92a4843b0bf44f2421b85fa29320cad6891611054e0a9821d169636445b24153843a06540a9865b0436331c9b880e91a462e9c5d08b890cfa2c7a10dd2e302ee4dc40748d2329fa2e4c5be8b8f171a185c1fb870728ba219440186a1163210bc10d46a185f2338232dc153032a53f49719371094e05dc0748d2314ee18045d38baf17120e9e3838753074e) (ReplayFast.packedGroup 6 0x5b2c9b880f9045e146404a84590876013c3928b57032e32bc2188bcd178e1c1c17c846720b250448364725ad964dc407492e302ee1c9430087ef162a1fd61d38b3e8fdf1c940f496cb25c605dc0a987ef0bc30fdc181861706fe1d4c92d83590bc247323f7c7250c025b2c9b892e3031a054c07c8519012a10c45b98b6906fe1d4c8b3949318f91c960c984e32d964dc407492e3031a054c07c8519012a185c533843115362a3c1bf87530e0e31f442b88bc832f540c07e80f9045e065c2dc85270e491daea2c88188e4b14e447241938c5e5b2c0c992e3031a4dc44b88157081e18b47b084392c82300a382c2fd14011b6e1c485f7913220bc6af42e38e760b8a0c9d4fd03261b6c60a86012d9617da377cc0d16ea115c5f646db83262a7a33cc825043746043504193ad96054ca7e85fd043651143e3888f272219e40c98c111292302233cd6cb02a651143e388271a4653f444793910cf217f48b38be884374dc407496cb29fa348c10d8a668cf303845aa92e1164517de0a992e302ee348c30b8bcf16ee0c0c1fb837f0ea618c4ac883588bab131c318888d114621cc2918d5318ed15861fb929e85c70dfc3b54193989e348c171819326e203a41cecbd3168a298c60841938326054c971937101f2146404a8c4f195e063469180930c5e1d1421885c9060a2f345e3873b08ce441a171c19302a6313c5bb8b790c2e0e7210dca5b051e0b8c54d8a7f0e0e0be41fb821a83270274a4c81010326063421d81108a37329427bd3ff29d10e76b0e8d80860b0c0c1bf830485c7185c61f421b8dde0b8a0cac2fb04350586b658152820b2ba437682fd2121040e90c95fd23e2039a075d0b920d1024e082810302c20c54049815301d629945c280d12b56226441784f682c30c54049815301d62ae2081cc2100bd03ae02f8105184203ac3008161062a024c068901b02064b844129177248e2a6a075c10500be308418a8093170a185c31a8899105e223c3e380d107f656b40c0890501de03ac0798161020a151c1ce831500be06e452b95ff03f607f449d8194873b4b844e94161862a017c1f1810518ae024c5c2857902c21804a4b830682c30c5402f839d020a024c06883fb02c20d3ea5195ac820b0c540498b850c2e054c0688105140a146c31a410580be15840828315012603441fd834f170a185c02f86352b5a22640c4882f0baa0d045df92e1164d175652d92e11515041618a805f0ac2024c06883fb069e2414ad680f302ee18bc18a8b850af204140ac8a9a8ac3350cade434f862a024c5c2815301a20d3c615851b913220bc55c84f7a5c21edc57443578bee33d21a7c34f062a024c06883fb0c022e142bc805f0c5e241461595ad01e6223c44c81770f8e20bcafa92e1026204145f5434f862a024c06883fb0c022bec4824105873a1b6a049c05f05360d3c1ab8411020a024c317878700be0e7c56e838305fa415a1abc1050a350d3e0828356860f29fc3e78aa0842715845f941e194f21f3c544410580be041461094b503c20a6c1098307069e0fd430d9619104a45dc6148fda860f186c0818635113220bc2ea429b873e0c1c12d950124c655bc01180fb05363072109d01b042656ac5f94213842607b65f98189177d078602f809d073e041461081610b7207b40f0817709ee0fd48b09177104a58648bb88250bab296c4cf8b2689ef017ca5a81051842084c30d901b0c6d084e30d888d22ee458427b82128b2b1f3c59345618f9e2efa274c6e501ee13fa24ac3f115b9041602f810509d2104424a80930c5e1e1cb088341073e3e4c7c3959725ba3a0a2aac7151fa1146e04993bd15d113f692981da892b186c02f810502b218bc24a84e908220fd427e83d90f0e1fec7e485fb0b9256b4493809f02ee2c5a27ec4e90822125430d810500be18bc18587870c6a22348bb8979164e32345a244e980be04140ac862f09d252d4a6787870df22f943768fd889d313a402f449580be04140ac862f296a533c24a87870b7e374227bc3f9177d13a6a5a8b3286830e4c382430b8bfa2d020f6c4050615061644787c72c0202fcafa81370172061419a81ec820b04141a0835781262ae21a0c10500be52d459983f514b657fc30d95bd170656b449380e902ee0de41c18d1b164d04161a095bd0126017c57f94b515d20bf4049805f296a2ba457e861922ce205444683f110e62b744ac8393020a2c0a1a0d5bd0c3618d444c882f00be0d04a5a968915150d06ade834083db223c3e39601017e02e4afa81370f2a224c455884d0d9607b42488c790a350d0630d8635113220bc02f94b506825a245f7434185ce0d021a7c95711310d0602f94b50c5e1e1c30d8635111a21cc5f5834117e625845df839302090d0602f94b50c3618d444787c718922f944c195f5026e580405c80bf112622ac4ac9573177e1bfc1fc951f120a016c00a87950f461fbc5ee86cb03da0c9e63c87168617096caeb4105860e1fd41ab8c3c8207180452d409b83122c2a049d37100be0414049809b0615024e0828cb300be040c0ae862f277a34bc143862d081655e459c809b19ba14641a78093266647543af83431aad0a1e0e892e2820b017c1cf805f050e4dc4081810506810a1e02f8d230c5e4ef4697862d0816017c6a783270cf2356c392875f1b260a1a193c5550616356c8ea93f9190d)) (q (ReplayFast.packedGroup 6 0x20e0028b3306aa180418d861b0c6a223c40487c7000a020c0498d8f2c0202fc05c813113062e5c20d8bf30b7214e46aa932f177e1ccc0bf441b8c02186c31a888f0f8e363c0498b97026a260c5f581312c0202dc0a18bdd017202fc449884d0372119c20d4351879e124202dc6010c3618d444787c71b1e04d4b0080b9017e22443cd889311560fe4a8f837f120a016c1a8876d190a1e5439c87370ea21b9c43f86e90e2d106e3658491079e0e9e07881870f3d0d560028a8a866b463c9cb839c86370014154c19315d1084604f852911a107860498b1e832b027c2278529274e12ec23b822e817b02f4552411f976e2afc05ec45710d9001605e80830126047c00286010bfe06545364005823e186c31a8899105e223c3e383f52b5a05dca6d8547037218bcb0c800507ae178449391632bba0de409880b7111214bc7ae411f83262ae408f809303261cbc5db819315e205261c483a6823f024c0c987ef0e5d02f6041811f017a135c2a381490c0206542a384d702921804049885b12a229ba0a4c61b0372536c476863500b6223c44c87c7105e5a2400283d70bc24a948b195dd05f6050409a80a5123e1baa08fc083017a047c3008149032b18e41eb83f5111a22648bb882f22c203840ca84188293024cb088e5a823f135c2a3861b0c6a2264417888f0f8e0fd4ad6817729b606e4b4480050bc203848b195dd0282029418d87ad002a1c04494400580b6024c72d892522c65774017811f0292029400241438b8a23f205ec193012618e405e86010db628f205ec0bd026f064c55c40bd8c72226441782fd08360e240c980930cb628f2041c08308b2064c80b8093088602f45af86a717cd02f630d8635111e1f1c04980bd288a216c3538b8e817b26ac52f40838106116480b8193012621cc30d8635111e1f1c05e8a8712b22cb205ec4590126020c80b819310e6186c31a888f0f8e04dc5298a830dda23c4534885310121c9454284c728fe529c22280bd0e76050c544817f1b6635f20bfc3dd06060dfca8f953b064a0aa40bf4143881a186c31a888d22ee07ac2bc890703c235dc1cc8354826f25644b0408388b2405c0c980930422110c30d8635111e1f1c0418b9119b602dc64784590106024c80b81930886186c31a888f0f8e08445c88cdb20be04d459680bf01721c947f186cb013a04dc5dc825b2a4a0e648f582f0826f260430d863511221e6c449884d111a45dc1bf8c8d2a3e1db45f68177066a1d3448585ae8107116480b80930326110c30d8635111e1f1c10887250372511458c895b1b1e580409b814301722e3c2158485013e14a475a8e2501e22bac041442b8c3618d444787c7288a2e3c4ad8b8b08562e4c0c28db316f9061630d81850c6910ae5c58b8f0af214cc2158467086e2df488583992715084622c8725032628fc5298a870c3652b444788910f361f1c4469177012629a4206873b04223f8c294912125a24474407907301ae0aaca768f5484231cec3658a730ed20de41bf874d042229e21bdc3fb05f2459c3d885e281370dec04d44598ff61c9422c83db0c020fd430d89dd2b5a18d41bc8177111e1f1c9a781fa88b311643fd419582ee065222cc193119a1162436caf1176e2ac2397caa7159a2edc51e425f832629144ab87f70e5e24840a2825e8e5f0fcc39747fb83261c9443687fa8267262409949578326290c36d91668ff7291404984590ff6205642d8457159d1fee0498aa705fa2b3c30c83a7102a0de41f88ac927164222392c7fb0e4a2a4c0c9809310e6186c31a888f0f8e255c4bcc959165a2586a228b1892b331246c78be1028a2e324abc72503261fec43987fb0e4a2a4c5428a5315061bb430d86351986223a439ca3f15565a1456f47fb8e4a2a4c3fd861b07ea18d4ad68899105e545c5498635113220bc0bb819301261164b0c8e9113ba0bec42d870113591fee39281930ff6024c22c8aa7176e2b32392c725202e024c0c984430c3618d444787c710e6255c6958cda92af186c31a888f0f8e024c58c8d2b2c010616a8f83f9030a2412439c725202e024c0c984430c3618d4446917710e6297c9238a8490e71c9480b80930326110c30d86350c5e25645348a870e7622443cd888f0f8e255c7f14443a02e2b2c22187c7111e21ca4acc5292b15255e2e486cb0ede1da41bc837f0e9a29e40ce94de90e7498431847258e4a21cc466c3f50c36233447fc38913b923361fa85e10bfa2964b08961890e71c94436c1930ff71fbc31c87f7911e22643e3882f288a2acc3fac2fd2a9d1fbe31c86db83261b6c51c47258e4a0fd430d84d70326024c22c860129b618d4ad6888f00b61f1c8b195dd023e00bc05296c3124a1baa392c193012628f452286390cb7223c3e38d2b2bb917861fa861b07ae4a9431a95ad124e22640bb837b105e065222cc09314e2293c32d8a3c888728fca228ae2832b0654380886c87570eac5ef439d86fe0db63a98c7c832f42b4155904e8327064c1b69371032e03a4691839d03260db40cb96cb16f10e9e300870486db064c27184591a460e9c1b68a7f164e153c5e543a7ad96064c271937125c611640a9817701d20db494083a708861fd21d3c3a71535110e0f485e086db064c27196cb08b22c54221861716de299c5b986ed01860db222cc7251a462c9c0c98d23081e18b47b092e3031a) (q (ReplayFast.packedGroup 6 0x12e4005800702be4fa2103c6cb040e16e46aa90b506fe29fa103c289113e2a8482c833505f229fca578a66823f0014201803518ae064c08f85c50742457c211813107aa07ee5328a4b15fa21840fd411f800a00d462b81930742027408f828b05021adc368868b2bb61ea453287c72c02292a08fc005013a0e8401a8093023e07940af833d049a1a4444a411f83262bbc01a85b9000a315c0c9943114ca100c1d0842301262b4c5818207023e2b1ca578adc840f024c62982f90326001401a8c57149602741d0854f15ee081c58185b90a72079419e961e840f1b2c62b8a650c2e18c444988ab0bb61c6a0f0d2170991047e30b9495073900d601a8b41023e0c2c01a81e106460f7c1034323806a296a185c193006a2ae2103c5fd028a0b9a0c2c09f163a457a01ac0050806332c01a80050616064c002803501261d140c283232b7a0e8404e85a52b7a0f74447889110120c943cd83f9040e1cec54f82e7026213f2192c7c714fe51145e7432394962bfc191830b15b90c8e39d814507ba0dfc181832518fe203440480c30742027443188b515ee2dc470685510ede1234577418595a62eb42018ccb14ee06145c4830b872e07f663a83c1057106161fc85fd0c36258c1f096850c6a24145d0888f01d21f1c0fe80b7191e2e740c28ba685cf186c7e78634840f0dfc181832283bf2a8454f81df14fd00d60028105006a135c37c85ff0326024c173820703d6186cb4286ed153e18c4550888f0a661d1439d8d870f56131c54d4207840e185c5814207949617fc1038afe85cf5a1453b4207a9f250ea01ac005020a00d208fc005020b100c6654035812656f40028193006a041430d811f0c6a26bc44787c71b1e04c46038c15281e2f3c1cb80e116ee0fec1a7411f953e2a840c98005012600d408281df14fe525c1cb9431295e56f4533837b1535041657f89af149500d6ade8ad30c3629dc5d7863517421f3c44787c71b1e04c4ade862f17120e5c01a80e1a172047a01ac85b07f656b427e8177013e2c6a002c00501c2081c0ad931b01a6041401a8d36820b064c0828005040e056c98d8ae90426050c1a84207820a024c31787451cc21e1c7f041df8e760dfc918419b898e2faa082c19b020a038459d85ff0c36490c7b781e08337041409b403582b631c401a931b08aa031c676410586160b9c00281050326024c56983d90712066c01a8aff0e8a1cec7c7839915ba5844b1a419b8322066c21c94e715fe1d1439d8f8f03a63f1201ac15b0b7214e4103931b03be07741e080c7011a00d220dc3f50c36343a185c10501c2001420d8093032603841858af68837056c2dc8c712636011c0638d3719da149a12fc8e1031d041612f810505cf17fc17343b58c2e39ba1d5c3f3158d04160c9825f01c218bc37c87870209097e0708c0904be0f6407080050326024c30b8af71742026c5e5814302b64c6c1a8c439011a0e644bf42d78bfe110c5d3425f84be0f641a885ff05ad0d4612f80e101260c2e1fa82e70bfa2e7cb08951684bf024c0c980e104be18bc3a28ad315fe1cec37c87870dda4562154d16d1529097e5668af515e60e242fb9390831f0fc4b0741339cc25592070c0e1166603840c981330107020c5744133800a533c0a5956901b604ca070c00512be0f0ca67814b2ad2036c619818f07ea0384185825f01d22412070c95f0786533c0a5956901b60fd430d80e104bf4b1c011808d0221063e0c98005186628144af83d5299e052cab480db026605fe57e9169158d04ce4ff8a98817b26bc5f74005826618040f480bd000a03a40c9809324c2063c12f89050c6e1e7c1da83f9111a223c45187c7075625e40bf8b291642131c84a8d550f5615ec597417f812602f4099825f031e180400280e9120a0e940c992610c6e223c3e381fd055225e40fd813107561e7c0bb83f9037231245da8d5517c605fc1cc888885532e340618b1884bf02f459980bd0266024c5cb825f17de063c300800501d224141fc8bbf1aaa106c5f9425f8c0251143e3965917d5063e05e82a88293078c0ed85c502e504ce05e8a8a823f02741cc950104b641a47ef870b08d502f622b8005017a03a430094da81c303a469940bd8266115c002819301261cbc07080bd0326001422b813301261cbc08f80e18c0203a40c981b9059e03ec07f886d22ce2234447889911461f1c41791632bba51140708141026a0524557890115662aa484a8f5b0176050c37f80232426025455a838908de47fc1e7839904b6379a0a1c18f22f104ce22b80050326050c0998143092218040f4819304be0d44921954e8923064c0498814828718040748193012603ec07f8491154e2ac430c9167111a223c44888990fee228c3e3879b105e08bcaee80e1016e2aa40a18d55155a2ad41c48525139231f2248c60103261244416886f22ce2bf2248c09303261fd4569446b8eb6221a22cc3992aa5115e22b861b000a03a41fa821522ee209404995171cb5115e0c98093147a29944ab444587ea186c47f44438d4e216a215cbeb0d4e2d921a8c5dd0c3229ac6aa835086ab0e240bb8b0a86a32ac4560878915b10c6e6b686cb09ba123c2c0846b19121da2041cbeb19f62d92002c08306aa0014599968517c905fe30083a72d0a186c31a888f0f8e363c09a897d2c0202e405f8893109a2f5c365846706a1) (ReplayFast.packedGroup 6 0x1400b88d5005e001400b8c27081a2d2456940d181ba42e40ca880e805f005c01780050136309c0684035aae61c243d3401781e200d400a8005002e100c0f7917105ae2e8200bc03501e2216c1fd809b0c022414079801717d500d60029467000a03c401a8ae910b6001401a809b0282081c40a414187e6297404d40f1800a519c078809b088a180421541358c02459c44787c719b602ec82f813502820e9c20a878d1bfa201417f40f1800a519c07841ef81ba1a0a078c015013e026c300841b085e26bc0f780f115ca2b84571821122ce2b7c44786df0f8e03a411b8cda81e3026c20d842f03de005404d860107e60e2482180b70d0603c20f7c9af0c022af456081ef1b1a0c6a0cec19d1fd110be00a809b000a4dc497194fd01f203f428c8caf01aa0eac4d786ee8837185c04d83df002a027c300841b0c62223c44c87c710d620bc6c08cdb20be02dc09881110d0603a422a842f15c21b7c56f4455957a2b0c22c831a8837185c2bc809b07be0054300800526e24b8c69180f901fa03a40bb8519195e03543418631111e21ac6c0841b075610bc5f086df17cd10be1f983b4875708bc1d5441b8136185c3008631111e21ac6c087c7000a035400a905f02620eac5af846b16a50eae04f85c508aa554c7e3827b009d03c657480f115fa252457b41ef958a355456141758a32195a00ac01502ea001446a81ee85271dd42d641ef881a07bc0028b49173907be0f78bdd088a026a0f7c005184e2bba0bac17501360054002946707562f720bac00528ce00543178c0315dd03be3ba900e802b005400288d501de0054206800502ea07bc1498b49172d0a4e04d86010c3618d444c882f000a267c5a48b8883df00bc00a4175802a03bc31787870136180430d8635113220bc448879b081a00147b786cb17922efc109837f0c5253743b640ef800a005446a8005002a309c04d8bc915d24af456e40d187be18045748afd15ba0e2446c402f9792001200ac00528ce026c3008015062a1d3c0688c2b111e1f1c0178017085500be0028315006a07bc04d4017802e026a00ac09b0c5e34843c3841b07562e5c04d86010c3618d4448879b112622ac426888f0f8e223408f89af19b6417c5f7802f026a2d944c183fb120a56b405280ef002a1e5c0ba87ad05262fca20dc63915d203c456943ab8c020eaa18dc99f2a9e0bec55d4293818a0a4c18d4415826a00bc05d83ce8757186c31a8899105e0f6c49992a507120bec42d41ef8c0214dc57440f1913220bc1d5951681db145407880ed103e1e5c2be872103dd0e4e0a2843f082905fe1c986628137026ca3380048137001404d842f18c632842fd817f08562ba20bfc09b000a036463185fb22d605fc31794db01d212421aac49b174d05fe04d800518c617ec6508c39085e2b4c1eb817e81372a2c293809b13da299a04dc5210a4e106c94095bd07ea186c1eb809b151a18a41aa821125960e24547874d1191026e002861b07ae026c5e48a7e8a4f149c2a78a6514ce0bec54d870726e203a4460454f8a420f5c293862f180628ec8b48a428a4f00146138a4a8a4329dc293852113da216a293c005006a292a292c61b0ed6463a290c14d000913f604e839f19011326064829506464eac1158ced011a56a48b7449182225b3c08b446b8ea61dac41842118b6e084222bc60f1d79113e301931e88871874a1f439d871629ca1bdc40526a90d4631092a6831f0f5c0c7434f873e200a19ec3e712550c961eb87e6864703546634313944a09ba185c1ab13950a961f3873484b346c4137411f8546047a031c31500c5081e18a8b84825b04b418940d1862a03420d5c1b90355064e1ed892c828735fc0b8413783ea3532070c1cb11e500d66138152800b081c09b861b006a064c2e2809f000a047c62b80e10286024c52d8b1f1896223c3e3905f0262457c0ee839702ee547c5934193806a00143178093023e315c070814303262ae430d82071896223c3e386f90a5e3ed44898a5b166e336c36580b71f6657b462a811a840f047c0708b3a828718042ff8a5481c3050c30081370c3618dc44787c701c200d4307811f01262c7c82f8131168a14e42dc8cd11f624f842b7415f88ce1482070c1370286180408f8595167e1a9c0708b14826f047c09b4143823e001401a8c5714b5047e0028143013e047c0af83a1040d065604f85c5089e065425d95a7098506162e2852904b20e840c290bc82bf050c04f8005006a315c0498a770806171408f81eb15360c2c37c9281152e1bb42eb8a6706462a846aa8a7f07f20dfc18183a122be53140f18d2d20a604c40af814f078605dc15289ff102652c2191c5d714ce1bb48b39145111a20441d094c5231e52bc53f430b806a027c2e28529089e0844a8384bb0986004cad38ba28287001408f83a1013a050c103c6010c3618dc44787c71b1e580409880b703b6421c0884143800a00d462b8a8f000a0e84a18809d023e00d462b809314ee081c14591b9013a0e8414582810d6e1b44345868f18ae050c2dc85391aaa587c53f8a9706fe1bb485b4143a862315c04e83a105160a0435b86d10d161a3c20184230c5e227c550833514fe050ca578c7314ce0be486e852f153610ec2338e6c840f024c002803518ae047c53b84030742108c1e0819318a6081c201869104e246ec92f824d06de)))) (q (q (ReplayFast.packedGroup 6 0x30bc31792bf0c3606f453e88cb14fd038e5508c351881026e02d801d185e001475486fb1496044c08092f913620fc417e8a7f1d3a296a049c3f525f1016e002801d0c662a2a002c005003a005450e83d70712016c4fe801b0136278c0498f6f084a19c40728827060208c4a9e409b803642e4206801d0c5e03c44c781010f0e28d438482230f4e1bc40714093802a274400e8a1d088a278a02dc005002a007450e83f32a2e20b4437801b22d6307c8b38a2c800b016c002801d143a27c41c480930036243c516847d0e09024e00e8005143a278cb088f6e80b700144e881a90c5e007402d8d2f0e9a00146178a1d01e2040451a933f259e05dcaa88a1480b700740028a1d13e25b0c4f1401d8136005400d96cb2392007406e808900b6024c94e8a0b1712586c569409381365b2c00d91c9003a024c0fd80dd00b6577c1f28403052a0f4c1808a7f149618e41be820f1119024e00d91c9002a274400a801b2392026c00e96cb01ba0a541f282c900b62ea4aef840307a602248cf953f025a0c041618231146a18a427f8a1506fe0f7c60f814d02625aac103405b8806059a00ec0150036026c00e82110126472494e96cb14ee2b4c58f83e10c720b9cb0d888f112604c409e8b890f8e22ac5d6805b175e484c9d386ff173a1b2c19390d080b7006c8e4929d0c7222348bb809b2d962b4cb0d8b890c3631bc07488231405007602d801d0036026c8e496cb080607ec525861b0c7222348bb896b075229fa02dc01b01365b2c0f7861b2392005460f8637111e1f1c4469177003a100c10389f111ba28b44e88d8f02624e9c51186cb00b60ea450a401d8036026c8e496cb002a29ac00e8a8d0c6e223c3e38a350a862a8200ec09b2d96006c8e48015032a0f041e1801d1d5218e4446917714960c1c63780e9183900760f78c1f003a28541ca8c1d210e30f20cac09b2d96006c53591c9032a3aa431c888d22ee292c5018306832b006c04d91c92d9600540f78c1f0c6e223400e9177032908460498a0a82cf31340b34195940628520b3c29507ca470caef919c8137026c0dc806302ce054c42d81ab23924a7456986a7174d059e0b3809b035647240fd8aa114ce0654a85866526e22a6c53f8a5b01d2298a0cac1ab239206520fdc601035647240fd92e302ee0e3a0fdc13b13860f7c0fd416781363aa40d591c914ce06ac8e48ea9032a2a6c383861726e203a442b8819115e03e4971816714fe525c0cf81a507ca025c52d843105f243445474195941a292a04dc09b0422065400d80f10cca28d2108c211032a307c4fe89e30d4e28b20cad467013706540a9862d000a024c31781a9067a160c2e5874501363f120d4c005183e06544f889fd01e24b8c9b88a35145a06a40749167142a22341fb821a832b07bc10a80050329085600289fc8423472400d420793a226bc51841ef800a278a0cacb8113e1064e35b837282ff01a40d74169943a26ec5df41619d3e17e20a6c80b20bd0486583920124a902ee29984c703d2240ca2e846f08da21743e3886b02421eac0ff854d0ee21dcc05d82f68283197499d4135991a08544638b5682674b64906811f80e60442089c0f102a63aa431c8899105e25dc1f98a6681e3058400d80150c5a03c48e4916b121e13e450e937113e211f451689fd01d2459c1f9821b111903c600a8c1f13a2185c00d89af2b5628c4446888f11461f1c5168cdb016e5b2c9b889fd01d21c1c2919513098a415451140d19b9e151205ec95f077e533c06d8112805f185ca5685fd0e764d1cab1401d8f9e278a00dc0150356006c51a81ab002a28a400a805f0356282c00e8015035600bc30d87cf142a0964ad5888d114602f43de89b3145902f600a81ab005e27f48be8a2c803b00540d58259003a00bc29283fd1429026e39d8a30803b06ac08f80150136017c00e409b87ae00540d58259005e0fd41da8168805f005406896cb017a00bc3168583013500be00a81ab002e02f40178168817b00540d589e32d9606ac00a8a1d002a06ac00b80f1003618bc1eb862d25c6103c7b08259173227f41f99245017a21da078c0150356278c00a805f01e2007400a81ab143a005400d81ab026604d44e68f3b143104d609981ab002a04d44f588ce826b005409a86170356264c4f841358356270417e88ce82670404205801503560a54176824f267e05dc4a98e9d142903c60d58015002e06ac078811f802a2872078c0150616006c0d58b9903563e344fe409b802a026c068c1ab13c5026e00a81ab00364dc497180e902ee28d40d5801b17320c4c04d80d0817b0ecc09180bd185903460d58a28817b10e41d983ed1ee644a478f409b945a1754518402f802a06ac51480150356006c5cc809b25c605dc9b880e9080200bc1f2842306f23ce45168a1519be0c0c1fb8753196900be00d81ab17322744017887b1459026e00a8a46805f06ac4f8401780c6054c4ea4015800a005c46a8005002e053406880f10c5e1e1c00b840d005e186c04d80150c022efc5cb8beb042602f48b386290b7e4c04108888d2a3e1bfc5f288a302ee131c28e946281a303c400b8005005e026c1678015013e18bc0bf87872496047c29480d10265047e5cb811f03722f944c18beb017a2fcc2e2813481e3001400b80f1029a026c01783f503260e0c2228b8881e300145e48016805f) (q (ReplayFast.packedGroup 6 0x2a40bb8519056a28745f9837d0c3a0dc41d1805b17de1704a9b8bdc835700140d58bf484bf34f491c8d6e84b307a42638cd30f5508dea1b8cac84372f743658bef09ae10fc10d8f98844702f437c90de843700145f78bf50f1e31a491c8a8b027a3bca10ac3db082649e2109c40d2809084611e83e9234633c49c7420f877e4e7a105c61d0a66119c2c241fb8c1a320a0f7c00500c62fd20efcb6b286e2bc20dec6b106f503b66db920d25b256340ee40c18c161622031c005018230640608063054603b43128aa1175e0e2458183f505fa2a54623882718121f1c2958cc5192d030603180c1040e001409a81bd03be054a0dec005026a06f41c48153160a187c1fa83d9184a2c2c412817722ee327c074870083bf2c1430a8bd4837b00141c48b0516f611d46094153800a2a8a09ac0051761030603182a3018203b6a29943725c60bd40c683ef26e2103c0f983d30e5a146a060c0630c4a03b41c481350182054c2958ccf037a2bbc9128aff126a35920dec38905fa187c688816781d2562a0a9c973176e301a060c6250b863314295815315ee030457e415387120f6430f8615176e2c2c5e581771fd104d603180ed026a1d1452583f5152a077c54f88290f36082a09ac6250a8e3314295813507ea292a09ac2fd152a2a5c0de882b0dda22ac38e40ed94ee04d4076852b15a60bf41fa861f26322eb441288270c0a45dc3e39601193a02dc0748f5c826b1894662852b01db2edc5d040c185fa0f6430380c30dda131c2728859105e1fe4154409580e64dd2031c00500c6306403181fb07ae02543bc9453286e2d145508bd316f24b8c9b88cbd18220dc40c680f912e2209c0a9822b10122ffc4a583ab182902561c48aa1160618941fa8c25104a209c8bb87c7288a30542e1965b0a563044604862115a22592031c00500c62a8c5a38787040e2c144278bd5012a2f245bd409585f63e1a031c1fb00c61de4a298627286e030420792e326e2342c1b88177031a03e44b8809501da170c304965b045e264429581e503de487411f827b1c662cda076c0ed064a2ddc1828b5681db2094413881110d6520c6c08bce818349741c483d714fe299c9718753060632f40bb951b06b1018e0fd838902ce0844295852d0c4a030455c8afd15de119c3658153158e10dc07685c30c921d1403140ed852a103488090a31b261b4413a897b244103061c4861f184a25cc41291771146327407480c1041e2d046078c0717f6522c37f883e8183187c1c48c25104a45dc64e80e911460f5c585818112e60fd431281e90b8650d409a821312762cdc59d8b3f1192181c4b280c1107e334c0764213a91610dc3ba89a1006104d630f838907ae2c2c0bb83f51fd204d2108c625198a083c1088ab915fe0c145e48adc8423213c4b98bcf17922d02107c20f158e2bfc4ba8324841f25cc5bb91a9181d059e0fd8a5b1496189430f82110a8e170cb2d81bd0a560cd454d8a9714fe059c10742118e8a2a7c0ef820b117e20bc192820f9792299a105c73b07123594a30876f151e1d3436285c707321d92079c61f248e131c23380f32405081eb658c0283f700145d88a77175e0f6c0fd8ad328a650dc9719371171249745a58ba702ee03a43a98383197a0bec38383b683f72c7c5d7884f17122f245a591a9174d07be142801d1b264aba0dec005153e2a3c55185c30c1206ae2969296835327fc08c41958a5652020b3c3251a4a2c1a0a9c8db1a060c920a6c09d290104e63ba829f0d45033e20692130eba25a204dc613019e008c04d8208825b3894af2911a822700143a290c681e318a414940e5800a284a071c73b04bd02f659986ed17c9024e31e85f880c72bfc57e8aef0e76119c88c405f800a2fd200ec5c30ae646e4142401ba74e55749bc4017a35a113200ac42d01790016002801500bd0016031800500364a7400a80170422001458f8ba705fa23e200bc017002a001400d8063003a040494e8a0b174e29dc8b383db113220bc6bc8e9d1711007600a80050036018c5058ad3037a29da00dc017000a006cb658ad28037001400e801b002a45ac95682110126018e002801d172d005e002885b01c6005403182fb1362005a031c00510b6038c00a8063000a0d52071c00510b6054c00e801500c62b2c4a88b8e81370f0c963405b8ea6465cb0682e2805f0fd424a4005805e00141c581b9062a0074766402f800a016c0d581b9005e0074317890f027100be04d805b000a038c53580e501e22c0c0178afe81e30f5c37d83f516120cea072c1ab07ae184c07292f913620fc417e8add1572082c528843481cb0f5c04940e3813600140718b790df62b1a071c3d725dd026e002801d00b6026c0718ae901ca2fbc09f838b17d6186454884931121039621681aa81c718a400281b9003a18bc30d80e316ca103446581690e9a2632071c01d1389026e002805b003a2fcc0178bef0136243c0d5409b803a00145f9838b00b606ac5748213013618e4446889122ee1f0463794bb01d204c4411939a8137001400e8ae902f6185c1c5805b03562d941fd92d5026203940418b3280b7001402d838703720c5400e862f0136038c07881131a5e232c08083a30259044e002801d00b6026c07180f1185e542c08992ef14cd04b699f859d1e2d044e300895d188218645a840f1800a016c04d80e3003a) (ReplayFast.packedGroup 6 0x2f94a1b8b65001a2fcc0108bdd17d6119cb2d8707107e217c451884b114a4dc448c810b02be23dc26e8e7a824300145fa86ff0655003600281ab0bb214c45fa8623291a2f945f584c7001a2fbc0cd8a8b00422f7410d8a1d11ca2ba40908b650bae2c1c599885d10a621ac22788d707261b9405b81cdacd62e5a090c005001a2fbc0108bdd17ea188ca468be5098e066c54581cd10a621ac22788d707261b9405e80b7024107360028bf50c4652345f2800d0042086c50e8bef17ba1b2c21f8849116a123c23285ab0b5206443a687690eda39841bc87032baa088a0d5c00517ea188ca468be517d6131c0108bdd001a2fbc21f819b1516181c0f4821b0d96287412f94fd15d2188449b82591042219c05b80c310ba21542828b33160e113c1c98b650dca04869d68b96801b00145fa8623291a2f94010853917d600343ac81a90b5a34545b2817712322ba43108120801b00140108bdd17ea188cb2d86cb291a2f943048beb098e14e40cd8a8b0c0e003459995ff017a1be406184e510b21f340ff813122f615bc8c3869911163a12006c00517ea50a4311965b0a721824a468021035650dc20681cd01fe03ec08583490f5e518c68a93390eba1d549d682c7001a561c8bd41cd852a522c1768775046634520d5c00517ea188c5f5948d17ca2d9438381ab137a2ba20d5c00500422f745fa86230d9614e4304948d03e64dc420791490bf24ce407c8e9f0f060b1c3e5913d049646ea0cdc00517ea188c306864d17d651ac599948d17ca00840d58c7b03362ba40d485d716c906ae0028be517ba2fd45f78c69087e088a0d4c7591ad1066e0028bf500422f74311860d0c9a1b2ca35948d0df22f9459986ed03364abc89d419b800a2f743658bf50cea461c89d40bb8b76188c4754021800a2fd401085bb0a5a3ec2010c005004228745fa852d17e606a42e080bb15d205ec0cd81ab27be4a44783419b800a008450e81a917ea17045f7852d039a066c54541eb827e3bea0e6c13d1da106ae0028bf50a5a066a05dc00517e62fd40d485c117de14cc0108a1d0a5a260c3138165286e2a2c5b281e90c0a04f40d59371081e4b8c074817717d6187405d8be503862efc56d83f71e1e131443a887d0f56206c1dd8946838703e465781f312de067c0d28545012232e477885f90db2330205dc7070c3a181429984c719be1e741dc892f017506ae0028bf517e606a42e08bef0c1619145f2937125c64bac92780e902ee2fac3a686ff14f506a60028bf317ea14b40d48ae902ca4a0ca1b80c126e22a2c2fd860916ca2f940748beb03d22fbc383861d098e14cc0e6945c835300145f98021143a05ec1068bf50c4a14b40d5874b0c1a2fbc545813d1da63c249ef9290804300145fa852d0b8e06ac0108ae929fa2fcca298bbf0ef218245f7809f17d6541c30e937125c603e40bb851900b6012c6218b96804300145fa85c7035618245f7860b17ca17ec04f852d03862fcc5f584c703d6099c14981a9294e1384372843d0442130c010854901aa03248908ced27f2397a0d4c00505262fd429685c70356182c3068a8b0c122fbc0e18bf317d607ac3108be5013e214442c88a30f9a2c1ca1c8b65172e4eac19181a8852700145fa852d013e0a4a133c00517ea14b404f8267052702dc08d4267800a2fd429685c7077606ac305860d151618245f781c317e607ac2f285e7013e318406a80c919da26a42d581dd06f211dc0ae8c7f172d08860028bf50a5a171c0d585fb0c161834545860917de070c5f98beb03d618845f284c703d2027c60d88210f9a1e745838b65023602dc2649439172d07ae05e86f92239070e0028bf50b8e06ac3068a8b03d218245f7860b17ca17ec29685330c3e070c5b28beb160e131c0e6c79d1aba20820e1c00517ea171c0d5860917de14b430f85330c1a2a2c0f4860b17ca17ec2f58beb098e35748e08907177e21a46c08b97232a2ccc05e893c82c700145f78bf528d62ccc0b18485039a2f9422e843f03850736002848517ea51ac0b1860d01b612ac0e6948529de1424267890d1cc21b2c89541cd800a036c5fa84ab28d62ccc422908483871bb437c90d2833700145fa860d252e00145fa85c70b8228740e180a10335070e0028bef17ea07ec5cb8e610e8a04fc777419b800a2fd4306808b0b82171c0e18ce70956066c0028bf528d602f437c8d62833700145fa860d09562f940cd85c117de180c1f585c702c6004c3d0808b17e614cc0b28ae9143a05ec30f946b03d607c43d58875039a01bc08c41cd800a14cc5fa91971e1e1d345df862504ce10249bf93850f05070e002816515d22fcc50e817b17ea18340a892910385058e002816515d22fd430680090016001c0b18bf3087219b4450887102ae28741a3817b038739843a28f3682c700145fa860d0c4619340028bf50386058c0fd41c3800a2fd42da8e610e8a3ee20b2c00517ea07340b280d3114105960028bf50c1a073400480070cda4d6c3138131009600f40ab8165008615a46f483bf248205dc1108bef143a2e5c2e68371097a0e2c362839d117a1f0c0e14221aa160e8c4408e61216107360028bf5044207345f9840f11621a740588746839b00141108bf526b6189c2bc840f116249040e68228844300145f58bf526b6189c30688a103f6107441e8b97077e08845df92411ec2))) (q (ReplayFast.packedGroup 6 0xdc41af852f19d2050a168d37106a23a5408080d3018e25c4168833486a310041f382031af6082219ec40107ce0cec10182090bca462c96f9241045200f408d433b81a6031c8cc433588020f9c0f8865508020f9c2f291b326c50ca6181813b2a6106660cc8210863707b41c6800c80d70fa41e98cff00d6035418d43278212213c14f43259f5e374c2448fa282271e1c17b811286370f048fe43138a56115a187c6251ea500160028a9c84df0014137430b800a2782183c0052a850c160028a4886030014aac42f7800a2e5217ac00519dd0b9e0028bd085c700144db42d7800a2c4a161c00516f50af60028c0a857700145c342b5800a2f12154c00517790a7e0028bd4852700145174283800a305a13cc0051685099e0028bfc84bf00145f84259800a3062129c00515d9092e0028ae6846700145ed4223800a2822110c0051755086e00289ce83db001451b41cd800a2c920d5c005168d06a60028ab68347001459e4169800a2cc20b2c00514e9058e0028c1282c300145b14109800a2c1207ac005180102f60028b9a8127001c009969e80833f147ab8f990be23b4a010d53904b602f4010922125260b1c13d830e80433a74a9c80bd0042096c020809307ca043429680830f0e0af47e889a51f0d024e05e825b059e0d2c04980f504fe09e47d98e591eaa3dec7b393f50d4a461412940f5817a046a070c4c1019e12f2049c25b017a54e40499221061d024e12d9539050609041874041817a54e40b080bd2a72008404980411d3a0fb41f295df052a468c74f825b01c20af4141839913fe3ec407a853d1f7a1ddc7b5878681c302f4049811b2a7202f41638241021101060498e9d2a7202f411f82c704b64cdc34586950d26500c142803d1da201047aa92271f71024e05e95391d3a096c0868093047e020e04182c681273a74a9c8bc9021a03fc080852f017a00841f683e52bbe0a548d18e9f04b627fc0b182850512090490e8093245e0384095816502d24dcc3a24169942e54e20b2c0f50c7a190c2ac8574812755ec94d816502de049c30480930ad9059699984f282c754e40b0c6b124421b42084c25b04f20c3a07ac16f01ea1732067c5c127e502f606c8e9d015254e474f825b054602f41f283e90576042414282812c7e0e6407f810b01aa08ac06786cf01fe0f1438484f305b248bc18881a30e8a0584256856b0eee3f220b0c547090a541c2ac877718d5033e1e086d10d1e058476d80ce82c3500c1e280f30f0e1dd43bb922f045204ac2fc86090c8a59d40afc2511da503ce94286250ca6144c32840bd9d3a03fc8ec4083a66e1a2c1424021852a35848d7400d800a2fd400680bd17e616f450e85b517de188c0108bdd0d96020c5b281a901e619240b18a8b027a3b447d992e90da21a2c3488f971f6a3d547bd82ab129e060a079c00517ea020c5b2943715d2103400680bd17e616f450e85b517de492ca028beb177e1d3431083f902d212745cb8131027a07ec5454083800a2fac079885517ea003405e8bf30b6a2fbc0108bdd01062ccc0af80b701ba235c5f2408397d61c1c07987ff059e02f45f9808305f2542c9b88bbf01d215820afc00517d603cc42a8bf5001a02f45f985b517de00845ee946b1516057c295864917ca492c263844f177e1b944b381cc82bf00145fa946b15162fac05e8bf302be2ba49b8840f01f22e943e5415f800a2fd400680bd17e616d45f786050b7a287409e8707248e26f41a887d117ca13142ef886b0c16361428440f397d622ec3ea82cf01e6491c57440f3800a00845ee8bf5001a02f45f986cb0b7a28742da8bef0c4607cca85937125c6103c5df80f90b3a16441c282b525d6329432486452a320e740b285972c522e5c54584d50d6204f48558eeb06520cbc01e948106ad02f6002802117ba2fd405e8ae903e6189ca1b8b6501e62f945f584670c3a1c1c41f885f1096473c0af843f17de18249b892e302ee110c090c5850e9a14c40b08ca481e700145fa80bd15d214aca1b8b650c4e00845ee86cb081e24645f584670e0e43d487c925f1b26197cb1440bd800a00845ee8beb08ce00345fa80bd0d96170c5f785792c1614ac3248be501e610fc5b2815f0242211c451883e817b0014006802117ba2fd450e817b017a19245f5846703373c1cb268fa4817b001450e817b0c3e00845ee8bf517d6119c05e887910fa1e743ec925516ca048441f86251ea62f9205ec00517ea162c3a6875318762efa006c00517d600845ee819b15d200345f9846717ea02f450e817b035614ac7d38db708f644a435d86b51e7a32a479f41aba1e636dc79940bd800a066c574800d17e62fac30e802117ba119c5fa8625291a2f9405e81ed107e217c8e781ab0b1507b60028bf50c4a00345f9802117ba2fac23386ff0e0e2d9491d94510d9644048dd809d19ba1a44a5440bd800a2fd43128beb0e9a02f437f870724762d9205ec00517ea1894a468be517d600845ee819b15d200345f9883f10ca228c3ec88a503da15f492a8b6511ee1d4c05e8bc9177d07b6002800d17e62fac5fa8625291a2f940108bdd107e217c8e7819b15d218742338585035705dc7f481ec833700145fa8627291a2f940cd8bef0c0600345f9853300422fac263943716ca18745ee8707107e21744298259089e2a2ca3580bc833700145fa8627291a) (q (ReplayFast.packedGroup 6 0x6ac12c86e5031b1f2c8a48d4482eb017c17d82c282c30be417e816082af0164040413f827e18b420796cb1a46342c1438d4f240904fe09f92e3031a4dc407c891b12da5b2c6918d0b02ae0794024828082af0e84103413f8186055c09f415dacf237f20abc15726e203e4971818d123653f43bc94370c4e2eec0ba80830c1a1914031815d294905d69b880f925c650dc0ba94531a1653f4271956f00c5066e6fe9067091642020abd37101f24b8c0c6891b0ef214ac21d811a827f030c0064083a5c606349b8840f03e6020c85d8ca4810707cc8b2872b2841016e07a80c317ba016c07a804b07e60bec9b880e90c4e103c7b092e30186020c0ab860d28d605448d08b7f116e20948c0819b031a04fc21c88a08337287c35089e882af03d48c9808300b6012c1f982fb26e203a45fc8707178e055c59b84df1979020e02d80f528a6288a02dc0f526e203e4313840f1ec24b8ca1b81f30372020ca85819f12de06940cd860d045a10e402d8545040a17e401e8e9f09aa3294333928b06c63f7a0cdcbf901ea020c02583f305f64dc40748707151e0f6c0cd8419104a460494f8b3681072f1c07a963b01ea012c1f9937101d232f4412918101062a3ca3581c317f1020e07a804b26e203a40418bf907e620948c081c38d422cda0abc0f5286e342ca3580c302ae288a041c08301ea49a40254083833603d402594370a5604340858d0b05f60fcc5fc8bf70e0e181c7c187b9010608f45ce419b833603d4a858407116203a41ed804b07e60bec20c882511462fe45ff83b117ed066e07a89550c4e101c920819f045622c407c81a50a562e920abd4fd069e018a09fc7790c4e1834421815712e2471a061c19b0d9604fc2009173007658cca1b8785247e3404061942917761d242ce816f203222e41288efe833710048b98c5d01f200ecb19943713b6313c33b80970f0a48fc6808cad2a6650a43a486b90906167432f816f2032116c3688e3304a222e477b413f872a22b2027c10b021a013c13d84290c9206d2090c6ed05f24232025c0e30f0a012c0719429286e5aa4061d23f25b63402025c0e30076012ca1b8b7713fa299c302813d0f0a50dc071803b14ce2dcca99951516de2c5426383e101861bb4a1540e3827e038ca1b862726e24b8c6578177041a066c5af8b5d16c218240ef8b590d96119c09081c30181048630e80e903e62d6c263851f10be473c090858a8387077c31392e326e2103c0f9852b0385083609f92e3195e4dc420780e3009650dc31381f304de27ec4fc89f70a56030495889f50d96119c0e1d0f51b261c9c8c386d10d16142c645878b2a89066ea1b81c303be2da409f81c3071a189c30492e3195e4dc4207943703e6066c3c092eb195a194432793ff0d721d7ca8c810d06c6155c44e419b827e50dc5bc813f03864b8c657943716e6119c0cd86491f4d066e0ef862725c605dc0cd965a83bf189c4a141c381c650dc5bb413f81c650dc5bb937101f207cc3138609257614e42da852d0a5659dc48c9339247a13542d4865f237633da071c1c3054a012ca1b89fd001a4b8c0bb81df286e299ca85943728d6245c58a92ab16962d5c17e813f01c5077e1ed936c838750dc5b9861d001a012ca1b8627081e4dc49718f6101f205dc0ef82d10dfe32943a681c304de465c43a87c710d649e45338b6f0c1a19b430191a51695070e97181770c4e103c7b093710c3a14cc2bc8547286e182c060820d0386593c2c394cf10ea1f1c533927913f90b4600681df25c605dc9b880e90c4e103c7b085790a8e012ca1b820b05a20cd430580c10386593ca678a6713fa4974943433581d21874137833528ba2dba19ac1770c3a151c42e885f0f8e473c93c91970e9a32949ff8e9f14ce189c0f9860d06ba4d6a168d43716d1082e10594ff2a2508362e680c083bf4b8c0bb937101d250dc29681df098e240c2338b6883bf012c295826f0a5a4b8c0bb937101d215e42a394370c4e07cc5b381df0416240c43a8879098a1f1c3ce92792a26298437f860d0fda328c652405b880e22c431392412a1650dc29580c103861732025c779286e189ca7e937125c603e40c681751236016c5dd8785041a14b43a589910b8e541c5af860d0096310c031420da86e08345b4405b85a20834971818d26e203e448d943702ea05dca7e877928a62da45ab8b730a5a171ca83861d00b6012c6218b4a85a353f4152d43716f10836a7e9437054a2de42338b7283bf50dc10681df08ce2db2152c2a525c653f4657943716de14ac7d242a5a5c606349b880f9123603a4a7e877928a650dc1528b5716f22dcc5bb861d08ce131c11785c30a3e079442f83790f360db2152d43729fa4dc407492e302ee2de46a58b72854319749b7421f80a601647594209a52a2bda0a1cc91186206ec65340cd99ba340201dc0cd0286100431592410342160c7b08fe7054a542c27383e703e20c0437c8939122e25c421c803b0406046c024852f09ee121466a83070e8a402c84791551c86242482240cd84120f9c20081430c56490406682030b060a94a858c4f0542087c6838d3919d23354142420987ce10040a1862b2482033410181a11ec2313c01d91730f7d00ee01e803b2c81050e20084e707ce4724168822d12aa0cec19e8203041217948c592df248203e4114819f0b620a84aaf80490b96) (ReplayFast.packedGroup 6 0x464a0482e509661e020bbc0bd06c20e8a05ec2530c5209d41b08075049e05dc1bc81cf04660e841cf80bd0b4e532491d40bdab6a1304a7e8629017a533495d82d70c1a2bbc2d4874d04ce2ecc5ec8a8112ce2e2a133d19307ea105c58588250c4220441ad8bc0846718a412791fb23be26541d0839f279256d416b80bd846602f44a982b484a7478413a827309820bcc03a8361245209b4129862500b606c490c839f198a52343a2845d0081094e1338361056a05dc1bc824f0ea60d6c40c87d700b632341294323881a5272179c27504e656d205ac11b0232032464c408987d20c8c2068089052a34d44ff82ed016a0974035429d8b7a0772035c7af00d50a36971806f26e1082e13b82f0834b062412c41599346058a059c0b307a5031e0ac83eb29720cfc22381db018e034c1e3807519f905f620684f30ecd057e3c2804e825f025ca00408585164c94140404f88520e841ff8427078250dc110828d29e20694027860b0a563d4ca4f820b0bda06c4284812f0875013e0d2822107fe0a3421383c32cc610a4a3291dd286e0b3c137804f090a02842968e552032046408d81b10b8203ec6c8874501ce12f4012804504ea1be46da82511226369417980850f46460c6328f711d960c7c7a6404f87fe109c1e18429064a013c139810d05d9013e1ff842707860884a788325066a51940d2828d078a598c21491dd286e013c0d892c1035a50a400c80e70222057c2838f9082bf50a413a829d02fa58bc0af404fa8ca0ffc19286f904de0a3421383c3078210a411e86430c7a0cac13a804f05de0bb44ff8e9f28e63eb42e6432b851a0caa19ad20924150cae11e825106560cd2027c1a507fe0a3421383c3085209d402782ec86571c544624325834a0ffc213822129e20a341e19663085251948ee833b0656485452083251f210cae08d832b01f6039c0229437258209bc17092cd01be1be4128833d15ae50a47c8433d9e021c54785433b87fe10a421383c304420cac14683c1286e025c4ff833b285206c4a39433b87fe109c32983c108521734a6393151a010cae1768273023106961ff8427044253c414683c128ca47740d29437014214b472a8119023606c407d80470046039c09785ed1ea506961ff8427044253c414683c1286e069419590b90c1614ac7a98023293e17b4ae0432b834a088422f845d0cc21974a14875f1a01069611083ff051a109c1e2842928ca50dc00480972582011c08d81110a5609bc37c823d0c8618f419594290aae10dc2fc8e9f053a09d419d81a515ae3c42195c22107fe025c023811b051a50dc960852b04de519437c81112cc6314c8ee923905c25024966833b1f2206960d2848b05e73c140dd8ece851b0ffc8ee966302de182421383c5078610a41958625264e3d4c1468e9f05da0bcc1398f2102210a360b78563286508861ca9497295e10a2103c5cb1e8107a63549344834b39143878e48831b39ec88184dd219505f632185968243426485084891c11040609e8220807f14a432c403bad9600ec3c3924f25d61ae4103831b0c5a103c0f9817520ae00fc928870d25ee55ec14c8caa807f00ec103831b0f0e05d402f82c307e6493c37f81ab254223d4412403b807e4dc4200862d25c65b2c685836b0f060134a4b83e5033e542c1a780e90076058c080815304b206ac65c861d10f60af201fc121007e0cf40d58101013302842949480807f4dc407c92e30c5a10040d28395012e02648fa803e824300ec0a9840122e64b8c0be8ca52ae21d341a7937102ee07cc0f4917301d2058c15e81350e0e0f7c09083e523c6525c1e9826f053e0a341fb83032a8e204c40b87930f3a177466f4121857a1be409081aa82fb0d3c9b880e9007605f40a9816303560af419e887b2a16187412c417d8076054c1f2840103e65b2c6849337031a46d4971862d1ec2478c39183d3051a09bca4b9173069e07a40b1829f04b204d41fb861d07be05f204cc00b013210c21a7d6cb05850cf6b6582c3080245cc080803b02a6058c9b880e9053e0fdc35087fd0fe63c4c15e852903d20be409a83031a2e558219dcf451c7e06ec77c42d985b20dba0fdc1fb02110cd63248fd08653128c96c42d78bce4ea2168c01909a90a9695d808b08c10a5e20486c6850f286c51589df235227ea128cf0d1b9a06ec76b40cf819e487211eced31b9206ec784420d841a0422116c6ab26ba2442106c2c32352058a105c5e926c9081630593ed291907ee0b182bd137a0b0a05ac297019202d426991ee838b0e2cac441c38c4a0f2414a82991dc650120b4c3eb1bd207ec9b8878b25c505860b0816905f60b5a080c10100b6058c09f840f0c5a5b2ca85937125c6246416182590b9e03a40bb87070d96119c1059105220243cc1418d932702461c64a852f02164842080c05b02c604fc0f6840f053e040401d96cb02a64dc49718919058603a40bb87070d960e148b981350276070c868871705f21b940d5818d04b2472c2e78364831b4dc407c840f0319070e01d815302760f7c16183f702c6229445388a92302204440487c10d42551c19481c503561d34118807d07ca3294b1f8d0c82034dc414f805f07e204fc0f6816300b603a407e80f902020b0c0ba81c307e20e044cb94d3031e054c0d581350b620eca0e1c707081e20944159181114622ac35095130e32))))) (q (q (q (ReplayFast.packedGroup 6 0x135c34586cf0f0e03341378399296600ec26b83012442003406c8326819b1e1c26b81b90b9e14bc89240c389ae1b3c06183a1072a06c406685cf061614bc79940cd872a033222ccdb906aa3cba22bc6250cbe1974b1492e32af61e0a22ac911042634221f9d00306aa37821ecc34902310db64a680430285075eaf89172839f14ac52641c9878e19241be416982d20db43128943146a003460a82fd19c505a60418aa118221b846044083a85e1834631800d168a0bf404181cf1811020e3068c63168a50bc00683d901062c0c312852b01b6533c255948d023604c40eb8a0700fa072451a408381064dc40748169285e1834631800d140e012c17d92ab116e20948c08b4507e61a84608444f9dca0c7c87d444b86aa443a224c2e51f65111e1aa90f8888b0514461843e888743ec716835521ad110659f86ed180910fe172913a8873342492f44379b9a3e741aa8faa886b0d547d744319c8a44541aa90ec885f411c7609157222a4b947a5442d80c60032215d26d1795109e71a90df009e44ea059c0b30bf1109671a90df083b0d54881441b9eaa54d401c8e10868b0e441a24313882e189ca46840712aa514c92085cd033e0c4a20cccbb1db2039a20bc627080e22c4920819f197110561728fd0874f0e9c6e34413a7ee247408d440b9f92191c7d8429b960208460ba8f8683f70d54707415984220a4c691815903f5084602f82110525056602f829302b20846465829b00c50566149805f02b20374465821100c505661498d23021206ac02f81590585100618086f902c24242149c31b0525063610a818c8527054c465803b00be07b4084829304b10fde2688a4c87e300ec1f5c10902f20a7a1efd1c901b233a21eec66f281635021b8ccaf133a0dc21edd06320e20d5470243c79f4a3e5c1a88fb2878338c41aa90fe827b04f40f643bb8a56481c08c421d90ee08744f943b98b1e33721dbcdfd06aa41721dad05d06a2419a1d9c3bf262d0ec68bd95e70ae10eae86c90fd06aa38ba1c9c0ad07250e9e7d9804f1f2d0e761ce83a687530e746e943a79b86372c1a88dc4874b519c0d5439d873a3e6c1aa8fa8873b0d640278f94872713ac26a438f800e11821c6c7871fd50e2696c918902310e1e8bf920a87072edc0a9438186024f321becfbf1f4e0d447cc437b8c1259721b9c6ed16890db63128cce864f054c193825886d712142254365890a11221afc48508e50006242800086bb1214238404f891a013a1adc441009d01fe03f804e86b3122c02743558912013a1a8c487009d0d3e234804e840b14ac10242d988120b62108c39f0421024e1f6809280c71044031433f81aa2e9200acc33002907a617c893e80bb01740f440e381c600ea061c0c30075012e025803a83370f74675416b802605aa0aec04f02ba48e40cd416d997e09cc0b6413b827605e41c785d32c610cf62af85f8843b21dc10e42a5a3d20a9219dc6c300f2188c8f2432b812e023c011406980d23c5445981ae836b07940da826e824f049c095810183ba0402192cc9b09aa02c408842f3845627fc08b42e58d96013a15ac0b1022d0a4e1ed96c88243048402742738032004c083412d825a130c027426d868633fa133cfb51f66099638a8f7a84bf013c8088fa284a706c41858f42847b06c41858f1c8467416402742238312097a10dc1f503550856233804e83eb058c67d82c283930fd40e441c58a725aaa002c5d10e8a05bc18380051de905de26095b5009d037e25e80df009d0516719804e81df10fc027c0ef009e2f7202dc5571915013e02d804e81eb04ec0e2404f844608cc0fa8a8f009e31b43038bf7288a2fec1c5813b15de03d4077814507f626d4ac48bfe809f013c5ce413d82ee09ba027c04f15de08cc10d81f5151e288c5fd9271027a0e9410a8bc7093a18845fc404f809e085610a8b00809f03d43c2804f263908ce02d87c522ee2bbc5fc80f501de491c0a242239446086ea1882158f0a03d20fac1f5285e03d20fac0ef17b906b62aa8f8681df03bc02d8aef23522fe20b3c3f30cf24b820b2c6491f0d03be5b480ef05fa03d40b280ef054614ac37c81ad17ed05960fa8bf701ea182c10a816507ea03bc5119689299a20945ff917702ce327a10ac0f503ea05941fa80ef07b20e346898bf717fe2fe417e92bb0c422fec53e8d11042a2f1c0748a8f1046257a0fac0ef05fa135c07782a3039f1be40d6c6ed1f0105960b28aee81df03d4077946b166d03be0778827151e0f6c0b28b3715de02244998389173903be54783db02ca03d43e38b3715de02245ce8bf9288a18845fd80ef144629f41c386fb178e2c2c1328bfe81df022454783db081a03d43128411286a018c2e18cc51aaa14e40778b7f2916463458580ff021a08bca3e4165a86e03d2041d37101f2189c27c94fd0c1a138c253808282bf452c8a08761229905165b4815f17b9040611e826e800b001410d8223028a0a4a002c005020205920cec5bd033905de305852b264d02f622f964308b901061298361017a05dc139804082ef18a403a8d0b132a04ac0d64041823210340bb80bd06c201d40e781ad1a6a04ac0fa801923ee4b04129862904da09d4a0482e5247633fc67e85a7066256d408d80e7260e01020e7c93904a505de05e82530c520d840bb840319aa13e41b0840319aa01d48fc81ad03ea) (ReplayFast.packedGroup 6 0x56043f18839001e11342a385d10c923922017c16b04ea09fc348868b0d1a1b3c11d8037005e0fcc7108df11c86592493a87db2306319496982cf1a12391a11dcdab1b52369c6d78065007259243ed918318ca4b4c1678d091b6100be017854b02d609fc348868b1bb2387c18f82ab047500be2a5803702d609d413f86910cf6003c22688331076460c3cc88831baa019463292d3059e34246ef401782d609d413f86910d1e1a2c3678f5508360a7403d96490fb6460c01786cf0d1e09fc13a816b0d223d5418e8017053a1a34221841b0d1601ecb2487db23060d5c3f1883906aa3b940078b4c86af384481090c91a3a31940d390d48477003c11d431d8d2209fc347841b1eaa05ac13a868b0d9e389403f9035223a59243ed91831a3a447ca018eb50daa1ab48918775224901fe8678e2506aa43ca00bc1d9053a005c03f4247801e113203fc6911eaa05ac13f868f08361b3c345807b2c921f6c8c1807f04dd01ee03d90d280ff05ac13a827f0d1e1b3c01786cf04fe1a3c0b5827500fe0c7468e82131a120b3c12a86ad048e0eaa00bc29d0d2209fc347841b1eaa05ac13a868b0d9e142c00b83570f16046200bc4d70cf6151c00b831d06b61fa468e82131a120b3c63290f721924714b24435ba3a2486c226964921a5005e33d8e11002e00ba1abc275053a09fc345868f1916487c0ec869108363d540b586cf0b9a16cc1ab8e29246e00ba1abcf9700f60d5438890f90eea43fa18ed02106aa40aa123cd1d042634243ba82cf18ca43fa109c44721a900be7088e1b1bd600bc0ffcc65034f0b3c684416b84ea09fc348868f0d161a34367867b1e9e05ac82d907b20e6404c6fd801d25863c6483b905b044a1aac83e871f0d5a237c00f86e9086505ae7be868f0d1a1b3c32e81a72c12482c3558593019234240b586490a2105ae367868d0d1e069c32e920b0192342435593112c110326b0485930b1a1aac064852f081a1dfc3c383a1073647242e8816b2d55069e13f868f0d9e069c32483da834f1a447a7827504fe1a3c345868d0d9e198433d852f07b6135c4f2878707420e6c1ca841f084247242e785d10c5214e42a396ab281605ac0d384eb06ae0b3c7bc80391e9e1134419883b23061e640c18d5906aa31946f241a78c1e1a3c34593350a1e035c4a64175876e419a064c6490d56084a061c3b3048d00be0178e1b1bd64e94715402f86aa111c68e902a803b37ec1aa9064801f003c017801d0d161b3c077865d018618941cf83910d1a1a2c13f86910d1e1b3c0648c232442512406c80891a121e0c66e867522922bfc6078b7702da1f22064c6ed0cba19845a0926d0cea0dcc3af847b0ea60eaa007c02f09ae00741cf826f07361a3436780ef0d1e05d4376800d034e191c320864901922d0433a8c5f0ae6003c22c40c9873e0e44348868f0d161a34611922101aa0324a248b3507d203640448d51067a3424af587830cea33720d3c68b0d221a341cd800d09ae0e7c137868f0cbe1bb411b81a7168219d462f8458834f070c8b74175805e135c367868b04fe0db43458cd90d1e197c32e84312c12482c008914509aa5912017c6cf003a0e6c34584d70d221e1c29784d7226235ac83f830102ea308c658401d8d9e03bc1ad827f0d221a3c345868d003a00bc7aa83d9034e07fc183857323b6179418e844f02690c762cc92c30fc223a428841ffa0f644bc221871111d244ca0d3c6cf0d1a1a2c347827f005e1a447aa83d90262069c01d84d706f201ec22184db09ba0c0423481350212036418e815303fe1f1c4138c2500be0e841ca826f02760a7a1ecc691005e3d5400e86cf01de09fc347868b0d1a188c33a83d900f6110c26e86ed08d22eb42278043168203640b781730b7a072c959444f889e0c7c1aa8dac87b300bc14ec6cf034f09fc32e83d8819b3edc3888f7a805f007436784d704fe1a2c32f865d005e4efc0668cd9034e14bc90593cb002213540ee829d06db19247e0429d8c463364b2294c283bb188c355859f1eb259ec95c41a78d9e09fc91080d90a5e1a2c66c868f0d1a197c32e867524164f2c1c9958d2c8a09440ee826e819b1b3c13f84d7005e4efc00e80ef0d1e1a2c346865d0dda0db433a8bad1682303c90593cb28d6069cac68a9f15fe115c14e826e805f135c00e80cd0dda137426d86cf01de0de4348868f0d161a341b68675175a2d046078c2328d6488406a80c9153e1f2c57f845704de0e841cc800d005e410a22bc4d7027626f45e7802116ed0db6367852e819b09fc347868b0d9e0db429740c384fe159c03d401d818609fc347868b0d9e033400e960900f60db619381d38c9210c203dd0f706aa38a200ec0c3019a00741d1840908ae135c13783790d9e00340e99609018600741d184d704de0334204845708ce0d8c00686250d9e09d413f865f08ca11ac910802102160e4c684807b12820db411586470c92049c2fc446b8dda135c10483731226296c1fa80f488d336541aa8e7888cf003420480cd0c4a135c1bc878303a611640108d0888cb371c1aa8fa488b3135cad782091a260dca0e9d46b01064aacb648208803b030c06686cf01de09d413f86910d1e1a2c346865d0cc20e64b04875f03a61bb4006806328d62d040ad801c83a70c9c0e981d908b210747768f5513ce110a20ec64908a90c9e20e8e34819b)) (q (ReplayFast.packedGroup 6 0x5ae061800f021e488408680c90cba1b3c23f82770d221a3c345868d0cf614ac0b58c5b034e075c7a78e751d5a1374157836883af07140eb8fe51cce3a9435784dd055a00cc3f541d786320aac11a8b3b167e1f6c26e834f230639ac36a8e4e838b407c7f88d3b1d61069e6ac8b3b09ba39fa0b5cec9167643c426e8e691c9a39f47398d3b1cc90326367868d0d161a3c348800f018609dc32e847f019204340878fd90c92394c7c090df200a440c75d964b2081032604e80c90f0e0c6c86140c98a5e043c6a4809d021a4724214800583ae001490893dd0806173c93b8423245a0ecc37b82c281871a3c34586cf01924b3421b80c30d161a44367852f13ca0324966800f0d1e1a340b581a7038a418411d8ff6834f427c7038fed20961e1c01596490e220aac20887df213a201c0d341c5801e1a44347868d0d9e1d8c0d581c506320aac09a83db03ae1e1a0e2cf4f1ff63fe4388938882d71b3c3468691001e030c29780c9259a1a2c4f2816b0f0e075c09a81c503ce06ac17c82c304b60dfc14f41e783ce08ee15581aa83cf375c1aa8fee838b3d3c0e283191bea0d5482641c5a0de0d5470140c38d9e032434780c30c92316c0b5d2cd086a374a061c6cf01924b3406140c9801e1b3c32e8fde81871a3c02940818056262c9e3402f805e392a029cdc918b60d547d34037816202a4287402fa1e20d5488c401f86aa442a00bd0e3220e0d5471c400f806e05ac00b82d3001d005e345805304ea3db2007c68d0d16014c7ea80810cf61b3c346868b0d2209fc01780532796003c0b58037018600b400b844d1066460c36a86ad03cd005e367868b002e00bc04080532c124f2c32e920b19b2197c2a3854b003e3cf476381d919ce4f7c2e8832f2c8a0e4c6f4401f8102152c2a3867b0d9e1a34345869104fe00bc02993cb001e005c32e920b01861a3c00f81c5200a3b7c35580c903b2339c9ef8fd707220cbc1a9895f169d007e3ed9183003e079e7eb86ab1f810716016867b11cd030e6ee8db91c8638d401c86ab1fae007c3f491d12436239c2264053806e0204017816b04ea09fc34880c300a636f46df9581230a0712029c0c3002e00bc9df827f0d221b3c0298f5f196e192429781112c1213ac27d93e280a700dc0b58053010200b4061958103a61f6c3f181b9230620e401b8081005e005c0b58275038a3dd43248246838b197433086d503ce1ab41a587e50061030e01b808102d609d434880c31eae3da4ac087db0e22460c11d8fc281871a44803816b010209d400b802f277e1a2c1558711228e342400780c3167614ac0d54037802e00bc9df8e97002e00bc0e293bf02d609d401b8e8e838b4efc3458e9a806f1c4401786cf2796197490580370102005c9df816b0d221a3c34686ab019234247518e8d1d860aac46f40378102005c01793bf02d609d413f86910d1e1a2c34686cf0cba36746cd8da11b4656043ed87e3230620e4905800f00a22d349698d99006e03246cf4081802e00bc9df868f1d260714040816b04ea1a44347868b1f3a3d447b1802b2c921c443ed8f9f230608ee3ba85770da9074e015898b2c91071613f868f1b8502063478fa2805f0204347802f1f29069e0d382fe810305ac345868f04fe00bc0408e150d1a074c36780170e22385c0e28e1281030204017868f0d163e72040c6cf03a61a34345868f0d2205ac00b802f010209543248ff300561c44b24823b21c109560b587110d9e074c346868b0d1e1a4400b802f010209547f981c51fe90956347802b055659243ed9183110a3a4c08592210355074e017827f0d1e3864866868b0d1e00bc0e990ec84771f6c8c181fe83a700bc348868f1ff61b3c346868b0d1e05ac00b802f010200acb2487db2306319468e82cf1a1243ba040c275204a40a413a90230e220714813402f802e05ac13a868f0d161a34367802f06aa08ec040902f0e2240c40e29032810308ec367802f06aa005c0b581d304aa02043248711222d0956017823b0d9e0d5400b868f0d1a3ebc0e2c6490eee1dd4297803b0f0e0e841cd839523923b542e8951125824a8c0e241d3805e015c11d802d0d9e0d5434581d3010244546848775059e3f5c3c386ad074209548d6824683a71a2c367823b002e09fc34781d2810300bc02b823b005a1b3c1aa816b0d221a2c18e87a50fd23474888829d0fc620e412381b901010c7611d802f005a1b3c1aa816b0d221a2c34691d124360a748898fff048e220c0ec8ee8853b5604388900084771b3c017835502d609d413f86910d160c9c8168ffd2b02015c3ed91831a3a44148858d090eea0b3ca909108805f09fc11d8e1d04fe1a4411d8dd902d61a2c70f95810fc620e401c802f002e076412386491c45091e367867b048d08ee017816b04ea09fc348868b0d9e19ec14e823b1bda37546f781d9007256043f18839048e09fc13a80170c9237ca123c5d10a8e091a14ec8330fb600bc00b816b04fe1a4434586cf0cbe19ec007829d0072560411c93b7089a38d418a8d970a8e0764673816f2ab6010c1c985cd0ba21834011863d1f590a76419827f1bba376c0ec87111bbe0a7429785d10b9e378c2a3855b0f0e1134916839b2392538a14ec6491bc508ee348827f02d60194017918318ca4b4c1678d091bbe00de01c801702d609fc34586cf0cf6342471b8e4103b2) (q (ReplayFast.packedGroup 6 0x6940be82d8837b00ec18581b11e4e523c18d4179805e00ec04e8179000a09fc05086d104aa199c35886b5054206f4123830b0362173c79e87111e7d06f60de8247a32212e43c341bd807606c42e7824682f300bc0bc81a5800a09fc050819282f300bc04e803b02f21e1c204800504fe028492f8255097206920bcc179005e001413f80a10da209540de4179852a10040b0815901b60c7c0bc42958076088410d8108848f0d3478d82e6834b0dbc0bec30d02fd05e63c38e750636415c002839104f603941c681ab055e424415086f50da2133c82a40af807604240d2829e807300ec084800d053e0964031861f0312022412381aa805f00bc01c80af02f247241f3827b07be0c0437c81a71f0105e6057802f0293054c09dc03b02120e541cd83a102170a7c09a813b03d902be3c38211007300bc01c827b015e0b1c6118295251a0bb41f2810b1d3102be0d580af001a0bf46ba40af80760424002802f00724ef41ff8221074204d414f81ed027605e40a981f1075a47241f38301015e052417683d302fa03fc39491f9059a0c1c7a44035881a00d2057c005005e00e43c383a102921b440be93bd079a0a6429f86290eaa1cc42888745015e16dc8bf8119242e16a214cc02f00721e1c1d0822100760c2c0d88f0c8293088401d86cd1466173c18581b11e7900e63458149189a5a5499b80dd007e1b42017c02f0d1600e414c81498542052214cc039050200bc34582bf189a5a547ef803f266d052666b817c807300e4140802f0dca03dc3458299057e521c11f811b0222226c9df87870586052401f84b125260b5418d82f703c648d42048367056d0b56862905705aa407a0a4c7870da209540a486b1246a0bda14cc039041f05846ba4039850200bca4786f905421edc7ef8931007d00be1408691053200bc06e811b041e14a401c86d104aa1ac43be403981ba00e2017c02f0f6e1e1c16e86910da21ac41a7cf871fb21c447ee42dd853200bc29487b71d310b263c3831b1f2500be14c86910076314c12682dd0012001c09780d70a52044490b81070bde0b243c391b927ba00ba164c3ff04250a6634882990592100c21183e3049a0b74097812503690b2614c878707010a66a478787290e0a6417b8f9285330564204802107da036463182c90bca4aa414c8ee28683594c142433da76a1df218fc341063d0cbe06d93ee864f0364335431f9866039218ed057073e039214ec28904860a7218cd5d30477025c11d42ffac82588c83c42bb87160e1415d42dd85020a2402494d685a73e2c0df8f08853b097401141fda7e60b1c34a9336833b0674925829d03fa1e1a14ec3970f0d064e12a81930da1095600291ba848f0fd469f423b808e046a11ac213000a10348dd84390ef5084e00289b884131a6c94d41fba0e20d44831402f8e8a0c1c0174149a14e07ec84f40a3814605220ffc2590506311409a4197832e293200fd0e5003e38ea0f3c07301bd005e18387450b92005a0ebd05d130a419a059c0b3067900f6874844b1c7d005629580db12be005425394cf02360efc37e803d0d3907166fb8df906a237fa0cbc60b2691048609084b502f71ac40b5c0050da1048624f80a100f73e747e583511f550196280915c80bb00ac9334039a7421e1a00ed0df22760d44881400fa1de445c1aa8e48800b001434786cf00724b3413b868b00f600740bd800f07561dd4388805c80c311947cb405d842638aa007c0050d1a1a3c3678039259a09dc221800f0ec6048201cc17b0d2200147aa800f0d1e1a2c34686cf0cba018485690d3225e40dc01c93c70fb6460c032847f069238a475b92fd00ba1dd47eb4065801e00143458061215a1a3489786911eaa1a3c8698039278e1f6c8c1903721ee019463281e725a6065a030c17b000a003c34681c500c21dd4827907b0ec641f2030c1c50d2200147aa800f0d1e1a34367865d0cf605ac23f83492796106c03081d700ba3abc75c93b31d15075e80e903b206a1aac0eb405d80ba38ac85792fd226a1aac88f40618fd2486c11c81ff216240748578eaf1e4a1b4c16e806121521aac85941ff86323ee20b5c6911eaa003c347868b0d1a07fc3f4921b02d6416a0ffc00f03cf413c809906500ca2104976907324fa3c641a5907d0b3a33720ebc7632079071633d868d0d161a3c00780050d223d5415581c50fb6460c32e86cf050211fc0bd81d725fe1c4487c8c652071075e6848775059e3d9c63290fd21421d8c87d41c582d608d4b15909882f71a440028f55001e1a3c345868d0d9e19740bd828108fe44c486d903f20fe43fc0b587db0e22460c0ff9136832f0b3c684912c82f7001434786cf04ee4b340bd401d803a416a0bdc3c121b505ae01c8183032e4f1c83d82ab225d03263889117209240348778d3b1d89030e3889146800b032432e86cf018611fc13b800f0d221a3c345868d0cf60434087809d02d605ec7a780050c92394c7558e7120ba13741b440058a5e1e1c8e48d49000905ee0b580c3021e48840868277001e05ec3c2840308460ecc0d3c2c305f206aa0bdc16b0186043c910808f013a043406486cf0d221a3c345868d0f0e14ac9b88e5316761924628820904de13740778b410cea15cc5a2929102f639420b5c0c3013a0434064865d0d9e11fc13b800f0d221a3c214816b0636415c84f81c5214d) (ReplayFast.packedGroup 6 0x41e40f540638c52005c0178f431e3a0b943898f4701421dd41288fd7227e515c3b08f4880a30a7c01d801707d606e40178259036208f412987530e263f5c3ba8f468073006c18080392392003201cc301006a006c00b81b9005e00ec0a98109001a06ac0b1822107c218841f8829f24921f443e3927105060e1409d80391a523ca482881b10e220ab43149335215643047908e7680731c5417285291ef500de8f080de806b06ac01d81f50211006e00d84111ae9006e17e81aa802f07b400b802f007600d4619939d2ad2184c06d916b299e1a0c0a5801b007204444ff91bf1a1211841268037134d00e6a67814b22d6036c309891b00a242e48df93488037005c01a939d1866006c01c4051a99e052cab4808d021a026a01ac01b005e00d402883010df21e1c84891570e26453a028c035002e006c61c958f007300bc3c383070e8a03948a9871322b500d600b802f006a32841f680d92b1e3dcc193809d0a5e080c0fe86bd0d7612fc0ec8288806b1be418082db0037005c8e4810504dd005e0f6801b258a006ca3381ab026a006c00b8221053e006c00b8153007200d41e194c4807300bc09d94e4806b006ca338c53046200ec08483f902a60c141bf801707fe00bc04e83a100a2097401a80390506018c84d8e0b00e2261c19a8355214901c601783010df242fa031c02f05ca1c544c385c50df242da01cc37f06060f842a3873b18fe1d1469882a7077900d61bf8303005e37d4828904b0d920b9401680010f4a4744b28819b06c9005e00d82c3002e0e841d282f9053e04d41bf8f76802f006c0ce82c328ce06ac00d9467005e0e5c04e828b18a608c40288263049e0ae41ea815300760a3c17c810905c609641fd861f006a1b94180801701d20b7c3fe88010fe61f5c1588217016e02fc05c818703023c0c1e783490389005e130809d217a044444f81d5002d00d601d810905f20a3c11882b30fe246040f481628037056403181532bfe00d401c805f035600ec17a82f70f0e00bca6982fd104e0a7c1c1813521160c7440482bd0606006c1724035841e00e401a802f013a0e7c64340398072083a031c03b00be0834040815900e2017c03180350cf618a43c394d5054600bc04e8e3f048246dc804940900563afcac2941481030564038805f00c618a43c3840d0efe1d3401a802f05ca027c14f81351926093c8db4071805e13f2028c02f013a48ca017c02f04ea00ec038805101460204201851702a6042c08440a38f6e0206017827500a20b22038c071277201c4017825b0f0e0a6a038c02f04b601c4107802f04e205e40ac8071805e096c16183fd02a6014401d810903da04d41fd80f504b2086c01786b704b609c41f28d0d2425014601786b700a205ac12d805100e200bc138809d01463d3c0ce93f1072e098405194670372478405a83010df2414c700906b00b2020484780af0e8902d601d803f217a09cc21d40afa8ce06142e283010df2420a051d467034d01c6028819d005e09c404e827500e2058405184b11fd205e40cc81ee814700ec05a4071805e1e1c138809d03721adc1c68e05005600043d291d1243601c48318727211101c634483650306135c151840080a30144a338411005e09dc35b8271080645c4002827519961b4405191fb059e01c4088811b0d0603ec25484b106021be40da822f060e1d14805908f21d659f47444071815e00bc35b80050da20144038840322e209d466580a30846519c01d80c7030a554c11786f902061e2c09c862903c2562a063d467018e2dc4100867c818f02dc0ff8152815f00bc35b80050da20144201827522e209dc4d481db03c617142b48307053e02bc09a837f1e55028e009800700ea028a038d43100a300bc13b827504e20144092878700e23fc406382f680e301c40288113028e0494206802f000a09dc0dc91e1024636ec798805903a6053c7a541478076051c17e824b04460aa20a3c03b035207340c48278824700bc02891e1022601c413b81231c46051c7228301055609e40d18e310a5208520a3c125081a01440028071029d048e0178051024a4784089840d04ea001403881b90246429c02c81d3029e430a091c03b005e049412e8051036e048c08e8113081a001403881b9029a01640a381d31dfa053e939833d0de905360178051024a4784089840d04ea01c413b81b9029a087c175877d222e1c4488a90ff234e07920a6c02f03a6053488a4147862e00ac0dc81570f4a1eec0a381f90071044e017812504ba0144138827504ee00ec7a78113036e048c3c390571dc20c5c09a80c7818e00e2089c0510f0e044a0a6d27319ae1b02092c051005e01c435b91fb00ea1e1c0b08113815e3c8a028c02f04e209d4002807104ee06e435b8629006a1b443c391df23f605842df8cf91c0a415c02880751e9e518c9fc8081212d01c6017827500e100d63c3803480e300bc138800504ee01c40a68529010901c6089802f00e20974002808904ee00ec0a78125036a1e1c0918035036d053e650833f05e606442164113805e09dc0f18113005e09c435b89e5186e0532089c02f04ee076c0f1807104ba0224092833f05e6053c0894071805e09dc35b803b23f601d403880b503c6044425880dd0a5d05e61f680d922d633a2017c005005e028436886b10cce095404e827f02f200ec12385cf037a)))) (q (q (ReplayFast.packedGroup 6 0x4c405e80110026001c03c828504624874213847b022a04fc0b981f100e201441268913001a10ac32f83d70606135419085f9101a20242988863104e063c17e8b4116761cec07786030aa504fe08a814f04124b2a05ec09d005e4874145839f074202f43c781cb02b6245421640bd813a05dc017921d050a0a2c1cc81991b8204fc017921d050a01d405e9219036e117409381a2817b00bc05e80470222502467b4199813a1b94461912909ea506c01880f70016001c7d091fb2d9606640db81150ad5007600e87152281014e86790f306a2446a00bc053002d071618980168387077400b41bd9eb2005a0dcc41d002d06ae22a80168107020c00b4015802a005a0d4c1cf002d069e0e48016834b102c00b41a386f6005a0cdd373002d06661d88016832f0eec00b40bb8176005a034c069002d06568e98016817b02f400b40cf819e005a0c4c22d002d061e4778016830b0a9400b4183832a005a0c0c1c3002d05f616b801682f34a6400b416983be005a0b2d289002d0386070801682c708dc00b40c18182005a0b0c911002d022e045801682b3192c00b41579a02005a0aac69d002d054ea998016829f19d400b414dac8a005a0a5cc3b002d05266c58016828f37a400b4145a852005a09ed297002d04ee450801682734d6c00b4135a576005a092d1e9002d048e9418016823f48fc00b41158c46005a089c63f002d042e31e8016821316d400b41058b86005a081c5c1002d03ee2de801681eb16ec00b40f18c12005a075c5c7002d0396313801681b31e1400b40c78a5a005a05fc52b002d02e63298016816b193c00b40af8c92005a051c647002d027e32280168133190c00b40818c82005a038c60d002d01363058016807f41740278dfc80631b64192402782ca005a000c00105ca00fa000c01704de02ec09e8001010627340b4809913dd000600b826f0a563ef4013801704de14ac000920f0eea00c4196803f0ec23ee201fc01704de00042958fb2804f005c13780bb027a0004295920f00e20134013808d1ea61dd4018809b1f4a160478381b12d96020401f409b8652025408c4027802e0134137852b000201c409e84171f7a009c0408196809b09bc00080a10135009e00b800104de14ac90780bb01d6004c9ba830d080a125c013860b0c7e1dd41bb812b0bf2028401f84ef01bd009e00b800104de14ac30580270b76478404f80a30c7e483c24b86bd0eea00c47d2804d082e02bc2c08f0700ea06bc095951925e902be09e825b050d013600b826f0a56000401385bb23c2028c7d2920f0eea00c435e84970c7e182c02692f7022e03ac27885f902563c1c2c08a348147005c187826e813f000413780170a56483ca0490bc811b189400b40898646005a013c0a1002e0004137852b025a05dc229845106761b0c8f080790f6a022401393ff0a7e0bac983880e804f005c295860b0dae009c36e80650a19022600b91e106760004137852b0c1641d428184ed022a3eb44ff921323bd01c67c082651efd000600b826f00020b2a016c0170c4a027a000c0170002023413780710a563ef431f82552475000600b808d04de14ac26b84b70b8212b404480dd1ef63edc6e38f9711c64b44000802d1f721e948e8868506c9024e9eb883500b9023613786b102d6022400b826f0a561ac40b5813d096e046400b826f01ba036c06b80710e12103431289ff05d20bac0498f5280e3005c03880a30d6209bc29587270119028e00b826f014614ac0b586b725fe27f2051c01704de14ac044813d01023dea04fc40d0425026e00b852b023604640bb948d025a01cc311850326ea41d2049c7751982405418883ef06720cc4140408d802e182c35893810c761c32044c0170a56046c25b84af0409020613780dd043901c600b82cb04dd018e7e58e5d09ba3e6a02fc01705ca3f2c7df864903590146a358016806b51dc00b402f897e051200dc2d31b91005e01a8017037200bc149801b07ca525c0174035805e0ff40178035002e06e43c388cb00a21d1418385cb22950146ac7801a805f00d400b81b9057600bc1d18d72805f006c20191b5005e052201dc6bb007300e4905402f806a005c0dc840300a218a400d83e5007607c406c91c92c824774049958f0f6647dc1ee955b038e0b0c44b8a4d0036005c0dc802f00be12e435191b7014204342e88ea680bf48b424c80f080a300d400d8017037200ec18581b100a2036428b96412b1e515c183820680a3054c09d91b5003500d63db87870f6e00d4108403980da047a01ac089003700d400d822107fe01440a9803901ee005c0dc802f00c642e403881ab053e042c1f08ee707c604ec141824300be02040aa832b05390206136834328e1017e00b80350036088414f807102c6188492487d30f3606ac01781b900a2054c085813b04860f84773828307c6018c85c805f07fe00e407b87330e7a1cfc56a853b04d2096425c8d0524b21a8a038c03b0211018e02881530356058c37082bc80bf00ec0848035003608840288153002e06e4379810a8037006c02f4051803600348e486f900723e0400d800d0072472437c802f1f9600e400d800d23921be43898fd30036003401a8221002e06e401d8039075a0ffc28b83eb23921be40288063258245cc17f80f70eea0cbc7eb876100e218441244071826a005c0dc82831656) (q (ReplayFast.packedGroup 6 0x2d40248cf6807703c408592568047031c0bd803b0036044405f80c700f60bac142921d00461a5c077407b8076006c08880bf018e34240778023243a117cb1f800700f632fa011c0c7005e08cc04c80af00450046063801102f6030c05f9129018e05ac00840c3869e02bc06181271f81030e0578f7c803b4224061914480230074079801101fe02bc01d804e81ff0074840801101e6007401d8fcc8023031c05f801108b60df4079801d018e02fc008845b015e03fc027810f0047008c71e90e706aa4432087c0af018e02fc008845b01e606b409040ff815e007484540f3803a031c05f80491fa1007606380bf0022116c04c8049225203bc01c81fb0e260072077c0bf266d0266063809901de048421380af00760ea2077c0c70e2a03bc01d81fa81df031c057803b076902660778099002503be0318099815e33da031d1570e264242027c013229d00768778351222d004e009870f0e2a424a009d1510e22422a008c01b011a004432e80130f020efc06380bf035600141e4919f0df2234c04c801d1282047c32f83b9009e1174aa580bf0df2003405f82fd00c62cea04cc65f0cba02fc063834908fe514490596470385007604c801d2111026691c8cf6802702fc06380af009205ac67b4011802202bc009401180220264009c03b01e500460638d0901de03fc05f8011247a06ac009840d011a198400d810f01e6044493283cd07860f44059858f0a89043e966935d05da0f442d140ef818e05ec9a580f3015e03bc12f40f381de031c0bd837c81df023400d80bf018e11740048007247a000c9a580f30bf2026407740f3818e02fc22e800b0cc21514077858f037103be06380bf123a48e427a815d087e1c547df40cf818e05ea01dc01b018e00ea03dc0e5050a0a2c13591fa8073006c063803880c7006c03180c700f6033c1a88f790e223e7a067ce5709ba3e52051c01b018e042409980af0751020608a80f12445013e08580990012001c26a95b0802f006c08880bf0d661ad40638ca502c200b465f80af26ce005a01fc10d0415006e063801b0216033c0878115007e5824040801e807f006c040810b007d006e00d80990146033c08780c7009e03b400f404f8132028c01fc0cf021e031c71d9141009e439200dc0c700360e4c333803f015e05ac067810f018e01de7e880f31ba500fe1c98667021e033c063803f02d600ba01fc3930cce197c05f93ef021e00c405680cf018e251423d807729ea46ec2138127007d006e00d813d018e03bc057823481df031c0b586b10d6a033c087817500971094388910501de438200dc1310bea033c08780c7003602bc1ce93e3031100f61d7804a80471c5401e401b804604f409880cf021e031c213803f005e006c9ae81278e223f0a00dc0c7019e043c01792cd017e049c00085390b4204040218171003604041998284804704f409880cf021e02fc063813f005e050c23d935d0cba199c14b80228287031c05f819d004504fe067810f018e02bc09f866902920ea209fc0fb020a02bc067810f018e1514009920d075104f609e80bf2252031c0b5413d818e02fc89480cf021e04f423d839c827b031c05f8049016a04c42fa80cf021e05341ce41318bf233442fc80af19c903ce0278fa2819f02fc063888b27ee487402393090cbe03c41c980cf0216155c2fc81f1078a0f44079894c819f4f6406380bf27ee04c4445865f07261974023810f019e111438a93d91f7d04c6445865f07261974984921d27ee482c4c28115028a14e40de81f1078a0f44079c2c52bf9033e840843d1bfa03c41ac8d1903ae419c08a85a3070d02f605f80c7020a02f205cc0b9020a040c0ac80f280a714f42e640498dca014c057809f0226012406788c32252513407b848101be0214034c1d10bf2165c0958068819f0124029964d00a602bc02480cf1f7651341e340cf9f4a04c46e3846506b23e5c7d980cf2b6615946c4816b0d6e3d540848fb905461a7c7b386871db20d2c12b4131820a0744ad983a71f2e4b0c232406980d225c40bf406d880e067c4cd404980da014c089809f015e04c4a26804901be09bc08295b282633eec036944d034d012606f93db2b66230c0a1855700120122042cc9b056a53ca036c06d225211ea036c053015e0424ad9808500da11e40b583a6810b44a4905405381b204c4894944d00a6021437c40538ace014a098c6e5243a56cca0d88c31f7604fc080800b000e04f4a26912905c203dc9058361026202f49ab413dab6603c409e413fa8363eec0da40d18be650640684131814602bc040933909e90216a2680851f7602bc894847f06f9021637280f7225251340578081006206f409f80bd005e4d0c27a941b0d2a4c242ae8085050a04041b08130827f0d24966881d022100fe01f9080826335c41d140ef86aa38da076c6b502d5021e02681f7235501e608a816b04aa44e2024d4f30bf1008e01180491b81008e04e80bd010e072c011817d025a08ec0d184128047027405e808703964cc403b839f259a482c6db82850cba04540c885a1243a062c0cd9509004609340048945034a17e2011c18b047e08ac0118111016206f40af4049817a02740f1839f074201e4334865d0d7e1b0c8eb828500920934028874301da053c21640ed81da05cc08a81270b5901e605e920b013a078c1d0839f06f2) (ReplayFast.packedGroup 6 0x2c00f8016801700846e780210016006400a80030022046c07383e9061203940f985f3081e02ca010c003000e022c0b4800500420a349719371005606cc07c89711d020d8c3ab80910cbe1d049a8811a8043000c003808b02465b2c0b480e503e6001414692e32d1649ac4b781b2803f000c003808b02d202140f980d12d1500560728007000601c409c80150066034c050811901fa25c40a887ed0062005a007c003001e001c0b480c104763e12009c0130037004400d40138026001c002800300fa007c01281030236008401180df0076009a011c00701ea09d413d800300fa046c08c8f670d5e089c03780b701d2016400380052a6a499c01187a50f460d2c8c18791036631941af835d023a18743c684cd0522029c43285230dfe4bfa010c02100063c1a012c02100063c1c00f800300fa05dc0098007004a00a4078804d23da046a014c007000a000c091808b0361009600180410696009413d9534804b000c81a802380b2008c003401f800a000401080031e0e01f4001811902361e2c00f40218006008401681bf1f11008e9fe92ec804301f40018023004a54d4014802104f605da010c07d000e03d40818007000a000c76883330041008e011802d800a0002011c0031f6201f4001811b0376004c0018ed1016e001c08180f500b2499c3d2921b23a2001400180430046005c0b781710dca1b8c4988083023a33246668f971eaa15fc2bd8689012608941b586030f1a132c9ea4023800e000c18a833706663d5433f82390d121a1c89584ad21ad004e0018fa48023028400340098d2a05e2003c01100aa001c04f808f012e008c00480030712159c2c68c590bf200b419580b1002500b600180070022015401185670cce0e24047934b013e0dd40048019026e00b406e8d1f011206a2016c0030046159c333802d0cba1bd2016c011011e008c9a58003242a41d2008c01100060122011c03d02d6008c894817b0006012c00e4023807a05ec12a8011000600fc0168ca5004500fe003803d02f601340b580110012001400180cb01ae012400e808f0656316401f85f909e2012e4718fb6807b00440274013815a045a008c00300221122004c007000a0454004803c8023000c18c8003002208ec9b34011800e002400883cb0425004600380090aae021c0b580570006004c025800702f609540018011022e023c652802d020d015e274912880ab028402a86c5082901560258fd080a7019c0f34051811a17e2027c37d078e02bc12f402f81ca00ba011c3f70329003e25d807e800b001c00780eb000a0274082800300460122007c09d01d60144057804f00ee03ac007404f80a202bc04e80eb009e374a028c0eb0891013e7e883591f5d012e12a817b02c1012603080ed074d011e001823b12e100fe2a08052807b1734003403b8dc6040c984403981ce57f49154027804e03d400b8039008e118c09284ef007606c41c8828904b6065a01dc00301ca071408c821915b500e632e8245190e0a141c8807503625b2c8fd4027800617342cd80df004e4fda019c11b022e04ec0a3809701f20efc0aa402f880e01b4920402b92464dc2013c4ef022a046403780648013000c0044023800608ec23040178142005c00dc0031b8d005e075800101ea040c0018017025e008400d827b003d006e00b80030232008c00d80de804703d4001809520e900860018119023605bc02880db29ae09340a080e0802f005c00ec0031ef5005e00181190236005c07a80eb003a010c11487151eaa008402a80591e6a1284796401d81d6000400b80f50046000c08c8715003a3d540668fb3004209d404a805700b23d92011c00302323d540668021012a01647724021805659243ee805c8037000c00d401f9da200760e08f88803703840c18c52802f000c7da4013808e4d9cae9805b260d00460898319023608ec2ab930726cd003e07d81050292483432e838e8013044c05c40079f62000e008801b017e031c0018007094a00e4099849f2252042467b4007800e031c05f800318aa319c02f4007818e001c0d380c7001e05ec004400f818e1adc0b54009818e00440018007001202bc05f8049021a006c178800f04fa0b1c7298b0f162206345864009815e0022007c003021a1bda004c53900f1001e001810d018e001c004800f009e00740b586b7007a031c008804f000609fc01f808f012e05ac333810b020a03dc0a2810d01e202fc00981af05a201a2009c16b0d6e19740c9842e801f02fc063912902d6031c12f4009800e00440a28003017e048489480ef25ee19840d5875f00421be2003c003021a0024067800680131b94008854700360264743908b1d7e43a405282ad09ba00cc34088370189001e3728003021a031c009801d02d609f435b80c9004d000e00d80bf018e044401180030012005c057800707b61c440074007818e02fc0118003003604440048017000e05ac89480af0861005e0ba801f0092012a003c01b022200240018007005d0026008801b017e031c01c813309b2199c7408080800f000c05180108007008c001868f0d2a33dc057804e8007008c00d8111002202fc06391d708be002400580070006018c040803b130a01ec00b816a80c73a04a798667016a02bc0b5804f809e004c03140b5abee461c67b407b817e0404011801101e2031c05e81af01ca))) (q (ReplayFast.packedGroup 4 0x1c000800d01ea00ec01b400d8006046c0038177025a33cc8f086950309000600480050002003413a82d28013000c03e811b023202a4007800b000e001432b800901ea06c412d807d001e00240038011009a000c08d8c9b000a0464037800b01ea06bc09586e501ee0142008c0030236002401d800701ea0464054800b0cae1e2c008809b2526037a008c00b000a06c4202834705de46f41e18035007100260018119023602a400586570f16001c00480bb026a06d43718041025a4a4cb4a86f88013000c08c800b00de001c00283470012541a007c0031f62000c133800d800e1284009400b8016054c06c800d0016054c06c801d05f6038a005c003001603640ab816511f6058cb5493b48017002c001800f013e015408d8011005e035437c80030016003c04f805502360044017804502324b8c3c58007002e0d1400780070022002c0b48003013e015408c802f047603d4acd933b01be4fe40a540118006002c007809f00aa046408d92e3043203f407c800701ea001400a96cb03e610640d981290022005c0c0806a802302ac160400fa5c6001c0509371081e001cb6581690006003c08d83710b4e1e2c0d0938d008e34249ff8741000e000c08d800f06e2452437c937101d205a47e09127001a11045a0816701c5002e0018123000e) (q (ReplayFast.packedGroup 2 0x1f408c811b00120004006868b0022045407a80bb026a061c080853502da4cdcb4a4011801a000c03e81192b4e004a006c0010012000c03e811b023202a40078007001a05dc09680730dc619cc1a0400d800601f408c800b023602a4007803b00a6041c00380f501be026c8f380888003000c03e811b001e) (ReplayFast.packedGroup 0 0x1b001e002c00380050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37239 : (runProg 6 (evenMask 217) (s37239,get4 s37239 0) p37239).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 53] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6523 := (m.poolC false [27, 57] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 53] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6679 := (m.poolC false [53, 57] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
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
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h40 h44 h56 h60 h62 h64 h72 h80 h84 h88 h103 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have good : Claims4 f s37239 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3542,Z7535,(R u1 Z3 1)⟩,⟨Z714,Z4980,Z714,Z714⟩,⟨(R u93 Z1582 93),(R (R Z5781 u62 62) u126 126),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2333 45),(R Z6824 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z3735,(R (R Z7667 u44 44) u88 88),(R (R Z162 u8 8) u20 20)⟩,⟨(R (R u84 Z1036 84) u88 88),Z5138,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1815,Z6134,Z1815,Z1815⟩,⟨(R u49 Z2528 49),(R (R Z7009 u40 40) u44 44),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u72 Z334 72),Z4193,(R Z7776 u44 44),(R u72 Z334 72)⟩,⟨Z1254,Z5298,Z1254,Z1254⟩,⟨Z1968,(R Z6418 u40 40),Z1968,Z1968⟩,⟨(R u56 Z2790 56),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z525,Z4525,Z525,Z525⟩,⟨Z1419,Z5589,Z1419,Z1419⟩,⟨Z2209,(R Z6670 u64 64),Z2209,Z2209⟩,⟨(R u127 (R Z3261 u125 125) 127),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3593,(R Z7589 u40 40),(R u65 Z32 65)⟩,⟨(R Z774 u80 80),Z5014,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1645,Z5915,Z1645,Z1645⟩,⟨(R u45 Z2397 45),Z6853,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u84 (R u72 Z186 72) 84),Z3801,(R Z7697 u40 40),(R u84 (R u72 Z186 72) 84)⟩,⟨Z1091,(R (R Z5181 u62 62) u126 126),Z1091,Z1091⟩,⟨Z1852,Z6210,Z1852,Z1852⟩,⟨(R u49 Z2576 49),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z429,Z4314,(R (R Z7800 u40 40) u44 44),Z429⟩,⟨Z1328,Z5443,Z1328,Z1328⟩,⟨(R Z2000 u40 40),(R Z6486 u88 88),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u49 Z2907 49),(R Z7341 u88 88),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z551,(R Z4624 u103 103),Z551,Z551⟩,⟨(R u84 Z1456 84),(R (R Z5623 u62 62) u126 126),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2230,Z6743,Z2230,Z2230⟩,⟨Z3341,(R (R Z7451 u16 16) u80 80),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3645,(R Z7613 u44 44),(R u65 Z65 65)⟩,⟨(R u84 Z922 84),Z5064,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1725,Z6010,Z1725,Z1725⟩,⟨Z2469,Z6874,Z2469,Z2469⟩⟩,⟨⟨Z265,Z3866,Z7719,Z265⟩,⟨Z1141,(R Z5227 u103 103),Z1141,Z1141⟩,⟨Z1869,(R (R Z6310 u16 16) u80 80),Z1869,Z1869⟩,⟨(R u113 Z2616 113),(R Z7166 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z476,(R (R Z4364 u62 62) u126 126),(R (R Z7822 u44 44) u64 64),Z476⟩,⟨Z1355,(R (R Z5492 u62 62) u126 126),Z1355,Z1355⟩,⟨(R u109 Z2122 109),Z6550,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7380 u44 44),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z579,Z4906,Z579,Z579⟩,⟨(R u93 Z1485 93),(R Z5664 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2279,(R (R (R Z6781 u16 16) u80 80) u88 88),Z2279,Z2279⟩,⟨Z3434,(R (R (R Z7469 u16 16) u44 44) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3684,(R Z7649 u88 88),(R u1 Z102 1)⟩,⟨(R u84 Z970 84),Z5106,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1762,(R Z6071 u40 40),Z1762,Z1762⟩,⟨(R u113 Z2508 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z291,(R (R Z4115 u62 62) u126 126),(R Z7750 u44 44),Z291⟩,⟨Z1170,(R Z5260 u103 103),Z1170,Z1170⟩,⟨(R Z1946 u40 40),(R (R Z6342 u16 16) u80 80),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2726 113),(R (R Z7237 u64 64) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z501,Z4442,Z501,Z501⟩,⟨Z1394,Z5536,Z1394,Z1394⟩,⟨Z2174,(R Z6610 u40 40),Z2174,Z2174⟩,⟨(R u60 Z3054 60),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z615,Z4932,Z615,Z615⟩,⟨(R u29 Z1508 29),Z5718,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2307 45),Z6803,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3493,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3564,(R Z7556 u64 64),(R u65 Z20 65)⟩,⟨(R Z721 u80 80),Z4986,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z5805 u62 62) u126 126),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u109 Z2356 109),(R Z6831 u40 40),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3741,(R (R (R Z7672 u44 44) u64 64) u88 88),(R (R Z166 u8 8) u20 20)⟩,⟨(R (R u84 Z1040 84) u88 88),Z5142,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1822,Z6150,Z1822,Z1822⟩,⟨(R u49 Z2532 49),Z7028,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u72 Z380 72),Z4204,(R Z7780 u44 44),(R u72 Z380 72)⟩,⟨(R u93 Z1286 93),Z5419,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1972,Z6434,Z1972,Z1972⟩,⟨(R u127 Z2828 127),(R (R (R Z7300 u16 16) u44 44) u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z531,(R (R Z4548 u62 62) u126 126),Z531,Z531⟩,⟨(R u60 Z1426 60),(R (R Z5596 u62 62) u126 126),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R Z2213 u44 44),Z6682,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3317,(R (R (R Z7436 u16 16) u40 40) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3616,(R Z7596 u64 64),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5027 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5947,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z6858 u40 40),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3828,(R (R Z7705 u40 40) u44 44),(R u65 Z221 65)⟩,⟨Z1107,Z5210,Z1107,Z1107⟩,⟨Z1856,Z6238,Z1856,Z1856⟩,⟨(R u49 Z2588 49),(R Z7106 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4321,(R Z7804 u40 40),(R u65 Z446 65)⟩,⟨Z1336,Z5455,Z1336,Z1336⟩,⟨(R u72 Z2069 72),Z6510,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u113 Z2928 113),Z7347,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z557,(R (R (R Z4644 u62 62) u103 103) u126 126),Z557,Z557⟩,⟨(R u29 Z1470 29),Z5632,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2236,Z6751,Z2236,Z2236⟩,⟨Z3359,(R (R Z7455 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3653,(R Z7629 u64 64),(R u65 Z69 65)⟩,⟨Z927,Z5068,Z927,Z927⟩,⟨Z1735,Z6030,Z1735,Z1735⟩,⟨Z2478,(R Z6880 u64 64),Z2478,Z2478⟩⟩,⟨⟨(R u72 Z276 72),Z4050,(R Z7733 u40 40),(R u72 Z276 72)⟩,⟨(R Z1145 u88 88),Z5235,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 Z1879 45),(R (R (R Z6317 u16 16) u40 40) u80 80),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u60 (R u56 Z2639 56) 60),(R (R Z7188 u16 16) u80 80),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z483,Z4376,(R Z7830 u44 44),Z483⟩,⟨Z1359,Z5510,Z1359,Z1359⟩,⟨Z2144,(R Z6566 u64 64),Z2144,Z2144⟩,⟨(R Z2997 u126 126),Z7389,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4911,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u93 Z1490 93),Z5674,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2289 u124 124),(R (R (R Z6786 u16 16) u44 44) u80 80),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3454,(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3707,(R Z7654 u88 88),(R u65 Z116 65)⟩,⟨Z981,Z5116,Z981,Z981⟩,⟨Z1771,Z6086,Z1771,Z1771⟩,⟨(R u113 Z2512 113),Z6968,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z300,Z4136,(R Z7758 u64 64),Z300⟩,⟨Z1190,(R (R Z5266 u62 62) u126 126),Z1190,Z1190⟩,⟨Z1951,Z6350,Z1951,Z1951⟩,⟨(R u56 Z2738 56),Z7260,(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z505,(R (R Z4464 u62 62) u126 126),Z505,Z505⟩,⟨Z1403,(R (R Z5549 u62 62) u126 126),Z1403,Z1403⟩,⟨Z2178,(R Z6622 u40 40),Z2178,Z2178⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R (R Z7416 u16 16) u44 44) u80 80),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4956,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1531 93),(R Z5726 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2315 109),Z6809,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3500,(R Z7509 u88 88),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3572,(R Z7567 u88 88),(R u65 Z24 65)⟩,⟨(R Z746 u16 16),Z4996,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1606,(R (R (R Z5826 u62 62) u103 103) u126 126),Z1606,Z1606⟩,⟨(R u109 Z2362 109),(R Z6840 u40 40),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u72 Z174 72),Z3760,(R (R Z7681 u64 64) u88 88),(R u72 Z174 72)⟩,⟨(R u29 Z1056 29),(R Z5157 u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z6174 u16 16) u80 80),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u113 Z2552 113),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4212,Z7787,(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u93 Z1299 93),Z5425,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1976,(R Z6454 u88 88),Z1976,Z1976⟩,⟨(R u56 Z2844 56),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z542,(R (R Z4582 u62 62) u126 126),Z542,Z542⟩,⟨(R u84 Z1441 84),Z5601,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2219,Z6702,Z2219,Z2219⟩,⟨Z3322,(R (R Z7442 u16 16) u80 80),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3620,Z7601,(R u1 Z41 1)⟩,⟨Z883,(R (R Z5040 u62 62) u126 126),Z883,Z883⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5970 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R Z6862 u40 40) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z233 65),Z3835,(R Z7709 u40 40),(R u65 Z233 65)⟩,⟨Z1116,(R Z5214 u103 103),Z1116,Z1116⟩,⟨Z1861,(R Z6262 u40 40),Z1861,Z1861⟩,⟨(R u113 Z2602 113),(R Z7127 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z459,Z4334,(R (R Z7811 u40 40) u64 64),Z459⟩,⟨Z1346,Z5459,Z1346,Z1346⟩,⟨Z2083,Z6523,Z2083,Z2083⟩,⟨(R Z2942 u125 125),(R Z7369 u64 64),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z561,(R (R Z4686 u62 62) u126 126),Z561,Z561⟩,⟨(R u29 Z1474 29),(R (R Z5645 u62 62) u126 126),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2240,Z6760,Z2240,Z2240⟩,⟨Z3375,(R (R (R (R Z7461 u16 16) u40 40) u44 44) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z88,Z3671,(R Z7637 u88 88),Z88⟩,⟨(R Z957 u20 20),Z5090,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1750,(R (R Z6043 u16 16) u80 80),Z1750,Z1750⟩,⟨(R Z2485 u80 80),(R Z6925 u44 44),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z283,Z4079,(R Z7742 u40 40),Z283⟩,⟨Z1153,Z5241,Z1153,Z1153⟩,⟨(R u109 Z1906 109),(R (R (R Z6322 u16 16) u44 44) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R (R Z7194 u16 16) u40 40) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z491,(R Z4392 u103 103),(R Z7839 u64 64),Z491⟩,⟨Z1370,(R Z5524 u103 103),Z1370,Z1370⟩,⟨(R Z2160 u44 44),Z6582,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u60 Z3008 60),(R (R Z7401 u16 16) u80 80),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨Z600,(R (R Z4919 u62 62) u126 126),Z600,Z600⟩,⟨(R u93 Z1496 93),Z5693,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2294 u124 124),(R (R Z6791 u16 16) u80 80),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3462,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3715,(R (R Z7659 u64 64) u88 88),(R u65 Z126 65)⟩,⟨(R u84 Z1019 84),Z5120,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1788,Z6102,Z1788,Z1788⟩,⟨(R u113 Z2516 113),(R (R Z6975 u44 44) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z318,Z4145,(R Z7767 u64 64),Z318⟩,⟨(R Z1197 u88 88),(R Z5277 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1960,Z6366,Z1960,Z1960⟩,⟨Z2779,(R (R Z7271 u40 40) u64 64),Z2779,Z2779⟩⟩,⟨⟨Z509,Z4487,Z509,Z509⟩,⟨Z1409,(R Z5560 u103 103),Z1409,Z1409⟩,⟨Z2185,(R Z6638 u44 44),Z2185,Z2185⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7420 u16 16) u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4964 u62 62) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1554 29),Z5738,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2321 109),Z6815,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3527,(R Z7521 u64 64),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3578,(R Z7576 u88 88),(R u65 Z28 65)⟩,⟨Z767,(R Z5004 u103 103),Z767,Z767⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5855 u62 62) u126 126),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u45 Z2384 45),(R Z6847 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u72 Z180 72),Z3764,(R Z7689 u40 40),(R u72 Z180 72)⟩,⟨(R u93 Z1077 93),(R Z5166 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1848,Z6190,Z1848,Z1848⟩,⟨(R u113 Z2556 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),(R (R Z4246 u62 62) u126 126),(R Z7795 u64 64),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1322,Z5432,Z1322,Z1322⟩,⟨Z1995,(R (R Z6466 u44 44) u88 88),Z1995,Z1995⟩,⟨(R (R u56 (R Z2864 u40 40) 56) u64 64),(R (R Z7335 u40 40) u88 88),(R (R u56 (R Z2864 u40 40) 56) u64 64),(R (R u56 (R Z2864 u40 40) 56) u64 64)⟩⟩,⟨⟨Z546,Z4596,Z546,Z546⟩,⟨(R u84 Z1447 84),Z5610,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2223,Z6731,Z2223,Z2223⟩,⟨Z3328,(R (R (R Z7446 u16 16) u44 44) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3639,(R Z7608 u40 40),(R u1 Z45 1)⟩,⟨(R Z907 u20 20),Z5058,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5990,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R Z6866 u44 44),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩⟩,⟨⟨Z255,Z3861,(R Z7715 u44 44),Z255⟩,⟨Z1131,(R (R Z5220 u62 62) u126 126),Z1131,Z1131⟩,⟨Z1865,(R (R Z6295 u16 16) u80 80),Z1865,Z1865⟩,⟨(R u113 Z2612 113),(R Z7148 u40 40),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z470,Z4344,(R (R Z7816 u40 40) u64 64),Z470⟩,⟨Z1351,Z5474,Z1351,Z1351⟩,⟨(R u109 Z2110 109),(R Z6538 u40 40),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z2961 60),(R (R Z7376 u40 40) u64 64),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z565,(R (R Z4702 u62 62) u126 126),Z565,Z565⟩,⟨(R u29 Z1478 29),Z5656,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2272,Z6774,Z2272,Z2272⟩,⟨Z3403,(R (R (R Z7465 u16 16) u40 40) u80 80),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3679,(R Z7643 u88 88),(R u1 Z92 1)⟩,⟨Z962,Z5095,Z962,Z962⟩,⟨Z1756,Z6058,Z1756,Z1756⟩,⟨(R u49 Z2497 49),(R (R (R Z6938 u16 16) u40 40) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u72 Z287 72),Z4094,(R Z7746 u40 40),(R u72 Z287 72)⟩,⟨Z1160,(R Z5250 u103 103),Z1160,Z1160⟩,⟨Z1931,(R (R Z6330 u16 16) u80 80),Z1931,Z1931⟩,⟨(R u113 Z2713 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z497,Z4422,(R Z7847 u64 64),Z497⟩,⟨Z1383,Z5532,Z1383,Z1383⟩,⟨Z2165,(R Z6598 u64 64),Z2165,Z2165⟩,⟨(R u127 Z3042 127),(R (R Z7405 u16 16) u80 80),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z607,Z4926,Z607,Z607⟩,⟨(R u29 Z1502 29),Z5710,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2302 45),Z6797,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3467,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3721,(R (R Z7663 u40 40) u88 88),(R u65 Z130 65)⟩,⟨(R u84 Z1029 84),Z5127,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1811,Z6118,Z1811,Z1811⟩,⟨(R u113 Z2521 113),(R Z7001 u40 40),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u72 Z328 72),Z4164,(R Z7772 u40 40),(R u72 Z328 72)⟩,⟨(R u56 Z1205 56),(R Z5285 u103 103),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1964,Z6386,Z1964,Z1964⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z7282 u64 64),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z518,Z4515,Z518,Z518⟩,⟨Z1413,(R (R Z5575 u62 62) u126 126),Z1413,Z1413⟩,⟨Z2189,Z6654,Z2189,Z2189⟩,⟨(R u127 Z3246 127),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z671,Z4972,Z671,Z671⟩,⟨(R u29 Z1565 29),(R (R (R Z5766 u62 62) u103 103) u126 126),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z6820 u88 88),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3534,Z7529,Z3534,Z3534⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3543,Z7536,(R u1 Z8 1)⟩,⟨(R Z718 u80 80),Z4981,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5790 u103 103),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2334 45),(R Z6826 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z163 u8 8),Z3737,(R (R Z7668 u44 44) u88 88),(R Z163 u8 8)⟩,⟨(R (R u84 Z1037 84) u88 88),Z5139,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R Z1817 u103 103),(R Z6138 u40 40),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2529 49),(R Z7011 u40 40),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z340,Z4194,(R Z7777 u44 44),Z340⟩,⟨(R u29 Z1255 29),(R (R Z5301 u62 62) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1969,(R Z6422 u44 44),Z1969,Z1969⟩,⟨(R u56 Z2791 56),(R (R Z7297 u16 16) u80 80),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z528,(R (R Z4545 u62 62) u126 126),Z528,Z528⟩,⟨(R u60 Z1420 60),Z5591,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R Z2210 u44 44),Z6674,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,(R Z7590 u44 44),(R u65 Z34 65)⟩,⟨Z776,(R (R Z5019 u62 62) u126 126),Z776,Z776⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5923 u40 40),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u109 Z2409 109),(R Z6855 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u84 Z187 84),Z3823,(R Z7698 u44 44),(R u84 Z187 84)⟩,⟨Z1095,(R (R Z5185 u62 62) u126 126),Z1095,Z1095⟩,⟨Z1853,Z6214,Z1853,Z1853⟩,⟨(R u49 Z2578 49),Z7091,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4316,(R (R Z7801 u40 40) u44 44),(R u65 Z434 65)⟩,⟨Z1329,Z5448,Z1329,Z1329⟩,⟨(R Z2001 u40 40),Z6494,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2916,(R (R Z7342 u64 64) u88 88),Z2916,Z2916⟩⟩,⟨⟨Z554,(R Z4627 u103 103),Z554,Z554⟩,⟨(R Z1462 u124 124),(R Z5625 u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2232,Z6745,Z2232,Z2232⟩,⟨Z3351,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3649,(R Z7614 u44 44),(R u65 Z66 65)⟩,⟨(R u84 Z923 84),(R Z5065 u103 103),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1729,Z6014,Z1729,Z1729⟩,⟨Z2472,Z6875,Z2472,Z2472⟩⟩,⟨⟨Z267,Z3868,(R Z7726 u64 64),Z267⟩,⟨(R Z1142 u88 88),Z5228,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1870,(R (R Z6311 u16 16) u80 80),Z1870,Z1870⟩,⟨(R u113 Z2617 113),Z7168,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z477,Z4370,(R Z7823 u44 44),Z477⟩,⟨Z1356,Z5494,Z1356,Z1356⟩,⟨(R u109 Z2128 109),Z6554,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2994 u124 124) u126 126),Z7383,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4907,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1486 93),Z5666,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2281,(R (R Z6783 u16 16) u80 80),Z2281,Z2281⟩,⟨Z3437,(R (R (R Z7470 u16 16) u44 44) u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3686,(R (R Z7651 u64 64) u88 88),(R u1 Z103 1)⟩,⟨(R u84 Z971 84),(R Z5107 u103 103),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1763,(R Z6074 u44 44),Z1763,Z1763⟩,⟨(R u113 Z2509 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z292,(R (R Z4116 u62 62) u126 126),(R Z7751 u44 44),Z292⟩,⟨Z1172,Z5261,Z1172,Z1172⟩,⟨(R Z1947 u40 40),(R (R Z6343 u16 16) u80 80),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R Z2731 u125 125),Z7245,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z502,(R (R Z4461 u62 62) u126 126),Z502,Z502⟩,⟨Z1396,Z5537,Z1396,Z1396⟩,⟨Z2175,(R Z6611 u40 40),Z2175,Z2175⟩,⟨(R u60 Z3056 60),(R (R Z7413 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4935 u62 62) u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1527 93),Z5719,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2312 45),(R Z6805 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3495,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,Z7558,(R u65 Z21 65)⟩,⟨Z722,(R (R Z4989 u62 62) u126 126),Z722,Z722⟩,⟨(R u93 Z1593 93),(R (R Z5809 u62 62) u126 126),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2357 109),Z6833,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3756,(R (R Z7677 u64 64) u88 88),(R (R Z167 u8 8) u20 20)⟩,⟨(R (R u84 Z1041 84) u88 88),(R (R Z5146 u62 62) u126 126),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1828,Z6154,Z1828,Z1828⟩,⟨(R u113 Z2549 113),(R Z7060 u40 40),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u72 Z383 72),Z4206,(R (R Z7781 u44 44) u64 64),(R u72 Z383 72)⟩,⟨(R u93 Z1287 93),Z5421,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1973,Z6442,Z1973,Z1973⟩,⟨(R u127 Z2831 127),(R (R Z7301 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z536,Z4556,Z536,Z536⟩,⟨(R u60 Z1429 60),Z5598,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R Z2214 u44 44),(R Z6686 u64 64),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3318,(R (R (R Z7437 u16 16) u44 44) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3617,(R Z7597 u40 40),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5030 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5954,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u109 Z2421 109),(R Z6859 u40 40),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3829,(R Z7706 u40 40),(R u65 Z226 65)⟩,⟨Z1108,Z5211,Z1108,Z1108⟩,⟨Z1857,Z6242,Z1857,Z1857⟩,⟨(R u49 Z2589 49),(R (R Z7111 u44 44) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4324,(R Z7805 u40 40),(R u65 Z447 65)⟩,⟨Z1337,(R Z5456 u103 103),Z1337,Z1337⟩,⟨(R u72 Z2071 72),Z6514,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u113 Z2933 113),Z7350,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z558,(R (R Z4666 u62 62) u126 126),Z558,Z558⟩,⟨(R u29 Z1471 29),Z5633,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2237,Z6755,Z2237,Z2237⟩,⟨Z3370,(R (R Z7456 u16 16) u80 80),Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3654,(R Z7633 u88 88),(R u65 Z70 65)⟩,⟨Z928,(R (R Z5071 u62 62) u126 126),Z928,Z928⟩,⟨Z1736,Z6034,Z1736,Z1736⟩,⟨Z2482,(R Z6882 u64 64),Z2482,Z2482⟩⟩,⟨⟨(R u72 Z277 72),Z4070,(R Z7734 u44 44),(R u72 Z277 72)⟩,⟨Z1146,Z5236,Z1146,Z1146⟩,⟨(R u45 Z1880 45),(R (R (R Z6318 u16 16) u40 40) u80 80),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R Z7189 u16 16) u80 80),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z486,Z4378,(R (R Z7831 u44 44) u64 64),Z486⟩,⟨Z1360,(R (R Z5519 u62 62) u126 126),Z1360,Z1360⟩,⟨Z2156,(R Z6570 u40 40),Z2156,Z2156⟩,⟨(R (R Z2998 u124 124) u126 126),(R Z7391 u64 64),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z594,Z4912,Z594,Z594⟩,⟨(R u93 Z1491 93),(R (R Z5678 u62 62) u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2291 u124 124),(R (R Z6787 u16 16) u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3455,(R (R Z7474 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3708,(R Z7655 u88 88),(R u65 Z117 65)⟩,⟨Z988,Z5117,Z988,Z988⟩,⟨Z1773,Z6090,Z1773,Z1773⟩,⟨(R u113 Z2513 113),(R Z6970 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z314,Z4138,Z7760,Z314⟩,⟨Z1193,Z5271,Z1193,Z1193⟩,⟨Z1954,(R Z6354 u88 88),Z1954,Z1954⟩,⟨(R u56 Z2747 56),(R Z7266 u40 40),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z506,Z4470,Z506,Z506⟩,⟨Z1406,(R Z5551 u103 103),Z1406,Z1406⟩,⟨Z2179,(R (R Z6626 u40 40) u64 64),Z2179,Z2179⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R Z7417 u16 16) u80 80),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4957,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1532 93),(R (R (R Z5730 u62 62) u103 103) u126 126),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2317 109),(R Z6810 u40 40),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3501,(R (R Z7511 u64 64) u88 88),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3574,(R (R Z7570 u40 40) u88 88),(R u65 Z25 65)⟩,⟨(R Z747 u16 16),Z4997,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1627 u16 16),(R (R (R Z5830 u62 62) u103 103) u126 126),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2364 109),(R Z6841 u44 44),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u84 Z175 84),Z3761,(R (R Z7684 u64 64) u88 88),(R u84 Z175 84)⟩,⟨(R u29 Z1057 29),Z5158,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1845,Z6178,Z1845,Z1845⟩,⟨(R u113 Z2553 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4216,Z7788,(R (R u72 Z401 72) u80 80)⟩,⟨Z1304,Z5426,Z1304,Z1304⟩,⟨Z1990,(R Z6458 u88 88),Z1990,Z1990⟩,⟨(R u56 Z2847 56),(R Z7320 u88 88),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z543,(R (R Z4583 u62 62) u126 126),Z543,Z543⟩,⟨Z1442,Z5602,Z1442,Z1442⟩,⟨Z2220,(R Z6706 u64 64),Z2220,Z2220⟩,⟨Z3323,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3632,(R Z7604 u64 64),(R u1 Z42 1)⟩,⟨(R Z904 u20 20),Z5042,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5974,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),(R Z6863 u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩⟩,⟨⟨(R u65 Z239 65),Z3854,(R Z7710 u40 40),(R u65 Z239 65)⟩,⟨Z1117,Z5215,Z1117,Z1117⟩,⟨Z1862,Z6270,Z1862,Z1862⟩,⟨(R u113 Z2603 113),(R Z7144 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z460,Z4336,(R Z7812 u40 40),Z460⟩,⟨Z1347,(R (R Z5462 u62 62) u126 126),Z1347,Z1347⟩,⟨(R u45 Z2084 45),Z6526,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2946,(R (R Z7370 u40 40) u44 44),Z2946,Z2946⟩⟩,⟨⟨Z562,(R (R Z4687 u62 62) u126 126),Z562,Z562⟩,⟨(R u29 Z1475 29),Z5653,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2241,(R (R Z6764 u16 16) u80 80),Z2241,Z2241⟩,⟨Z3378,(R (R (R Z7462 u16 16) u40 40) u80 80),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3672,(R Z7638 u88 88),(R u1 Z89 1)⟩,⟨(R Z958 u20 20),Z5091,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1751,Z6046,Z1751,Z1751⟩,⟨(R Z2486 u80 80),(R (R Z6932 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u72 Z284 72),Z4084,(R Z7743 u40 40),(R u72 Z284 72)⟩,⟨Z1154,(R (R Z5245 u62 62) u126 126),Z1154,Z1154⟩,⟨(R u109 Z1917 109),(R (R (R Z6323 u16 16) u44 44) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2682 49),(R (R (R Z7195 u16 16) u44 44) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z492,(R (R Z4414 u62 62) u126 126),(R Z7841 u64 64),Z492⟩,⟨Z1380,Z5525,Z1380,Z1380⟩,⟨Z2161,Z6586,Z2161,Z2161⟩,⟨(R u60 Z3009 60),(R (R Z7402 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z601,Z4922,Z601,Z601⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5696 u62 62) u126 126),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2297 45),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3463,(R (R Z7479 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3716,(R (R (R Z7660 u40 40) u44 44) u88 88),(R u65 Z127 65)⟩,⟨(R u84 Z1023 84),Z5121,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1789,Z6106,Z1789,Z1789⟩,⟨(R u113 Z2517 113),(R Z6979 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z320,Z4156,(R (R Z7769 u40 40) u44 44),Z320⟩,⟨(R Z1198 u88 88),Z5278,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1961,(R Z6374 u44 44),Z1961,Z1961⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z7272 u44 44),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z510,(R (R Z4506 u62 62) u126 126),Z510,Z510⟩,⟨Z1410,(R (R (R Z5564 u62 62) u103 103) u126 126),Z1410,Z1410⟩,⟨Z2186,(R Z6642 u44 44),Z2186,Z2186⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7421 u16 16) u80 80),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4968,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1555 29),(R (R Z5741 u62 62) u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2322 109),(R Z6817 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3528,(R Z7524 u44 44),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3579,(R (R Z7577 u64 64) u88 88),(R u65 Z29 65)⟩,⟨(R Z771 u80 80),Z5006,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5879,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u45 Z2386 45),(R Z6848 u40 40),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u84 Z181 84),Z3765,Z7691,(R u84 Z181 84)⟩,⟨(R u93 Z1082 93),(R (R (R Z5170 u62 62) u103 103) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1849,Z6194,Z1849,Z1849⟩,⟨(R u113 Z2557 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),(R (R Z4247 u62 62) u126 126),(R (R Z7797 u40 40) u44 44),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1323,Z5434,Z1323,Z1323⟩,⟨Z1996,(R Z6470 u88 88),Z1996,Z1996⟩,⟨(R (R u56 (R Z2865 u40 40) 56) u64 64),(R (R Z7336 u44 44) u88 88),(R (R u56 (R Z2865 u40 40) 56) u64 64),(R (R u56 (R Z2865 u40 40) 56) u64 64)⟩⟩,⟨⟨Z547,(R (R Z4614 u62 62) u126 126),Z547,Z547⟩,⟨(R u84 Z1450 84),Z5612,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2224,Z6734,Z2224,Z2224⟩,⟨Z3333,(R (R Z7447 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3641,(R Z7609 u40 40),(R u65 Z62 65)⟩,⟨Z908,Z5059,Z908,Z908⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5994,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R (R Z6868 u44 44) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64)⟩⟩,⟨⟨Z256,Z3862,(R Z7716 u44 44),Z256⟩,⟨Z1138,Z5223,Z1138,Z1138⟩,⟨Z1866,(R (R Z6298 u16 16) u80 80),Z1866,Z1866⟩,⟨(R u113 Z2613 113),(R Z7153 u44 44),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z471,(R (R Z4361 u62 62) u126 126),(R Z7818 u44 44),Z471⟩,⟨Z1352,(R (R Z5479 u62 62) u126 126),Z1352,Z1352⟩,⟨(R u109 Z2115 109),(R Z6542 u44 44),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z2962 60),(R Z7377 u44 44),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z567,(R (R Z4703 u62 62) u126 126),Z567,Z567⟩,⟨(R u29 Z1479 29),Z5657,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2273,(R Z6778 u64 64),Z2273,Z2273⟩,⟨Z3413,(R (R (R Z7466 u16 16) u40 40) u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3680,(R (R Z7644 u40 40) u88 88),(R u1 Z99 1)⟩,⟨(R u84 Z967 84),(R (R Z5100 u62 62) u126 126),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1759,Z6062,Z1759,Z1759⟩,⟨(R u49 Z2505 49),(R (R (R Z6939 u16 16) u44 44) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u72 Z288 72),Z4095,(R (R Z7747 u40 40) u64 64),(R u72 Z288 72)⟩,⟨Z1165,Z5253,Z1165,Z1165⟩,⟨Z1941,(R (R Z6331 u16 16) u80 80),Z1941,Z1941⟩,⟨(R u113 Z2714 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z498,Z4425,(R Z7850 u64 64),Z498⟩,⟨Z1384,Z5533,Z1384,Z1384⟩,⟨Z2166,(R (R Z6602 u40 40) u44 44),Z2166,Z2166⟩,⟨(R u127 Z3043 127),(R (R Z7406 u16 16) u80 80),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R Z612 u80 80),Z4928,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1503 29),Z5712,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2303 45),(R Z6799 u44 44),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3488,(R (R Z7484 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z139,Z3722,(R (R Z7664 u40 40) u88 88),Z139⟩,⟨(R u84 Z1030 84),Z5129,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1812 u103 103),(R Z6122 u88 88),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2522,(R Z7002 u44 44),Z2522,Z2522⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4182 u62 62) u126 126),(R Z7773 u40 40),(R u72 Z329 72)⟩,⟨(R u56 Z1210 56),(R Z5286 u103 103),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1965,(R Z6402 u88 88),Z1965,Z1965⟩,⟨(R Z2785 u126 126),Z7284,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z519,Z4516,Z519,Z519⟩,⟨Z1414,(R (R Z5579 u62 62) u126 126),Z1414,Z1414⟩,⟨Z2204,Z6658,Z2204,Z2204⟩,⟨(R u127 (R Z3258 u125 125) 127),(R (R (R (R Z7426 u16 16) u40 40) u80 80) u88 88),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨(R Z694 u16 16),Z4973,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1567 29),(R (R Z5772 u62 62) u126 126),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2329,(R (R Z6821 u40 40) u88 88),Z2329,Z2329⟩,⟨Z3536,(R Z7530 u64 64),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3546,(R Z7547 u44 44),(R u1 Z18 1)⟩,⟨(R Z719 u80 80),(R Z4983 u103 103),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1590 93),(R (R (R Z5794 u62 62) u103 103) u126 126),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2336 45),(R (R Z6828 u64 64) u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3738,(R (R Z7669 u44 44) u88 88),(R (R Z164 u8 8) u20 20)⟩,⟨(R (R u84 Z1038 84) u88 88),(R Z5140 u103 103),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1818,(R Z6142 u44 44),Z1818,Z1818⟩,⟨(R u49 Z2530 49),Z7022,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z343,Z4196,(R Z7778 u44 44),Z343⟩,⟨(R u29 Z1267 29),(R (R Z5305 u62 62) u126 126),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1970,Z6426,Z1970,Z1970⟩,⟨(R u56 Z2793 56),(R (R Z7298 u16 16) u80 80),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z529,(R (R Z4546 u62 62) u126 126),Z529,Z529⟩,⟨(R u60 Z1423 60),Z5592,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R Z2211 u44 44),Z6678,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3300 127),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨Z35,Z3614,Z7592,Z35⟩,⟨(R u49 (R u1 Z840 1) 49),Z5022,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1654 u88 88),Z5935,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z6856 u40 40) u44 44),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R u1 Z195 1),Z3826,Z7699,(R u1 Z195 1)⟩,⟨Z1096,Z5208,Z1096,Z1096⟩,⟨Z1854,Z6218,Z1854,Z1854⟩,⟨(R u49 Z2579 49),(R Z7094 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4317,(R (R (R Z7802 u40 40) u44 44) u64 64),(R u65 Z440 65)⟩,⟨Z1330,Z5449,Z1330,Z1330⟩,⟨(R Z2002 u40 40),Z6498,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2921 113),(R Z7345 u40 40),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z555,(R (R (R Z4642 u62 62) u103 103) u126 126),Z555,Z555⟩,⟨(R u29 Z1468 29),(R Z5626 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2234,(R (R Z6749 u16 16) u80 80),Z2234,Z2234⟩,⟨Z3352,(R (R (R Z7453 u16 16) u40 40) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3651,Z7624,(R u65 Z67 65)⟩,⟨(R u84 Z924 84),Z5066,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1730,Z6022,Z1730,Z1730⟩,⟨Z2473,(R Z6877 u64 64),Z2473,Z2473⟩⟩,⟨⟨(R Z270 u8 8),Z3875,(R Z7729 u64 64),(R Z270 u8 8)⟩,⟨(R Z1143 u88 88),Z5229,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1871,(R (R Z6314 u16 16) u80 80),Z1871,Z1871⟩,⟨Z2628,(R Z7169 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z478,Z4372,(R (R Z7826 u44 44) u64 64),Z478⟩,⟨Z1357,(R (R Z5497 u62 62) u126 126),Z1357,Z1357⟩,⟨Z2133,Z6558,Z2133,Z2133⟩,⟨(R (R Z2995 u124 124) u126 126),(R Z7387 u64 64),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R Z589 u44 44),Z4908,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u93 Z1487 93),Z5667,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2283,(R (R Z6784 u16 16) u80 80),Z2283,Z2283⟩,⟨Z3451,(R (R (R Z7471 u16 16) u44 44) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3688,(R (R Z7652 u40 40) u88 88),(R u1 Z104 1)⟩,⟨(R u84 Z972 84),Z5109,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1765,Z6078,Z1765,Z1765⟩,⟨(R u113 Z2510 113),Z6956,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z293,Z4124,(R (R Z7753 u44 44) u64 64),Z293⟩,⟨Z1186,Z5262,Z1186,Z1186⟩,⟨(R Z1948 u40 40),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2734,(R Z7257 u40 40),Z2734,Z2734⟩⟩,⟨⟨Z503,(R (R Z4462 u62 62) u126 126),Z503,Z503⟩,⟨Z1400,(R (R Z5540 u62 62) u126 126),Z1400,Z1400⟩,⟨Z2176,(R Z6614 u40 40),Z2176,Z2176⟩,⟨(R u60 Z3061 60),(R (R Z7414 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z617 u80 80),Z4952,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1528 93),(R (R Z5723 u62 62) u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2313 109),(R Z6806 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3496,(R Z7500 u64 64),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3569,(R Z7563 u64 64),(R u65 Z22 65)⟩,⟨Z724,Z4991,Z724,Z724⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5817 u103 103),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u109 Z2359 109),Z6836,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u72 Z172 72),Z3758,(R Z7678 u88 88),(R u72 Z172 72)⟩,⟨Z1042,Z5150,Z1042,Z1042⟩,⟨Z1834,Z6162,Z1834,Z1834⟩,⟨(R u113 Z2550 113),Z7064,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u72 Z386 72),Z4208,Z7782,(R u72 Z386 72)⟩,⟨(R u93 Z1292 93),Z5422,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1974,(R Z6446 u64 64),Z1974,Z1974⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7302 u16 16) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z539,(R Z4559 u103 103),Z539,Z539⟩,⟨(R u60 Z1432 60),Z5599,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2217,Z6690,Z2217,Z2217⟩,⟨Z3319,(R (R Z7439 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3618,(R Z7598 u44 44),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5034 u62 62) u103 103) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5958,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R Z6860 u40 40),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3830,(R Z7707 u40 40),(R u65 Z227 65)⟩,⟨Z1111,Z5212,Z1111,Z1111⟩,⟨Z1858,Z6254,Z1858,Z1858⟩,⟨(R u49 Z2590 49),(R (R Z7117 u64 64) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z452 65),Z4326,(R Z7808 u40 40),(R u65 Z452 65)⟩,⟨Z1342,Z5457,Z1342,Z1342⟩,⟨(R u72 Z2074 72),Z6515,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u113 Z2934 113),(R Z7362 u40 40),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z559,(R (R Z4667 u62 62) u126 126),Z559,Z559⟩,⟨(R u29 Z1472 29),(R (R Z5636 u62 62) u126 126),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2238,(R Z6756 u40 40),Z2238,Z2238⟩,⟨Z3372,(R (R Z7459 u16 16) u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3656,(R Z7634 u88 88),(R u65 Z71 65)⟩,⟨Z934,Z5088,Z934,Z934⟩,⟨Z1737,Z6038,Z1737,Z1737⟩,⟨(R Z2483 u80 80),Z6898,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z281,Z4074,(R Z7740 u64 64),Z281⟩,⟨(R Z1147 u88 88),Z5238,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u45 Z1886 45),(R (R (R Z6319 u16 16) u40 40) u80 80),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u84 Z2664 84),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z488,Z4384,(R (R Z7832 u44 44) u64 64),Z488⟩,⟨Z1368,Z5521,Z1368,Z1368⟩,⟨(R Z2158 u44 44),(R Z6574 u44 44),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2999,(R (R Z7398 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z595,Z4915,Z595,Z595⟩,⟨(R u93 Z1493 93),(R (R (R Z5685 u62 62) u103 103) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2292 u124 124),(R (R Z6788 u16 16) u80 80),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3458,(R (R Z7475 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3710,(R Z7656 u88 88),(R u65 Z118 65)⟩,⟨(R u84 Z1017 84),Z5118,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1782,Z6094,Z1782,Z1782⟩,⟨(R u113 Z2514 113),(R Z6973 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z315,Z4140,(R Z7762 u64 64),Z315⟩,⟨(R Z1195 u88 88),Z5272,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1956,Z6358,Z1956,Z1956⟩,⟨(R u56 Z2750 56),(R Z7267 u40 40),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z507,Z4471,Z507,Z507⟩,⟨Z1407,Z5553,Z1407,Z1407⟩,⟨Z2183,(R Z6630 u44 44),Z2183,Z2183⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R Z7418 u16 16) u80 80),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4958 u103 103),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1534 93),Z5732,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2318 109),(R Z6811 u44 44),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3505,Z7512,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3575,(R (R Z7571 u44 44) u88 88),(R u65 Z26 65)⟩,⟨(R Z748 u16 16),(R (R Z5000 u62 62) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1628 u64 64),(R (R Z5841 u62 62) u126 126),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R Z2381 u126 126),Z6843,(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨(R u72 Z178 72),Z3762,(R Z7685 u88 88),(R u72 Z178 72)⟩,⟨(R u93 Z1070 93),Z5159,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1846,Z6182,Z1846,Z1846⟩,⟨(R u113 Z2554 113),(R (R (R Z7074 u16 16) u40 40) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z4224 u103 103),(R Z7790 u64 64),(R (R u72 Z402 72) u88 88)⟩,⟨Z1307,(R (R Z5429 u62 62) u126 126),Z1307,Z1307⟩,⟨Z1993,(R (R Z6462 u40 40) u88 88),Z1993,Z1993⟩,⟨(R u56 Z2853 56),Z7323,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z544,(R (R Z4584 u62 62) u126 126),Z544,Z544⟩,⟨(R u84 Z1444 84),Z5603,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2221,(R Z6723 u40 40),Z2221,Z2221⟩,⟨Z3325,(R (R Z7444 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3633,(R (R Z7605 u40 40) u44 44),(R u1 Z43 1)⟩,⟨(R Z905 u20 20),(R (R Z5045 u62 62) u126 126),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5978,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z6864 u44 44),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z244,Z3859,(R Z7712 u44 44),Z244⟩,⟨Z1119,Z5216,Z1119,Z1119⟩,⟨Z1863,Z6278,Z1863,Z1863⟩,⟨(R u113 Z2604 113),(R (R Z7145 u40 40) u44 44),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z465,(R Z4338 u103 103),(R Z7813 u40 40),Z465⟩,⟨Z1348,Z5464,Z1348,Z1348⟩,⟨(R u45 Z2089 45),(R Z6530 u64 64),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u60 Z2949 60),(R Z7371 u40 40),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z563,(R (R Z4688 u62 62) u126 126),Z563,Z563⟩,⟨(R u29 Z1476 29),Z5654,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2269,Z6766,Z2269,Z2269⟩,⟨Z3382,(R (R (R Z7463 u16 16) u40 40) u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3675,(R Z7641 u88 88),(R u1 Z90 1)⟩,⟨(R Z959 u20 20),Z5093,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1753,Z6050,Z1753,Z1753⟩,⟨(R Z2487 u80 80),(R (R (R Z6934 u16 16) u80 80) u88 88),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R u72 Z285 72),Z4088,(R Z7744 u40 40),(R u72 Z285 72)⟩,⟨Z1155,Z5247,Z1155,Z1155⟩,⟨(R Z1920 u103 103),(R (R Z6326 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2705,(R (R Z7196 u16 16) u80 80),Z2705,Z2705⟩⟩,⟨⟨Z495,(R (R Z4415 u62 62) u126 126),Z7843,Z495⟩,⟨Z1381,Z5526,Z1381,Z1381⟩,⟨(R Z2162 u44 44),Z6590,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3037 127),(R (R (R Z7403 u16 16) u40 40) u80 80),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z605,Z4924,Z605,Z605⟩,⟨Z1500,(R (R Z5700 u62 62) u126 126),Z1500,Z1500⟩,⟨(R u45 Z2298 45),Z6793,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3464,(R (R Z7480 u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3718,(R (R Z7661 u40 40) u88 88),(R u65 Z128 65)⟩,⟨(R u84 Z1024 84),Z5122,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1799,(R (R Z6110 u16 16) u80 80),Z1799,Z1799⟩,⟨(R u113 Z2518 113),(R (R Z6981 u64 64) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4160 u103 103),(R Z7770 u40 40),(R Z321 u8 8)⟩,⟨(R Z1199 u88 88),Z5279,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1962,Z6378,Z1962,Z1962⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7275 u44 44),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z511,(R (R Z4507 u62 62) u126 126),Z511,Z511⟩,⟨Z1411,Z5566,Z1411,Z1411⟩,⟨Z2187,(R Z6646 u44 44),Z2187,Z2187⟩,⟨(R u127 Z3242 127),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4969,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1556 29),(R (R Z5745 u62 62) u126 126),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2324 109),(R Z6818 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3531,Z7527,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3589,(R Z7580 u40 40),(R u65 Z30 65)⟩,⟨(R Z772 u80 80),(R (R Z5010 u62 62) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5899,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u45 Z2393 45),(R Z6849 u44 44),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u84 (R u72 Z184 72) 84),Z3773,Z7693,(R u84 (R u72 Z184 72) 84)⟩,⟨(R u93 Z1083 93),Z5173,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1850,Z6198,Z1850,Z1850⟩,⟨(R u113 Z2558 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z406,(R (R Z4248 u62 62) u126 126),(R (R Z7798 u40 40) u44 44),Z406⟩,⟨Z1325,Z5436,Z1325,Z1325⟩,⟨(R Z1998 u40 40),(R Z6474 u88 88),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R (R u56 (R Z2866 u40 40) 56) u64 64),(R Z7338 u88 88),(R (R u56 (R Z2866 u40 40) 56) u64 64),(R (R u56 (R Z2866 u40 40) 56) u64 64)⟩⟩,⟨⟨Z548,(R (R Z4615 u62 62) u126 126),Z548,Z548⟩,⟨Z1451,(R (R Z5615 u62 62) u126 126),Z1451,Z1451⟩,⟨Z2225,Z6735,Z2225,Z2225⟩,⟨Z3335,(R (R Z7448 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3642,(R Z7610 u40 40),(R u65 Z63 65)⟩,⟨(R u84 Z920 84),Z5060,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1712,(R Z5998 u40 40),Z1712,Z1712⟩,⟨Z2466,Z6869,Z2466,Z2466⟩⟩,⟨⟨Z257,Z3863,(R (R Z7717 u44 44) u64 64),Z257⟩,⟨Z1139,Z5224,Z1139,Z1139⟩,⟨Z1867,(R (R (R Z6302 u16 16) u80 80) u88 88),Z1867,Z1867⟩,⟨(R u113 Z2614 113),(R Z7154 u44 44),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z472,(R (R Z4362 u62 62) u126 126),(R Z7819 u44 44),Z472⟩,⟨Z1353,(R Z5483 u103 103),Z1353,Z1353⟩,⟨(R u109 Z2116 109),(R Z6543 u44 44),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2982,(R Z7378 u44 44),Z2982,Z2982⟩⟩,⟨⟨Z568,(R (R Z4704 u62 62) u126 126),Z568,Z568⟩,⟨(R u29 Z1483 29),Z5658,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2275,(R (R Z6779 u16 16) u80 80),Z2275,Z2275⟩,⟨Z3417,(R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3682,(R (R Z7645 u44 44) u88 88),(R u1 Z100 1)⟩,⟨(R u84 Z968 84),Z5103,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1760,Z6066,Z1760,Z1760⟩,⟨(R u113 Z2506 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4113 u62 62) u126 126),(R Z7748 u44 44),(R u72 Z289 72)⟩,⟨Z1167,(R (R Z5256 u62 62) u126 126),Z1167,Z1167⟩,⟨Z1943,(R (R Z6334 u16 16) u80 80),Z1943,Z1943⟩,⟨(R u113 Z2719 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z499,Z4426,Z499,Z499⟩,⟨Z1385,(R Z5534 u103 103),Z1385,Z1385⟩,⟨Z2170,(R (R Z6603 u40 40) u44 44),Z2170,Z2170⟩,⟨(R u127 Z3044 127),(R (R Z7409 u16 16) u80 80),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4929 u103 103),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1505 29),(R (R Z5715 u62 62) u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2304 45),Z6801,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3489,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z141,Z3724,(R (R Z7665 u40 40) u88 88),Z141⟩,⟨(R u84 Z1031 84),Z5132,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1813 u103 103),Z6126,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2525 49),Z7006,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z4183 u62 62) u126 126),(R Z7774 u40 40),(R u72 Z331 72)⟩,⟨(R u56 Z1216 56),(R (R (R Z5290 u62 62) u103 103) u126 126),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1966,Z6410,Z1966,Z1966⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z7286 u64 64),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z522,Z4517,Z522,Z522⟩,⟨Z1416,Z5587,Z1416,Z1416⟩,⟨Z2205,Z6662,Z2205,Z2205⟩,⟨(R u127 (R Z3259 u125 125) 127),(R (R (R (R Z7427 u16 16) u44 44) u80 80) u88 88),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4977 u62 62) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1580 93),Z5774,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2330 45),(R (R Z6822 u44 44) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3538,(R Z7532 u44 44),Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3547,(R (R Z7551 u44 44) u64 64),(R u65 Z19 65)⟩,⟨(R Z720 u80 80),Z4985,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1591 93),(R (R Z5800 u62 62) u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2338 45),Z6829,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z165 u20 20),Z3739,(R (R Z7671 u44 44) u88 88),(R Z165 u20 20)⟩,⟨(R u84 Z1039 84),Z5141,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1821,Z6146,Z1821,Z1821⟩,⟨(R u49 Z2531 49),(R Z7026 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z352 u103 103),Z4200,(R Z7779 u44 44),(R Z352 u103 103)⟩,⟨(R u93 Z1281 93),Z5418,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1971,Z6430,Z1971,Z1971⟩,⟨(R u56 Z2797 56),(R (R (R Z7299 u16 16) u40 40) u80 80),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z530,(R (R Z4547 u62 62) u126 126),Z530,Z530⟩,⟨Z1425,Z5593,Z1425,Z1425⟩,⟨(R Z2212 u44 44),Z6679,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3615,Z7593,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5023,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5939,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u109 Z2412 109),(R Z6857 u40 40),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z218,Z3827,(R Z7704 u64 64),Z218⟩,⟨Z1098,Z5209,Z1098,Z1098⟩,⟨Z1855,(R (R Z6234 u16 16) u80 80),Z1855,Z1855⟩,⟨(R u49 Z2587 49),(R Z7100 u44 44),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4318,(R Z7803 u40 40),(R u65 Z441 65)⟩,⟨Z1335,(R (R Z5452 u62 62) u126 126),Z1335,Z1335⟩,⟨Z2067,(R Z6502 u40 40),Z2067,Z2067⟩,⟨(R u113 Z2927 113),(R Z7346 u44 44),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z556,(R (R (R Z4643 u62 62) u103 103) u126 126),Z556,Z556⟩,⟨(R u29 Z1469 29),(R (R (R Z5630 u62 62) u103 103) u126 126),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2235,Z6750,Z2235,Z2235⟩,⟨Z3357,(R (R (R Z7454 u16 16) u44 44) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3652,(R Z7626 u64 64),(R u65 Z68 65)⟩,⟨Z926,Z5067,Z926,Z926⟩,⟨Z1734,(R Z6026 u64 64),Z1734,Z1734⟩,⟨Z2475,Z6878,Z2475,Z2475⟩⟩,⟨⟨(R u72 Z275 72),Z3881,(R Z7731 u64 64),(R u72 Z275 72)⟩,⟨(R Z1144 u88 88),(R (R Z5233 u62 62) u126 126),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 Z1873 45),(R (R Z6315 u16 16) u80 80),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u60 (R u56 Z2633 56) 60),Z7183,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z480,Z4374,(R (R Z7829 u44 44) u64 64),Z480⟩,⟨Z1358,(R (R Z5501 u62 62) u126 126),Z1358,Z1358⟩,⟨Z2136,Z6562,Z2136,Z2136⟩,⟨(R Z2996 u124 124),Z7388,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4909,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u93 Z1489 93),(R (R Z5670 u62 62) u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2286,(R (R (R Z6785 u16 16) u40 40) u80 80),Z2286,Z2286⟩,⟨Z3452,(R (R (R Z7472 u16 16) u44 44) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3706,(R (R Z7653 u44 44) u88 88),(R u65 Z115 65)⟩,⟨Z979,(R (R Z5113 u62 62) u126 126),Z979,Z979⟩,⟨Z1770,Z6082,Z1770,Z1770⟩,⟨(R u113 Z2511 113),(R Z6958 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z298,Z4132,Z7754,Z298⟩,⟨Z1187,Z5263,Z1187,Z1187⟩,⟨(R Z1950 u40 40),(R (R (R Z6347 u16 16) u64 64) u80 80),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u56 Z2737 56),(R Z7258 u44 44),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z504,(R (R Z4463 u62 62) u126 126),Z504,Z504⟩,⟨Z1402,Z5542,Z1402,Z1402⟩,⟨Z2177,(R Z6618 u40 40),Z2177,Z2177⟩,⟨(R u60 Z3067 60),(R (R (R Z7415 u16 16) u40 40) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z618,Z4955,Z618,Z618⟩,⟨(R u93 Z1529 93),(R Z5725 u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2314 109),Z6807,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3498,(R Z7503 u88 88),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3570,(R Z7565 u64 64),(R u65 Z23 65)⟩,⟨(R Z745 u16 16),Z4993,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R (R Z5821 u62 62) u103 103) u126 126),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u109 Z2360 109),(R Z6838 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u84 (R u72 Z173 72) 84),Z3759,(R Z7679 u88 88),(R u84 (R u72 Z173 72) 84)⟩,⟨(R u29 Z1044 29),(R (R Z5155 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z6166 u64 64),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u113 Z2551 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u72 Z392 72),Z4211,(R Z7786 u64 64),(R u72 Z392 72)⟩,⟨(R u93 Z1293 93),(R Z5423 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1975,(R Z6450 u88 88),Z1975,Z1975⟩,⟨(R u56 Z2841 56),(R (R Z7305 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z541,Z4564,Z541,Z541⟩,⟨Z1440,(R Z5600 u103 103),Z1440,Z1440⟩,⟨Z2218,Z6694,Z2218,Z2218⟩,⟨Z3320,(R (R Z7441 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3619,Z7600,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5037,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5966,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2435,(R Z6861 u40 40),Z2435,Z2435⟩⟩,⟨⟨(R u65 Z232 65),Z3831,(R Z7708 u40 40),(R u65 Z232 65)⟩,⟨Z1114,Z5213,Z1114,Z1114⟩,⟨Z1860,Z6258,Z1860,Z1860⟩,⟨(R u49 Z2591 49),(R Z7120 u40 40),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z455,Z4332,(R Z7809 u40 40),Z455⟩,⟨Z1345,Z5458,Z1345,Z1345⟩,⟨(R (R Z2077 u103 103) u120 120),Z6518,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u113 Z2939 113),Z7365,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z560,(R (R Z4668 u62 62) u126 126),Z560,Z560⟩,⟨(R u29 Z1473 29),(R (R Z5641 u62 62) u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2239,Z6759,Z2239,Z2239⟩,⟨Z3373,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z87,Z3660,(R (R Z7635 u40 40) u88 88),Z87⟩,⟨Z936,Z5089,Z936,Z936⟩,⟨Z1749,(R (R Z6042 u16 16) u80 80),Z1749,Z1749⟩,⟨(R Z2484 u80 80),(R Z6900 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z282,Z4078,(R (R Z7741 u40 40) u44 44),Z282⟩,⟨Z1148,(R Z5239 u103 103),Z1148,Z1148⟩,⟨(R u109 Z1905 109),(R (R (R Z6321 u16 16) u44 44) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u84 Z2670 84),(R (R Z7193 u16 16) u80 80),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z489,Z4388,(R Z7836 u64 64),Z489⟩,⟨Z1369,Z5523,Z1369,Z1369⟩,⟨(R Z2159 u44 44),Z6578,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u60 Z3003 60),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z599,Z4916,Z599,Z599⟩,⟨(R u93 Z1494 93),(R (R Z5691 u62 62) u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2293 u124 124),(R (R Z6790 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3460,(R (R Z7477 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3713,(R Z7657 u88 88),(R u65 Z125 65)⟩,⟨(R u84 Z1018 84),(R Z5119 u103 103),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1783,(R Z6098 u64 64),Z1783,Z1783⟩,⟨(R u113 Z2515 113),(R (R Z6974 u40 40) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z317,Z4144,(R Z7765 u64 64),Z317⟩,⟨(R Z1196 u88 88),(R (R Z5275 u62 62) u126 126),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1957,Z6362,Z1957,Z1957⟩,⟨Z2770,(R Z7269 u40 40),Z2770,Z2770⟩⟩,⟨⟨Z508,(R Z4484 u103 103),Z508,Z508⟩,⟨Z1408,(R (R Z5557 u62 62) u126 126),Z1408,Z1408⟩,⟨Z2184,(R Z6631 u44 44),Z2184,Z2184⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R Z7419 u16 16) u80 80),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4960,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R Z1552 u126 126),(R (R Z5736 u62 62) u126 126),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2319 109),Z6813,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3506,Z7513,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3577,(R Z7575 u88 88),(R u65 Z27 65)⟩,⟨Z750,Z5003,Z750,Z750⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5845 u62 62) u126 126),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2383 45),Z6844,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u84 (R u72 Z179 72) 84),Z3763,(R (R Z7686 u64 64) u88 88),(R u84 (R u72 Z179 72) 84)⟩,⟨(R u93 Z1076 93),(R (R Z5163 u62 62) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1847,(R Z6186 u88 88),Z1847,Z1847⟩,⟨(R u113 Z2555 113),(R (R (R Z7075 u16 16) u44 44) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4227,(R Z7793 u64 64),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1321,Z5431,Z1321,Z1321⟩,⟨Z1994,(R (R Z6463 u40 40) u88 88),Z1994,Z1994⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),(R Z7332 u88 88),(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩,⟨⟨Z545,Z4595,Z545,Z545⟩,⟨Z1445,(R (R Z5606 u62 62) u126 126),Z1445,Z1445⟩,⟨Z2222,Z6726,Z2222,Z2222⟩,⟨Z3327,(R (R (R Z7445 u16 16) u40 40) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3635,(R Z7607 u40 40),(R u1 Z44 1)⟩,⟨(R Z906 u20 20),(R (R Z5049 u62 62) u126 126),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5982 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z6865 u44 44),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z247,Z3860,(R Z7713 u44 44),Z247⟩,⟨Z1128,Z5217,Z1128,Z1128⟩,⟨Z1864,(R (R Z6294 u16 16) u80 80),Z1864,Z1864⟩,⟨(R u113 Z2605 113),(R Z7147 u40 40),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z466,(R Z4340 u103 103),(R (R Z7814 u40 40) u64 64),Z466⟩,⟨Z1349,(R (R Z5471 u62 62) u126 126),Z1349,Z1349⟩,⟨Z2107,Z6534,Z2107,Z2107⟩,⟨(R u60 Z2950 60),(R Z7374 u40 40),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z564,(R (R Z4701 u62 62) u126 126),Z564,Z564⟩,⟨(R u29 Z1477 29),(R Z5655 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2270,Z6770,Z2270,Z2270⟩,⟨Z3385,(R (R (R Z7464 u16 16) u40 40) u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3677,(R (R Z7642 u64 64) u88 88),(R u1 Z91 1)⟩,⟨(R Z960 u20 20),(R Z5094 u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1755,(R Z6054 u88 88),Z1755,Z1755⟩,⟨(R u49 Z2490 49),(R (R Z6937 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u72 Z286 72),(R Z4091 u103 103),(R Z7745 u40 40),(R u72 Z286 72)⟩,⟨Z1158,Z5248,Z1158,Z1158⟩,⟨Z1924,(R (R Z6327 u16 16) u80 80),Z1924,Z1924⟩,⟨(R u113 Z2708 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z496,(R (R Z4416 u62 62) u126 126),(R Z7845 u64 64),Z496⟩,⟨Z1382,(R (R Z5530 u62 62) u126 126),Z1382,Z1382⟩,⟨Z2164,Z6594,Z2164,Z2164⟩,⟨(R u127 Z3038 127),(R (R (R Z7404 u16 16) u44 44) u80 80),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z606,Z4925,Z606,Z606⟩,⟨(R u29 Z1501 29),Z5708,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2299 45),Z6795,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3465,(R (R Z7481 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3719,(R (R Z7662 u40 40) u88 88),(R u65 Z129 65)⟩,⟨(R u84 Z1025 84),(R (R Z5125 u62 62) u126 126),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1800,Z6114,Z1800,Z1800⟩,⟨(R u113 Z2519 113),Z6986,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z323 u8 8),Z4162,(R Z7771 u40 40),(R Z323 u8 8)⟩,⟨Z1203,(R (R Z5283 u62 62) u126 126),Z1203,Z1203⟩,⟨Z1963,Z6382,Z1963,Z1963⟩,⟨(R Z2783 u120 120),Z7280,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z512,(R (R Z4508 u62 62) u126 126),Z512,Z512⟩,⟨Z1412,(R (R Z5570 u62 62) u126 126),Z1412,Z1412⟩,⟨Z2188,(R (R Z6651 u44 44) u64 64),Z2188,Z2188⟩,⟨(R u127 Z3245 127),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4971 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1564 29),(R (R Z5759 u62 62) u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2326 109),(R Z6819 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3533,Z7528,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3591,(R Z7587 u64 64),(R u65 Z31 65)⟩,⟨(R Z773 u80 80),(R Z5013 u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1639,Z5903,Z1639,Z1639⟩,⟨(R u45 Z2395 45),Z6851,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u72 Z185 72),Z3774,(R Z7696 u64 64),(R u72 Z185 72)⟩,⟨(R u93 Z1088 93),(R (R Z5176 u62 62) u126 126),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1851,(R Z6202 u40 40),Z1851,Z1851⟩,⟨Z2575,(R (R Z7080 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u1 Z408 1),Z4313,(R (R Z7799 u40 40) u44 44),(R u1 Z408 1)⟩,⟨Z1327,(R (R Z5441 u62 62) u126 126),Z1327,Z1327⟩,⟨(R Z1999 u40 40),(R Z6478 u88 88),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u49 Z2895 49),(R Z7340 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z550,(R (R Z4616 u62 62) u126 126),Z550,Z550⟩,⟨(R u84 Z1453 84),Z5618,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2229,(R Z6741 u44 44),Z2229,Z2229⟩,⟨Z3339,(R (R Z7449 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3644,(R (R Z7611 u40 40) u64 64),(R u65 Z64 65)⟩,⟨(R u84 Z921 84),Z5062,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1723,(R Z6002 u44 44),Z1723,Z1723⟩,⟨Z2467,(R Z6873 u64 64),Z2467,Z2467⟩⟩,⟨⟨Z264,Z3864,Z7718,Z264⟩,⟨Z1140,Z5226,Z1140,Z1140⟩,⟨Z1868,(R (R Z6306 u16 16) u80 80),Z1868,Z1868⟩,⟨(R u113 Z2615 113),(R Z7162 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z475,(R (R Z4363 u62 62) u126 126),(R Z7820 u44 44),Z475⟩,⟨Z1354,(R (R (R Z5486 u62 62) u103 103) u126 126),Z1354,Z1354⟩,⟨(R u109 Z2121 109),Z6546,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2992,(R Z7379 u44 44),Z2992,Z2992⟩⟩,⟨⟨Z573,Z4904,Z573,Z573⟩,⟨(R u93 Z1484 93),(R (R Z5661 u62 62) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2277,(R (R Z6780 u16 16) u80 80),Z2277,Z2277⟩,⟨Z3422,(R (R (R Z7468 u16 16) u44 44) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3683,(R Z7646 u88 88),(R u1 Z101 1)⟩,⟨(R u84 Z969 84),Z5104,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1761,(R Z6070 u40 40),Z1761,Z1761⟩,⟨(R u113 Z2507 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z290,(R (R Z4114 u62 62) u126 126),(R Z7749 u44 44),Z290⟩,⟨Z1169,Z5259,Z1169,Z1169⟩,⟨(R Z1945 u40 40),(R (R Z6341 u16 16) u80 80),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2720 113),Z7210,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z500,Z4432,Z500,Z500⟩,⟨Z1389,Z5535,Z1389,Z1389⟩,⟨Z2173,(R Z6606 u40 40),Z2173,Z2173⟩,⟨(R Z3049 u124 124),(R (R (R Z7410 u16 16) u64 64) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z614 u80 80),Z4931,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1506 29),(R Z5717 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2306 45),Z6802,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3491,(R (R Z7486 u16 16) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z150,Z3733,(R (R (R Z7666 u40 40) u64 64) u88 88),Z150⟩,⟨(R u84 Z1035 84),(R (R Z5136 u62 62) u126 126),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1814 u103 103),Z6130,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2526 49),(R Z7008 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z4184 u62 62) u126 126),(R (R Z7775 u40 40) u64 64),(R u72 Z332 72)⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R Z5296 u62 62) u126 126),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z1967,Z6414,Z1967,Z1967⟩,⟨Z2787,(R Z7291 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z524,(R Z4523 u103 103),Z524,Z524⟩,⟨(R u60 Z1417 60),Z5588,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2207,Z6666,Z2207,Z2207⟩,⟨(R u127 (R Z3260 u125 125) 127),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨Z696,Z4979,Z696,Z696⟩,⟨(R u93 Z1581 93),(R (R Z5777 u62 62) u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2331 45),(R Z6823 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3540,Z7534,Z3540,Z3540⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37239 ok37239)
