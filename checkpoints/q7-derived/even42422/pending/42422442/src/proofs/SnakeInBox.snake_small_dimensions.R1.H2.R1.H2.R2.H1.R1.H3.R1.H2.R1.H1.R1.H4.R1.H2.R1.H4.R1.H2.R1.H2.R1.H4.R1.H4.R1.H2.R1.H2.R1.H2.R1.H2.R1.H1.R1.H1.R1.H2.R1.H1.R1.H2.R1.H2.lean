import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s20859 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 786448) (lf 57349) (lf 57349)) (node (lf 127004935774343) (lf 1015884) (lf 127004935774343) (lf 127004935774343)) (node (lf 12027736542807803314182) (lf 127552744914956) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 3359007)) (node (node (lf 79791760605864921497911300) (lf 117658213859356) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8707709974640019669132) (lf 1130485979371716622) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1810587) (lf 15973679214) (lf 1810587) (lf 1810587)) (lf 3539297)) (node (node (lf 46732801187861) (lf 783718702461075496) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424767508519) (lf 15570526312) (lf 65424767508519) (lf 65424767508519)) (lf 16443547813) (lf 10940039198)) (node (node (lf 972878684850667656) (lf 95663954657326) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 2056383) (lf 140750642962500) (lf 2056383) (lf 2056383)) (lf 2007157) (lf 756688302966505488))) (node (node (node (lf 1089541) (lf 98966247473176) (lf 1089541) (lf 1089541)) (node (lf 31338833174537) (lf 10402988040) (lf 31338833174537) (lf 31338833174537)) (node (lf 12249052438445024641036) (lf 140751985033230) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 3457325)) (node (node (lf 11476787339) (lf 7895981169550786134046) (lf 11476787339) (lf 11476787339)) (node (lf 3154485289) (lf 1130534357884059662) (lf 3154485289) (lf 3154485289)) (node (lf 8389369941) (lf 17181884534) (lf 8389369941) (lf 8389369941)) (lf 3342703)) (node (node (lf 1237015) (lf 92367298920488) (lf 1237015) (lf 1237015)) (node (lf 135801968320663) (lf 1130512369127571492) (lf 135801968320663) (lf 135801968320663)) (lf 15638257831) (lf 94568939356204)) (node (node (lf 10551816850382935736334) (lf 864790090139303988) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4094009373) (lf 138005085618292) (lf 4094009373) (lf 4094009373)) (lf 135805928128694) (lf 864777994168942608))) (node (node (node (lf 11074117765) (lf 6346436651858344083484) (lf 11074117765) (lf 11074117765)) (node (lf 101716168335497) (lf 1130533257969762312) (lf 101716168335497) (lf 101716168335497)) (node (lf 1761367) (lf 134151425392676) (lf 1761367) (lf 1761367)) (lf 3522875)) (node (node (lf 94568470126724) (lf 864777994706092062) (lf 94568470126724) (lf 94568470126724)) (node (lf 12148170899) (lf 1071941933398343700) (lf 12148170899) (lf 12148170899)) (node (lf 23623114846) (lf 1108004266729979942) (lf 23623114846) (lf 23623114846)) (lf 3383707)) (node (node (lf 100615985488019) (lf 819749695282135084) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362543157) (lf 1062940781927301158) (lf 4362543157) (lf 4362543157)) (lf 1941613) (lf 107214464090164)) (node (node (lf 1351717) (lf 864791190456238134) (lf 1351717) (lf 1351717)) (node (lf 12953575607) (lf 140754334679156) (lf 12953575607) (lf 12953575607)) (lf 2105536) (lf 819749693805658128))) (node (node (node (lf 9597689991) (lf 7896017197248293535772) (lf 9597689991) (lf 9597689991)) (node (lf 15772000427) (lf 1130504670935449612) (lf 15772000427) (lf 15772000427)) (node (lf 9076798001593970114710) (lf 130854232637496) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293511)) (node (node (lf 1140973581) (lf 10604216350) (lf 1140973581) (lf 1140973581)) (node (lf 101716973740181) (lf 1071941933532561430) (lf 101716973740181) (lf 101716973740181)) (node (lf 1990819) (lf 9076897093423981297774) (lf 1990819) (lf 1990819)) (lf 13087473688)) (node (node (lf 10330428896601853558792) (lf 11543740460) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 864792845495992472) (lf 1130534360702631992) (lf 864792845495992472) (lf 864792845495992472)) (lf 16040960233) (lf 13087014996)) (node (node (lf 8412526040113757855906) (lf 963875879145603136) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 565315) (lf 9002749773083725561864) (lf 565315) (lf 565315)) (lf 3195149) (lf 100061195714576)))) (node (node (node (node (lf 1204357) (lf 85772107743256) (lf 1204357) (lf 1204357)) (node (lf 6715398561535624495238) (lf 786516) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14430036103) (lf 17181016076) (lf 14430036103) (lf 14430036103)) (lf 3178789)) (node (node (lf 92919001325703) (lf 6420223629252828135454) (lf 92919001325703) (lf 92919001325703)) (node (lf 3154468879) (lf 747682759824424974) (lf 3154468879) (lf 3154468879)) (node (lf 1826971) (lf 129757942218856) (lf 1826971) (lf 1826971)) (lf 3211625)) (node (node (lf 99516071190675) (lf 98967321215016) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104730989123407855654) (lf 15973179502) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 7986815079) (lf 810740302842593320)) (node (node (lf 1286299) (lf 11677564974) (lf 1286299) (lf 1286299)) (node (lf 1400987) (lf 1130531063107223622) (lf 1400987) (lf 1400987)) (lf 68727329169461) (lf 83571205406736))) (node (node (node (lf 4630585349) (lf 105563317338136) (lf 4630585349) (lf 4630585349)) (node (lf 2751766537) (lf 747682759421771784) (lf 2751766537) (lf 2751766537)) (node (lf 1827015) (lf 134150351650836) (lf 1827015) (lf 1827015)) (lf 3309873)) (node (node (lf 42333143965709) (lf 6715398556030482104350) (lf 42333143965709) (lf 42333143965709)) (node (lf 3154452497) (lf 738675560972320788) (lf 3154452497) (lf 3154452497)) (node (lf 8389369885) (lf 9002758795676143108132) (lf 8389369885) (lf 8389369885)) (lf 3449251)) (node (node (lf 30238650327059) (lf 11275075624) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076626847213796245654) (lf 1130533259848810532) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16577781959) (lf 11544059948)) (node (node (lf 999886538786652302) (lf 98961684234292) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953559213) (lf 1071984265065775208) (lf 12953559213) (lf 12953559213)) (lf 7986913337) (lf 10603446288))) (node (node (node (lf 13221798021) (lf 756690507627036700) (lf 13221798021) (lf 13221798021)) (node (lf 128105521160357) (lf 1130538755527983112) (lf 128105521160357) (lf 128105521160357)) (node (lf 122610110881991) (lf 14496874534) (lf 122610110881991) (lf 122610110881991)) (lf 3440961)) (node (node (lf 25840603750407) (lf 864777996316704798) (lf 25840603750407) (lf 25840603750407)) (node (lf 16308920467) (lf 10403102742) (lf 16308920467) (lf 16308920467)) (node (lf 843811) (lf 1153055656166457382) (lf 843811) (lf 843811)) (lf 107213926793232)) (node (node (lf 118209782210711) (lf 864785694777147436) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362543129) (lf 1130537658029604902) (lf 4362543129) (lf 4362543129)) (lf 15906726061) (lf 13087703092)) (node (node (lf 88255274378863047984037892) (lf 100063880314934) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819292319) (lf 82472499068936) (lf 12819292319) (lf 12819292319)) (lf 3219847) (lf 94566321848336))) (node (node (node (lf 10134610055) (lf 819740902410338332) (lf 10134610055) (lf 10134610055)) (node (lf 7315234859) (lf 118757658820620) (lf 7315234859) (lf 7315234859)) (node (lf 14564376728) (lf 108864805060676) (lf 14564376728) (lf 14564376728)) (lf 3391829)) (node (node (lf 3422740499) (lf 7084324435803647606824) (lf 3422740499) (lf 3422740499)) (node (lf 134702591025317) (lf 11007123492) (lf 134702591025317) (lf 134702591025317)) (lf 7047258181) (lf 878296495806578716)) (node (node (lf 84122774184073) (lf 98967723868206) (lf 84122774184073) (lf 84122774184073)) (node (lf 499763) (lf 891820488761327684) (lf 499763) (lf 499763)) (lf 2105583) (lf 688195)) (node (node (lf 1368103) (lf 117660629778496) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 9002758780282980319240) (lf 1630403) (lf 1630403)) (lf 3244303) (lf 105558217064464)))) (node (node (node (node (lf 1204359) (lf 774702703892070424) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 14362312790) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 101164599672846) (lf 40136939708425) (lf 40136939708425)) (lf 3309861)) (node (node (lf 92368171745412) (lf 756691605259616286) (lf 92368171745412) (lf 92368171745412)) (node (lf 61026049777679) (lf 891797947900542990) (lf 61026049777679) (lf 61026049777679)) (node (lf 2056395) (lf 17181769832) (lf 2056395) (lf 2056395)) (lf 3195245)) (node (node (lf 99516071190661) (lf 864783493874843688) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717107957927) (lf 16846340214) (lf 101717107957927) (lf 101717107957927)) (lf 7449927751) (lf 11275624488)) (node (node (lf 1286173) (lf 117659421818926) (lf 1286173) (lf 1286173)) (node (lf 1548349) (lf 1130534361642156102) (lf 1548349) (lf 1548349)) (lf 134706416615604) (lf 783712100156669968))) (node (node (node (lf 2483200005) (lf 10201235480) (lf 2483200005) (lf 2483200005)) (node (lf 57727112224777) (lf 882790748243132424) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040648847) (lf 91269531746326) (lf 16040648847) (lf 16040648847)) (lf 3424565)) (node (node (lf 81000834017446539126980612) (lf 783713203023888414) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4362444817) (lf 882790749048438804) (lf 4362444817) (lf 4362444817)) (node (lf 6376054815) (lf 140751985213476) (lf 6376054815) (lf 6376054815)) (lf 3219847)) (node (node (lf 100615582834835) (lf 7895990184446622285868) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339772813337) (lf 1130504672680280102) (lf 31339772813337) (lf 31339772813337)) (lf 1908841) (lf 107214061273134)) (node (node (lf 303139) (lf 98962489638964) (lf 303139) (lf 303139)) (node (lf 12684992669) (lf 140754334580840) (lf 12684992669) (lf 12684992669)) (lf 206715971502136) (lf 864783491727163408))) (node (node (node (lf 2617319431) (lf 774704903452196892) (lf 2617319431) (lf 2617319431)) (node (lf 1044936279962468516) (lf 1130484879725854732) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 118211661586583) (lf 134151559610406) (lf 118211661586583) (lf 118211661586583)) (lf 3178821)) (node (node (lf 10671480971) (lf 86867056361502) (lf 10671480971) (lf 10671480971)) (node (lf 31339638464533) (lf 882790749182656534) (lf 31339638464533) (lf 31339638464533)) (node (lf 1876163) (lf 140751985475652) (lf 1876163) (lf 1876163)) (lf 13087014928)) (node (node (lf 7896026202252887867526) (lf 963864884029259820) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107974297) (lf 1130511270958104632) (lf 101717107974297) (lf 101717107974297)) (lf 201218077835310) (lf 105564055797824)) (node (node (lf 95119098552453) (lf 12214599734) (lf 95119098552453) (lf 95119098552453)) (node (lf 141300197744825) (lf 107761266884616) (lf 141300197744825) (lf 141300197744825)) (lf 3449251) (lf 95663954444304))) (node (node (node (lf 13355901063) (lf 864776898684125212) (lf 13355901063) (lf 13355901063)) (node (lf 59926403915789) (lf 1130533258238197772) (lf 59926403915789) (lf 59926403915789)) (node (lf 778315) (lf 17181474884) (lf 778315) (lf 778315)) (lf 3424599)) (node (node (lf 7748434236364146507923) (lf 7895981175048344272936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759972) (lf 12349300792) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 7852564549) (lf 89620667662364)) (node (node (lf 119307280507017) (lf 819750798014988334) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564861) (lf 1044942876092203076) (lf 1564861) (lf 1564861)) (lf 2105577) (lf 1335392)) (node (node (lf 88859811084653856798556166) (lf 688200) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115941660810297348) (lf 1044953869933412360) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 3211543) (lf 589840)))) (node (node (node (node (lf 1335435) (lf 783709903683698712) (lf 1335435) (lf 1335435)) (node (lf 57727112241189) (lf 1130481580922486792) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663115) (lf 130851414065166) (lf 1663115) (lf 1663115)) (lf 3227943)) (node (node (lf 1138699) (lf 6715389548831227346974) (lf 1138699) (lf 1138699)) (node (lf 1071952929991475342) (lf 1044920335231418382) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 6510321749) (lf 135255903092846) (lf 6510321749) (lf 6510321749)) (lf 3162479)) (node (node (lf 810733705035423890) (lf 92367298822184) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 135802505339063) (lf 828752501791981604) (lf 135802505339063) (lf 135802505339063)) (lf 6912794663) (lf 810742501865848876)) (node (node (lf 846763051944411276) (lf 819754094670823476) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8389140541) (lf 127557845606504) (lf 8389140541) (lf 8389140541)) (lf 7986667575) (lf 10469212176))) (node (node (node (lf 10000343173) (lf 6198817663272125448220) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999369) (lf 138003205914632) (lf 57728185999369) (lf 57728185999369)) (node (lf 14430134419) (lf 17181098006) (lf 14430134419) (lf 14430134419)) (lf 3424567)) (node (node (lf 85771370446980) (lf 98966650126366) (lf 85771370446980) (lf 85771370446980)) (node (lf 1466419) (lf 138003206012948) (lf 1466419) (lf 1466419)) (node (lf 193520556818524) (lf 972878685722312742) (lf 193520556818524) (lf 193520556818524)) (lf 3441021)) (node (node (lf 118208171548823) (lf 7896017206044386557996) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772715033) (lf 1130512369261789222) (lf 31339772715033) (lf 31339772715033)) (lf 128108541542568) (lf 13087653934)) (node (node (lf 1351843) (lf 98964368785460) (lf 1351843) (lf 1351843)) (node (lf 4362592287) (lf 1130537662861443182) (lf 4362592287) (lf 4362592287)) (lf 14020088513050675347548) (lf 92367298560016))) (node (node (node (lf 4764852231) (lf 7895990175650529263644) (lf 4764852231) (lf 4764852231)) (node (lf 1400875) (lf 738675560435449868) (lf 1400875) (lf 1400875)) (node (lf 8191327264458147414166) (lf 108863999754296) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3293509)) (node (node (lf 11745222791) (lf 86869740781598) (lf 11745222791) (lf 11745222791)) (node (lf 93091568025198314593337380) (lf 138003206029334) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1892515) (lf 9076897071433748742214) (lf 1892515) (lf 1892515)) (lf 1597456)) (node (node (lf 13745439023113) (lf 11543412780) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288703145) (lf 1044936279022436408) (lf 106115288703145) (lf 106115288703145)) (lf 1958119) (lf 1597512)) (node (node (lf 99517413499013) (lf 12885491776) (lf 99517413499013) (lf 99517413499013)) (node (lf 1153027620231151800) (lf 134149546344456) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 3211529) (lf 98964368424976))) (node (node (node (lf 22541666230281) (lf 85767544733724) (lf 22541666230281) (lf 22541666230281)) (node (lf 846771849111306380) (lf 1107970729880502284) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1827037) (lf 135253218738246) (lf 1827037) (lf 1827037)) (lf 3408225)) (node (node (lf 29139004497941) (lf 7084333443002902364200) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424645268) (lf 13288824902) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 15638241445) (lf 819744752982736926)) (node (node (lf 119309428007061) (lf 7896071250339426730030) (lf 119309428007061) (lf 119309428007061)) (node (lf 2056381) (lf 1071964473856475204) (lf 2056381) (lf 2056381)) (lf 16577896691) (lf 1335420)) (node (node (lf 96218610196615) (lf 8322187340) (lf 96218610196615) (lf 96218610196615)) (node (lf 125357547602052) (lf 90169349013516) (lf 125357547602052) (lf 125357547602052)) (lf 3391773) (lf 8322187280))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1015824) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100617059360903) (lf 117654187327572) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217821732469624815622) (lf 129751768203276) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 3408159)) (node (node (lf 79791760605869319544422404) (lf 10469769244) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1062952877763625100) (lf 10403037198) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1827027) (lf 16376332404) (lf 1827027) (lf 1827027)) (lf 3162467)) (node (node (lf 83417800140907063963435012) (lf 95668786282536) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 65424767508503) (lf 16846225512) (lf 65424767508503) (lf 65424767508503)) (lf 15369543845) (lf 13087522846)) (node (node (lf 972878684850651272) (lf 95665833705518) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1466539) (lf 140754334285892) (lf 1466539) (lf 1466539)) (lf 8389566549) (lf 774702701744422928))) (node (node (node (lf 872488965) (lf 819738701508034584) (lf 872488965) (lf 872488965)) (node (lf 57728185999399) (lf 16845438984) (lf 57728185999399) (lf 57728185999399)) (node (lf 12249124504285601153036) (lf 14496727060) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 3178801)) (node (node (lf 7453250302387237781643) (lf 774706005648179230) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362461229) (lf 1130538755930636302) (lf 4362461229) (lf 4362461229)) (node (lf 6241820701) (lf 6789149506826970382372) (lf 6241820701) (lf 6241820701)) (lf 3482023)) (node (node (lf 30238650343447) (lf 11274977320) (lf 30238650343447) (lf 30238650343447)) (node (lf 7010591510958326464662) (lf 138003206144036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16577847527) (lf 107213927055404)) (node (node (lf 10551960982613777399830) (lf 864790090944610356) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389107757) (lf 138005219836022) (lf 8389107757) (lf 8389107757)) (lf 135805122822326) (lf 86867055984656))) (node (node (node (lf 13221601413) (lf 756690504137375772) (lf 13221601413) (lf 13221601413)) (node (lf 128105521160359) (lf 1071941932593037320) (lf 128105521160359) (lf 128105521160359)) (node (lf 65426780905495) (lf 135250937036836) (lf 65426780905495) (lf 65426780905495)) (lf 3350935)) (node (node (lf 1171471) (lf 864777994974527518) (lf 1171471) (lf 1171471)) (node (lf 16308936883) (lf 1130534358286712852) (lf 16308936883) (lf 16308936883)) (node (lf 23623114844) (lf 140751985229862) (lf 23623114844) (lf 23623114844)) (lf 107212852920336)) (node (node (lf 118208171532435) (lf 7896026213243641315372) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339638497305) (lf 1130533259983028262) (lf 31339638497305) (lf 31339638497305)) (lf 68726792233005) (lf 98966986260532)) (node (node (lf 29140078370853) (lf 105565330604086) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575599) (lf 140754334695542) (lf 12953575599) (lf 12953575599)) (lf 3162371) (lf 864785690750451728))) (node (node (node (lf 10134560903) (lf 810733703155580956) (lf 10134560903) (lf 10134560903)) (node (lf 11745452171) (lf 882790748511567884) (lf 11745452171) (lf 11745452171)) (node (lf 1777878) (lf 134152767569976) (lf 1777878) (lf 1777878)) (lf 3342663)) (node (node (lf 1140973577) (lf 6420241649148895789096) (lf 1140973577) (lf 1140973577)) (node (lf 103916265447589) (lf 1130534358420930582) (lf 103916265447589) (lf 103916265447589)) (lf 8929278100447367282850) (lf 878288799225069596)) (node (node (lf 1261038683667218452) (lf 6715425586424339398702) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 833265998702641304) (lf 1130537659237564472) (lf 833265998702641304) (lf 833265998702641304)) (lf 17248936173) (lf 10939760724)) (node (node (lf 8412490009117514285188) (lf 105561438453824) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 581699) (lf 1153011673687425032) (lf 581699) (lf 581699)) (lf 3244301) (lf 100062001020944)))) (node (node (node (node (lf 1335429) (lf 6420178589958019465240) (lf 1335429) (lf 1335429)) (node (lf 8486322024707362447522) (lf 1015892) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 127008023044231) (lf 9002749775282748817420) (lf 127008023044231) (lf 127008023044231)) (lf 3195173)) (node (node (lf 92919001325701) (lf 6641584558137745408030) (lf 92919001325701) (lf 92919001325701)) (node (lf 3154436111) (lf 1130494775464869902) (lf 3154436111) (lf 3154436111)) (node (lf 1728715) (lf 130857453863016) (lf 1728715) (lf 1728715)) (lf 3309929)) (node (node (lf 99516339626131) (lf 819747497601056808) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123407855638) (lf 16846274670) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7047274567) (lf 107213658587176)) (node (node (lf 1302683) (lf 95663954755630) (lf 1302683) (lf 1302683)) (node (lf 2056363) (lf 1062958374113345606) (lf 2056363) (lf 2056363)) (lf 16443654372) (lf 10200743952))) (node (node (node (lf 1409392645) (lf 83568521445400) (lf 1409392645) (lf 1409392645)) (node (lf 7046766629) (lf 1130494775062216712) (lf 7046766629) (lf 7046766629)) (node (lf 1958087) (lf 135249863294996) (lf 1958087) (lf 1958087)) (lf 3195187)) (node (node (lf 42334217707533) (lf 7084333437505344225310) (lf 42334217707533) (lf 42334217707533)) (node (lf 4362461201) (lf 747682760227078164) (lf 4362461201) (lf 4362461201)) (node (lf 1810588) (lf 1153012775078117412) (lf 1810588) (lf 1810588)) (lf 3506553)) (node (node (lf 47832447049751) (lf 11275305000) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651826838) (lf 1071946881670430756) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16577781927) (lf 810743601377476654)) (node (node (lf 999903581552459926) (lf 12080185396) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953559197) (lf 1130534363923857512) (lf 12953559197) (lf 12953559197)) (lf 7986815033) (lf 774711497837576208))) (node (node (node (lf 1105927) (lf 92369446043676) (lf 1105927) (lf 1105927)) (node (lf 128104447385737) (lf 140754333794312) (lf 128104447385737) (lf 128104447385737)) (node (lf 135804250415303) (lf 127554489745446) (lf 135804250415303) (lf 135804250415303)) (lf 3506497)) (node (node (lf 81604190059559036492267526) (lf 864777998195752990) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8929043885775664726162) (lf 16845553686) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 106994141370981130044981282) (lf 1044953873154637880) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 95668450738192)) (node (node (lf 6715326495144419672198) (lf 105564659515436) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3825541145) (lf 1130538757541249062) (lf 3825541145) (lf 3825541145)) (lf 15906676909) (lf 107214598111286)) (node (node (lf 88255274414891845003001860) (lf 12214501430) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819226783) (lf 90169080578056) (lf 12819226783) (lf 12819226783)) (lf 3260675) (lf 11543085072))) (node (node (node (lf 11208351879) (lf 100066027552796) (lf 11208351879) (lf 11208351879)) (node (lf 3020201997) (lf 1044920335097200652) (lf 3020201997) (lf 3020201997)) (node (lf 1777816) (lf 14497120324) (lf 1777816) (lf 1777816)) (lf 3424597)) (node (node (lf 10134659219) (lf 774711499716657192) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025301) (lf 16845668388) (lf 134702591025301) (lf 134702591025301)) (lf 7047258149) (lf 783715955829489692)) (node (node (lf 101715094462613) (lf 819750794793762862) (lf 101715094462613) (lf 101715094462613)) (node (lf 499739) (lf 1130512371275055172) (lf 499739) (lf 499739)) (lf 17248919785) (lf 1597524)) (node (node (lf 30239724216359) (lf 105561438552128) (lf 30239724216359) (lf 30239724216359)) (node (lf 1613893) (lf 972878683709046792) (lf 1613893) (lf 1613893)) (lf 3178773) (lf 105558753935376)))) (node (node (node (node (lf 1335431) (lf 774702704428941336) (lf 1335431) (lf 1335431)) (node (lf 1384489) (lf 1015904) (lf 1384489) (lf 1384489)) (node (lf 57729259986953) (lf 107761669537806) (lf 57729259986953) (lf 57729259986953)) (lf 3326245)) (node (node (lf 756688309476966532) (lf 756691607138664478) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 131403384938639) (lf 1130512367651176462) (lf 131403384938639) (lf 131403384938639)) (node (lf 1663131) (lf 134156257230956) (lf 1663131) (lf 1663131)) (lf 3244397)) (node (node (lf 99516339626117) (lf 864783495753891880) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107957911) (lf 2097307) (lf 101717107957911) (lf 101717107957911)) (lf 7449927719) (lf 13087604776)) (node (node (lf 10478164980977407000588) (lf 11677728814) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362575925) (lf 1130537660177088582) (lf 4362575925) (lf 4362575925)) (lf 134706416615604) (lf 810733698323546128))) (node (node (node (lf 4630683653) (lf 117657945423896) (lf 4630683653) (lf 4630683653)) (node (lf 3825541129) (lf 1130511267736879112) (lf 3825541129) (lf 3825541129)) (node (lf 1071978770662473870) (lf 14496743446) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 3506485)) (node (node (lf 95118293049483) (lf 783713204902936606) (lf 95118293049483) (lf 95118293049483)) (node (lf 4362412049) (lf 1130511268542185492) (lf 4362412049) (lf 4362412049)) (node (lf 1827031) (lf 9003056033251550101540) (lf 1827031) (lf 1827031)) (lf 3375485)) (node (node (lf 118207768879251) (lf 95669054717996) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825655861) (lf 882796796832153638) (lf 3825655861) (lf 3825655861)) (lf 13282128667113555558440) (lf 107214061436974)) (node (node (lf 319523) (lf 12080283700) (lf 319523) (lf 319523)) (node (lf 1564735) (lf 1071986464089030764) (lf 1564735) (lf 1564735)) (lf 1024123) (lf 92363808899088))) (node (node (node (lf 4764803079) (lf 7895981168451274506268) (lf 4764803079) (lf 4764803079)) (node (lf 1044928033423917192) (lf 698140415009931276) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 135804116164759) (lf 135251071254566) (lf 135804116164759) (lf 135804116164759)) (lf 3195205)) (node (node (lf 11745222795) (lf 86869740716062) (lf 11745222795) (lf 11745222795)) (node (lf 64325255864357) (lf 1130511268676403222) (lf 64325255864357) (lf 64325255864357)) (node (lf 1876131) (lf 1153055658179723332) (lf 1876131) (lf 1876131)) (lf 10939760656)) (node (node (lf 7896026205551489900678) (lf 11543347244) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106115288719529) (lf 891813891691561016) (lf 106115288719529) (lf 106115288719529)) (lf 201218077802542) (lf 107215269396544)) (node (node (lf 125905692598437) (lf 12214829110) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197728441) (lf 108860778528776) (lf 141300197728441) (lf 141300197728441)) (lf 3514795) (lf 11677319184))) (node (node (node (lf 13356032135) (lf 105563585773596) (lf 13356032135) (lf 13356032135)) (node (lf 90673421238057828838834188) (lf 1071941932861472780) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 680011) (lf 14497136710) (lf 680011) (lf 680011)) (lf 3359067)) (node (node (lf 1220629) (lf 774711503206318120) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759956) (lf 16845832248) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 6778560549) (lf 10940022812)) (node (node (lf 119309428007063) (lf 100067235512366) (lf 119309428007063) (lf 119309428007063)) (node (lf 1548467) (lf 1130531062973005892) (lf 1548467) (lf 1548467)) (lf 1990771) (lf 786499)) (node (node (lf 88859811120682653817520134) (lf 786504) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115943859833552900) (lf 140751984984072) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 3277079) (lf 8322121744)))) (node (node (node (node (lf 1597579) (lf 783709904489005080) (lf 1597579) (lf 1597579)) (node (lf 3825541159) (lf 698139315229851656) (lf 3825541159) (lf 3825541159)) (node (lf 59928551710789) (lf 134149948997646) (lf 59928551710789) (lf 59928551710789)) (lf 3260711)) (node (node (lf 1006739467) (lf 7084324430306089467934) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176664260750) (lf 1130531059349127182) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510321741) (lf 17181818990) (lf 6510321741) (lf 6510321741)) (lf 3244399)) (node (node (lf 810731505810817156) (lf 11274879016) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717107859607) (lf 882795697320525860) (lf 101717107859607) (lf 101717107859607)) (lf 16040927463) (lf 819749701120606252)) (node (node (lf 990895282651873428) (lf 819754096549871668) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4094074925) (lf 138004280311912) (lf 4094074925) (lf 4094074925)) (lf 135805189939383) (lf 756691601501437968))) (node (node (node (lf 11074084997) (lf 6346391615862070296604) (lf 11074084997) (lf 11074084997)) (node (lf 101716168335525) (lf 1044920334828765192) (lf 101716168335525) (lf 101716168335525)) (node (lf 64327135043605) (lf 91270471270436) (lf 64327135043605) (lf 64327135043605)) (lf 3522871)) (node (node (lf 94567463469188) (lf 7084369466302363254814) (lf 94567463469188) (lf 94567463469188)) (node (lf 3691421747) (lf 1044920335634071572) (lf 3691421747) (lf 3691421747)) (node (lf 193520556818524) (lf 8560118003799113007142) (lf 193520556818524) (lf 193520556818524)) (lf 3473789)) (node (node (lf 100615582834823) (lf 810742497369554988) (lf 100615582834823) (lf 100615582834823)) (node (lf 3825655849) (lf 138003206160422) (lf 3825655849) (lf 3825655849)) (lf 7449976939) (lf 819754099167117364)) (node (node (lf 1368227) (lf 12080382004) (lf 1368227) (lf 1368227)) (node (lf 4228309039) (lf 1130538762373087342) (lf 4228309039) (lf 4228309039)) (lf 14020088513050675216444) (lf 11274616848))) (node (node (node (lf 2617434119) (lf 783712103512260636) (lf 2617434119) (lf 2617434119)) (node (lf 3154485291) (lf 1130493675819008012) (lf 3154485291) (lf 3154485291)) (node (lf 9076798002144061571222) (lf 14497022008) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162439)) (node (node (lf 11745353871) (lf 10603888670) (lf 11745353871) (lf 11745353871)) (node (lf 93091568025198314593337364) (lf 1044920335768289302) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1925315) (lf 140753059381352) (lf 1925315) (lf 1925315)) (lf 734173610880778264)) (node (node (lf 31337759301653) (lf 963864884700430380) (lf 31337759301653) (lf 31337759301653)) (node (lf 106115288703129) (lf 1130531062167699512) (lf 106115288703129) (lf 106115288703129)) (lf 16040911023) (lf 5637767203)) (node (node (lf 125906229502117) (lf 105558754033728) (lf 125906229502117) (lf 125906229502117)) (node (lf 140750441922748) (lf 135249057988616) (lf 140750441922748) (lf 140750441922748)) (lf 3227913) (lf 12080021520))) (node (node (node (lf 40133852274697) (lf 85770229153820) (lf 40133852274697) (lf 40133852274697)) (node (lf 1062952877763674276) (lf 140747891376140) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1810643) (lf 17181491270) (lf 1810643) (lf 1810643)) (lf 3440993)) (node (node (lf 46731190542357) (lf 783718698971414568) (lf 46731190542357) (lf 46731190542357)) (node (lf 1499191) (lf 16845946950) (lf 1499191) (lf 1499191)) (lf 15906676933) (lf 89620801486878)) (node (node (lf 119309428007049) (lf 864786792409727022) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564851) (lf 1130534361507938372) (lf 1564851) (lf 1564851)) (lf 16577880275) (lf 1015875)) (node (node (lf 127005338443943) (lf 688204) (lf 127005338443943) (lf 127005338443943)) (node (lf 125357547602052) (lf 91268860657676) (lf 125357547602052) (lf 125357547602052)) (lf 3440925) (lf 688144))))) (node (node (node (node (node (lf 1106053) (lf 6420169582758764707864) (lf 1106053) (lf 1106053)) (node (lf 127005875364007) (lf 14362001492) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027736550504384708614) (lf 134149814779916) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 3440927)) (node (node (lf 79791760605869320014209030) (lf 10469998620) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1433647) (lf 16845488142) (lf 1433647) (lf 1433647)) (node (lf 1827019) (lf 16510550134) (lf 1827019) (lf 1827019)) (lf 3342691)) (node (node (lf 83418980840614172431630340) (lf 810740296735686696) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424633159703) (lf 15838961772) (lf 65424633159703) (lf 65424633159703)) (lf 1892455) (lf 774711505823563816)) (node (node (lf 237595) (lf 11677532206) (lf 237595) (lf 237595)) (node (lf 1466523) (lf 138003206422598) (lf 1466523) (lf 1466523)) (lf 8389566517) (lf 810731499300257808))) (node (node (node (lf 1409359877) (lf 100065759117336) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241161) (lf 738675560167014408) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663175) (lf 127553281785876) (lf 1663175) (lf 1663175)) (lf 3211569)) (node (node (lf 1155085) (lf 94568603549726) (lf 1155085) (lf 1155085)) (node (lf 3154485265) (lf 698140415546802196) (lf 3154485265) (lf 3154485265)) (node (lf 8389369933) (lf 972868789983297572) (lf 8389369933) (lf 8389369933)) (lf 3252619)) (node (node (lf 47830836387863) (lf 963862685677174824) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651925158) (lf 1044925283906158628) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16040911047) (lf 94568939749420)) (node (node (lf 10551960982613777399822) (lf 864790092823658548) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8389107741) (lf 1062977065811017832) (lf 8389107741) (lf 8389107741)) (lf 1112522164304265398) (lf 86867861291024))) (node (node (node (lf 11074183301) (lf 756690504942682140) (lf 11074183301) (lf 11074183301)) (node (lf 128104447402121) (lf 1130534357481406472) (lf 128104447402121) (lf 128104447402121)) (node (lf 12618104422856248672278) (lf 17181212708) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3375425)) (node (node (lf 17043571204107) (lf 864777995511398430) (lf 17043571204107) (lf 17043571204107)) (node (lf 12282388627) (lf 1107970730417373204) (lf 12282388627) (lf 12282388627)) (node (lf 876647) (lf 9003056034351061729318) (lf 876647) (lf 876647)) (lf 92369915805712)) (node (node (lf 100615985488007) (lf 100067101294636) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953443865) (lf 1071947981182058534) (lf 35737953443865) (lf 35737953443865)) (lf 13429788191944845590572) (lf 107214464319540)) (node (node (lf 88253503491431971867082756) (lf 12214403126) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575583) (lf 76974940848136) (lf 12953575583) (lf 12953575583)) (lf 3187075) (lf 94563100622864))) (node (node (node (lf 11208302727) (lf 98966515908636) (lf 11208302727) (lf 11208302727)) (node (lf 15772016811) (lf 1130511268005314572) (lf 15772016811) (lf 15772016811)) (node (lf 14564376728) (lf 135252279214136) (lf 14564376728) (lf 14564376728)) (lf 3391821)) (node (node (lf 1140957193) (lf 6641602578033813061672) (lf 1140957193) (lf 1140957193)) (node (lf 103916265447573) (lf 1130537656955863062) (lf 103916265447573) (lf 103916265447573)) (lf 7315726437) (lf 756694358065217564)) (node (node (lf 1261038683667218440) (lf 7896017207143898185774) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 864792845495894168) (lf 1130538758749208632) (lf 864792845495894168) (lf 864792845495894168)) (lf 1958125) (lf 13087244372)) (node (node (lf 8412526037914533249156) (lf 12885590080) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 680003) (lf 6789149491433807593480) (lf 680003) (lf 680003)) (lf 3162383) (lf 100063880069136)))) (node (node (node (node (lf 1597573) (lf 86871619387416) (lf 1597573) (lf 1597573)) (node (lf 8486285992611741450374) (lf 117656066457686) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035945575395639430) (lf 82472901722126) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 3227941)) (node (node (lf 756688309476966532) (lf 6715371534432717832222) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 7449468967) (lf 1130504671069667342) (lf 7449468967) (lf 7449468967)) (node (lf 2056403) (lf 134155988795496) (lf 2056403) (lf 2056403)) (lf 3342697)) (node (node (lf 86321931657349) (lf 100066832859176) (lf 86321931657349) (lf 86321931657349)) (node (lf 93696104703966975552176150) (lf 16846323828) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 7047274535) (lf 107213658783784)) (node (node (lf 1269907) (lf 11677630510) (lf 1269907) (lf 1269907)) (node (lf 2056347) (lf 1130533262130511942) (lf 2056347) (lf 2056347)) (lf 134706416615604) (lf 756690501989793808))) (node (node (node (lf 2483134469) (lf 83571205832728) (lf 2483134469) (lf 2483134469)) (node (lf 31338833158153) (lf 828747552714588168) (lf 31338833158153) (lf 31338833158153)) (node (lf 1630351) (lf 17181081620) (lf 1630351) (lf 1630351)) (lf 3375413)) (node (node (lf 42334217805837) (lf 783713202218582046) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362444841) (lf 1130494775867523092) (lf 4362444841) (lf 4362444841)) (node (lf 6510338135) (lf 8560118002699601379364) (lf 6510338135) (lf 6510338135)) (lf 3539321)) (node (node (lf 84023517546404981246148614) (lf 7084333445201925619756) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1515577) (lf 1130534359360454692) (lf 1515577) (lf 1515577)) (lf 15503777959) (lf 107214061240366)) (node (node (lf 999903581552459918) (lf 98961684267060) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12685058221) (lf 1130537662458789992) (lf 12685058221) (lf 12685058221)) (lf 7852597305) (lf 783718697226534928))) (node (node (node (lf 1006706695) (lf 6641602571436743295004) (lf 1006706695) (lf 1006706695)) (node (lf 128105521160329) (lf 698136016963354636) (lf 128105521160329) (lf 128105521160329)) (node (lf 119311441649815) (lf 129753513033766) (lf 119311441649815) (lf 119311441649815)) (lf 3522881)) (node (node (lf 9961448974183116652550) (lf 105563719991326) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1482805) (lf 738675561106538518) (lf 1482805) (lf 1482805)) (node (lf 1892581) (lf 972886384317087812) (lf 1892581) (lf 1892581)) (lf 98966985670672)) (node (node (lf 7895918115861830975622) (lf 94563100852268) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115288719541) (lf 140754334040102) (lf 106115288719541) (lf 106115288719541)) (lf 130307833233580) (lf 12215148598)) (node (node (lf 88255274414894044026257412) (lf 963870382258569270) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1581121) (lf 91268592222216) (lf 1581121) (lf 1581121)) (lf 3326211) (lf 864786790262095888))) (node (node (node (lf 13355835527) (lf 864776895999770652) (lf 13355835527) (lf 13355835527)) (node (lf 7315234853) (lf 1130531059214909452) (lf 7315234853) (lf 7315234853)) (node (lf 778333) (lf 127556503011396) (lf 778333) (lf 778333)) (lf 3490133)) (node (node (lf 12013707411) (lf 774711499985092648) (lf 12013707411) (lf 12013707411)) (node (lf 134702322458773) (lf 11141341222) (lf 134702322458773) (lf 134702322458773)) (lf 7315693637) (lf 878297595318222876)) (node (node (lf 119307280507029) (lf 819750795330633774) (lf 119307280507029) (lf 119307280507029)) (node (lf 516147) (lf 118760410406980) (lf 516147) (lf 516147)) (lf 1941737) (lf 117660831416406)) (node (node (lf 88858040197222780681601030) (lf 12885688384) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 46734412161093) (lf 972885280778911752) (lf 46734412161093) (lf 46734412161093)) (lf 3277077) (lf 105561438289936)))) (node (node (node (node (lf 1597575) (lf 774702707113295896) (lf 1597575) (lf 1597575)) (node (lf 2751782949) (lf 698134917183275016) (lf 2751782949) (lf 2751782949)) (node (lf 57729259970569) (lf 108861181181966) (lf 57729259970569) (lf 57729259970569)) (lf 3162407)) (node (node (lf 92369178402950) (lf 92369580261406) (lf 92369178402950) (lf 92369178402950)) (node (lf 855780147877691534) (lf 118757658837006) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9224371956932425629850) (lf 135255768875116) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3309933)) (node (node (lf 6641530511650192507012) (lf 105564391079976) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135802102669491) (lf 2097403) (lf 135802102669491) (lf 135802102669491)) (lf 7986798663) (lf 783720904101576748)) (node (node (lf 10478164998020038606868) (lf 11677958190) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362575917) (lf 1130538759688732742) (lf 4362575917) (lf 4362575917)) (lf 16443539636) (lf 85767544340496))) (node (node (node (lf 4630814725) (lf 10201333784) (lf 4630814725) (lf 4630814725)) (node (lf 7046897705) (lf 891797947497889800) (lf 7046897705) (lf 7046897705)) (node (lf 5839167571) (lf 127553416003606) (lf 5839167571) (lf 5839167571)) (lf 3359031)) (node (node (lf 95118293049477) (lf 95668115193886) (lf 95118293049477) (lf 95118293049477)) (node (lf 1369129474180087848) (lf 891797948303196180) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 14967038111) (lf 9076897052742051069988) (lf 14967038111) (lf 14967038111)) (lf 3391869)) (node (node (lf 87421443301511) (lf 810742496027377708) (lf 87421443301511) (lf 87421443301511)) (node (lf 35737953558553) (lf 1130511269750145062) (lf 35737953558553) (lf 35737953558553)) (lf 15638257833) (lf 95668451377198)) (node (node (lf 352291) (lf 963869282746941492) (lf 352291) (lf 352291)) (node (lf 4362592311) (lf 1130534364192292972) (lf 4362592311) (lf 4362592311)) (lf 2056435) (lf 92364614205456))) (node (node (node (lf 1543626759) (lf 774704906136551452) (lf 1543626759) (lf 1543626759)) (node (lf 1044936279962468488) (lf 10403020812) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 135804116066455) (lf 17181229094) (lf 135804116066455) (lf 135804116066455)) (lf 3227973)) (node (node (lf 96217938911367) (lf 10603823134) (lf 96217938911367) (lf 96217938911367)) (node (lf 64325255864341) (lf 891797948437413910) (lf 64325255864341) (lf 64325255864341)) (node (lf 1990887) (lf 1044953874094161990) (lf 1990887) (lf 1990887)) (lf 13087244304)) (node (node (lf 7896026205551422750854) (lf 94564443127852) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115288719513) (lf 1130512370469748792) (lf 106115288719513) (lf 106115288719513)) (lf 1958123) (lf 12886237248)) (node (node (lf 99517145063557) (lf 105559559307328) (lf 99517145063557) (lf 99517145063557)) (node (lf 106115624304824) (lf 14496628744) (lf 106115624304824) (lf 106115624304824)) (lf 3547567) (lf 98961684070416))) (node (node (node (lf 1122313) (lf 85767544700956) (lf 1122313) (lf 1122313)) (node (lf 95119232770189) (lf 1098963530625744908) (lf 95119232770189) (lf 95119232770189)) (node (lf 679963) (lf 127556637229126) (lf 679963) (lf 679963)) (lf 3318163)) (node (node (lf 15944596496403) (lf 6641611585233067819048) (lf 15944596496403) (lf 15944596496403)) (node (lf 9002839869819446395028) (lf 13154607172) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 16443580645) (lf 13087506460)) (node (node (lf 101715094446217) (lf 864786791067549742) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548459) (lf 1062957274601717828) (lf 1548459) (lf 1548459)) (lf 7986913395) (lf 1597536)) (node (node (lf 88859811120685952352403462) (lf 1015880) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15302435010) (lf 9003056017858387312648) (lf 15302435010) (lf 15302435010)) (lf 3408153) (lf 622608)))) (node (node (node (node (lf 1335443) (lf 95667712540696) (lf 1335443) (lf 1335443)) (node (lf 2751782921) (lf 1130484879457419272) (lf 2751782921) (lf 2751782921)) (node (lf 59928551661581) (lf 135249460641806) (lf 59928551661581) (lf 59928551661581)) (lf 3309863)) (node (node (lf 9597722763) (lf 774706002426953758) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664227982) (lf 1062934733740933134) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8389402717) (lf 135256305746036) (lf 8389402717) (lf 8389402717)) (lf 3285391)) (node (node (lf 810733704834072708) (lf 11274911784) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135802102669479) (lf 1130511269615927332) (lf 135802102669479) (lf 135802102669479)) (lf 16577798375) (lf 107213927022636)) (node (node (lf 990895282651873420) (lf 100067638165556) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4094074909) (lf 138004548747372) (lf 4094074909) (lf 4094074909)) (lf 135805928259798) (lf 774706000279355408))) (node (node (node (lf 13221568645) (lf 7895918118056491204636) (lf 13221568645) (lf 13221568645)) (node (lf 92919941079177) (lf 1130531058946473992) (lf 92919941079177) (lf 92919941079177)) (node (lf 12544308438262509879364) (lf 127554355527716) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3359035)) (node (node (lf 94568470126730) (lf 819742000042917918) (lf 94568470126730) (lf 94568470126730)) (node (lf 92487031301390908245950482) (lf 1130531059751780372) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 193520556818524) (lf 9076626837863919976486) (lf 193520556818524) (lf 193520556818524)) (lf 3506557)) (node (node (lf 118207768879239) (lf 810742499248603180) (lf 118207768879239) (lf 118207768879239)) (node (lf 3825655833) (lf 1044926383417786406) (lf 3825655833) (lf 3825655833)) (lf 16040960235) (lf 98966985932852)) (node (node (lf 1400995) (lf 12080611380) (lf 1400995) (lf 1400995)) (node (lf 4228309023) (lf 140754334629998) (lf 4228309023) (lf 4228309023)) (lf 14020088513050138345532) (lf 783720896249823248))) (node (node (node (lf 4764917767) (lf 95667980976156) (lf 4764917767) (lf 4764917767)) (node (lf 11745468587) (lf 747682759690207244) (lf 11745468587) (lf 11745468587)) (node (lf 9076770979996205891734) (lf 127555697705016) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3211591)) (node (node (lf 783713206178758790) (lf 117658348077086) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93091568007182266614972436) (lf 1130531059885998102) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1925283) (lf 140753327816812) (lf 1925283) (lf 1925283)) (lf 774708756306296856)) (node (node (lf 31337759301641) (lf 117659287601196) (lf 31337759301641) (lf 31337759301641)) (node (lf 101716973658265) (lf 1130533261190987832) (lf 101716973658265) (lf 101716973658265)) (lf 1958063) (lf 13087244364)) (node (node (lf 125906229436549) (lf 105561438388288) (lf 125906229436549) (lf 125906229436549)) (node (lf 140750441922744) (lf 17180983304) (lf 140750441922744) (lf 140750441922744)) (lf 3293449) (lf 864791188308672528))) (node (node (node (lf 40134926016521) (lf 10469670940) (lf 40134926016521) (lf 40134926016521)) (node (lf 1062944631225090188) (lf 698139315632504846) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1810635) (lf 15571026024) (lf 1810635) (lf 1810635)) (lf 3490145)) (node (node (lf 46732801155093) (lf 7895990182247599030312) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339772796951) (lf 1769627) (lf 31339772796951) (lf 31339772796951)) (lf 15906676901) (lf 89620801880094)) (node (node (lf 828746454143238280) (lf 864786794288775214) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564843) (lf 1130537660042870852) (lf 1564843) (lf 1564843)) (lf 16309182643) (lf 1597564)) (node (node (lf 100616656707719) (lf 14362001484) (lf 100616656707719) (lf 100616656707719)) (node (lf 125357547602052) (lf 101164465455116) (lf 125357547602052) (lf 125357547602052)) (lf 3490077) (lf 14362001424))))) (node (node (node (node (node (lf 1138821) (lf 702645109585575960) (lf 1138821) (lf 1138821)) (node (lf 127005338427527) (lf 8322285652) (lf 127005338427527) (lf 127005338427527)) (node (lf 15503909063) (lf 135249326424076) (lf 15503909063) (lf 15503909063)) (lf 3522847)) (node (node (lf 79791760605869320014209028) (lf 6346436652957855711262) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 3154468903) (lf 738675560569667598) (lf 3154468903) (lf 3154468903)) (node (lf 2056415) (lf 2097368) (lf 2056415) (lf 2056415)) (lf 3178857)) (node (node (lf 86321931657363) (lf 810740300225347624) (lf 86321931657363) (lf 86321931657363)) (node (lf 93694038668630720082395158) (lf 16846258284) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 7449944167) (lf 878296496611885096)) (node (node (lf 253979) (lf 95663149383726) (lf 253979) (lf 253979)) (node (lf 2056371) (lf 1044943975603830854) (lf 2056371) (lf 2056371)) (lf 7852433461) (lf 83568521052176))) (node (node (node (lf 2483101701) (lf 864774697781821464) (lf 2483101701) (lf 2483101701)) (node (lf 3825541157) (lf 1130493675550572552) (lf 3825541157) (lf 3825541157)) (node (lf 1663119) (lf 129752305074196) (lf 1663119) (lf 1663119)) (lf 3244337)) (node (node (lf 24740957921293) (lf 6641611579735509680158) (lf 24740957921293) (lf 24740957921293)) (node (lf 4362461225) (lf 16845537300) (lf 4362461225) (lf 4362461225)) (node (lf 6241755165) (lf 8560036937906308562980) (lf 6241755165) (lf 6241755165)) (lf 3424633)) (node (node (lf 47832447000599) (lf 117659019165736) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651925142) (lf 1062939682415673380) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16040911015) (lf 107213927448620)) (node (node (lf 855771350710796430) (lf 105565196386356) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953559221) (lf 1130533264412213352) (lf 12953559221) (lf 12953559221)) (lf 7986913385) (lf 86869740339216))) (node (node (node (lf 13221666949) (lf 756690505747988508) (lf 13221666949) (lf 13221666949)) (node (lf 101716168319113) (lf 1130537656016338952) (lf 101716168319113) (lf 101716168319113)) (node (lf 119311441748167) (lf 101166210285606) (lf 119311441748167) (lf 119311441748167)) (lf 3408193)) (node (node (lf 25840603766799) (lf 7896071241543333707806) (lf 25840603766799) (lf 25840603766799)) (node (lf 16308953267) (lf 140754333892628) (lf 16308953267) (lf 16308953267)) (node (lf 843843) (lf 9076897053841562697766) (lf 843843) (lf 843843)) (lf 94568939094032)) (node (node (lf 118208171532423) (lf 7896071249239915102252) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362543145) (lf 1130534359494672422) (lf 4362543145) (lf 4362543145)) (lf 13429720636300764741676) (lf 12080930868)) (node (node (lf 88255274414894044227608610) (lf 12214435894) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12819292335) (lf 78074452492296) (lf 12819292335) (lf 12819292335)) (lf 3195139) (lf 94563637493776))) (node (node (node (lf 13355786375) (lf 819740899725983772) (lf 13355786375) (lf 13355786375)) (node (lf 1417261) (lf 891797947766325260) (lf 1417261) (lf 1417261)) (node (lf 14564376728) (lf 17181376568) (lf 14564376728) (lf 14564376728)) (lf 3457357)) (node (node (lf 1543675923) (lf 6715389554328785485864) (lf 1543675923) (lf 1543675923)) (node (lf 101716973625493) (lf 1130538756467507222) (lf 101716973625493) (lf 101716973625493)) (lf 7852597349) (lf 774708756574732316)) (node (node (lf 1261038683667202056) (lf 810743596881182766) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 516157) (lf 140754334187576) (lf 516157) (lf 516157)) (lf 1958121) (lf 1335380)) (node (node (lf 8412526040113556504708) (lf 963875879816708160) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1614019) (lf 972868788104249352) (lf 1614019) (lf 1614019)) (lf 3211535) (lf 12214255632)))) (node (node (node (node (lf 1138823) (lf 756688305114120216) (lf 1138823) (lf 1138823)) (node (lf 8486322021408760414342) (lf 14362083414) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259987013) (lf 91268994875406) (lf 57729259987013) (lf 57729259987013)) (lf 3260709)) (node (node (lf 83572078723204) (lf 7084306415907579953182) (lf 83572078723204) (lf 83572078723204)) (node (lf 7449468943) (lf 882790748645785614) (lf 7449468943) (lf 7449468943)) (node (lf 1728667) (lf 135255500439656) (lf 1728667) (lf 1728667)) (lf 3178861)) (node (node (lf 99516339658901) (lf 864783493069537320) (lf 99516339658901) (lf 99516339658901)) (node (lf 93696104730989123407757334) (lf 16510050422) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7986864231) (lf 92369916493864)) (node (node (lf 1269899) (lf 963865984212058158) (lf 1269899) (lf 1269899)) (node (lf 9224227824150015983770) (lf 1071965573368102982) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 16443654324) (lf 774704900767711248))) (node (node (node (lf 4630618117) (lf 10201169944) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999397) (lf 1130504670667014152) (lf 57728185999397) (lf 57728185999397)) (node (lf 1958031) (lf 1153055654958497812) (lf 1958031) (lf 1958031)) (lf 3391797)) (node (node (lf 80999653353768227677749252) (lf 7895990176750040891422) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3020234769) (lf 828747553519894548) (lf 3020234769) (lf 3020234769)) (node (lf 6510338079) (lf 1044953871812460580) (lf 6510338079) (lf 6510338079)) (lf 3187075)) (node (node (lf 87421443301523) (lf 783720898263105580) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737953558581) (lf 1107975678689460260) (lf 35737953558581) (lf 35737953558581)) (lf 9076870068535266164902) (lf 95668450983982)) (node (node (lf 8191210140077751713934) (lf 12080218164) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12685058205) (lf 1130538761970434152) (lf 12685058205) (lf 12685058205)) (lf 206716105818168) (lf 819747494782369808))) (node (node (node (lf 1543577607) (lf 774704902915325980) (lf 1543577607) (lf 1543577607)) (node (lf 828755251310133384) (lf 698139315498287116) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 135804250415255) (lf 130853024677926) (lf 135804250415255) (lf 135804250415255)) (lf 3547567)) (node (node (lf 96217938911371) (lf 10603790366) (lf 96217938911371) (lf 96217938911371)) (node (lf 64325255864371) (lf 1130504671606538262) (lf 64325255864371) (lf 64325255864371)) (node (lf 1990885) (lf 1044953873959944260) (lf 1990885) (lf 1990885)) (lf 10939367440)) (node (node (lf 7896026205551489900690) (lf 94563637755948) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 101717107974313) (lf 882806692436803640) (lf 101717107974313) (lf 101717107974313)) (lf 1648378493627318318) (lf 13087719478)) (node (node (lf 99517413531813) (lf 117659958689846) (lf 99517413531813) (lf 99517413531813)) (node (lf 1441187619047702584) (lf 101164197019656) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 3350935) (lf 95662343831568))) (node (node (node (lf 11208417415) (lf 7896071240443822080028) (lf 11208417415) (lf 11208417415)) (node (lf 7315234829) (lf 1062934733606715404) (lf 7315234829) (lf 7315234829)) (node (lf 778323) (lf 135253084520516) (lf 778323) (lf 778323)) (lf 3539285)) (node (node (lf 12013723795) (lf 774711500521963560) (lf 12013723795) (lf 12013723795)) (node (lf 6936804533563976614036) (lf 16845684774) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 7315693605) (lf 810737553593761820)) (node (node (lf 101715094462601) (lf 819750796135940142) (lf 101715094462601) (lf 101715094462601)) (node (lf 94905178124558540946620442) (lf 138003206406212) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 2105581) (lf 14362894422)) (node (node (lf 88859811120685952419553314) (lf 12885917760) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 97926681079912863791333380) (lf 972886380290555912) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 3162391) (lf 12885426192)))) (node (node (node (node (lf 1204363) (lf 94568200896536) (lf 1204363) (lf 1204363)) (node (lf 22542605918217) (lf 1130480481410842632) (lf 22542605918217) (lf 22542605918217)) (node (lf 1925323) (lf 14496677902) (lf 1925323) (lf 1925323)) (lf 3211559)) (node (node (lf 92369178402948) (lf 6420241643651337650206) (lf 92369178402948) (lf 92369178402948)) (node (lf 1071961176664260774) (lf 138003205963790) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1810525) (lf 17181802604) (lf 1810525) (lf 1810525)) (lf 3342701)) (node (node (lf 702645114753925252) (lf 92364614467624) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 105015777091751) (lf 747687708499165220) (lf 105015777091751) (lf 105015777091751)) (lf 7986798631) (lf 878297596391964716)) (node (node (lf 10478164998020038606860) (lf 819754093865517108) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362575901) (lf 140754334302278) (lf 4362575901) (lf 4362575901)) (lf 2023543) (lf 85770228695056))) (node (node (node (lf 9463472261) (lf 10201563160) (lf 9463472261) (lf 9463472261)) (node (lf 7046766601) (lf 1130512367248523272) (lf 7046766601) (lf 7046766601)) (node (lf 16309215443) (lf 135249997512726) (lf 16309215443) (lf 16309215443)) (lf 3408183)) (node (node (lf 774704907278172292) (lf 810734800788160542) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1369119578441187344) (lf 118757658886164) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 1826975) (lf 1153055656032239652) (lf 1826975) (lf 1826975)) (lf 3416479)) (node (node (lf 100615985504407) (lf 810742496564248620) (lf 100615985504407) (lf 100615985504407)) (node (lf 4362543159) (lf 891803996086911014) (lf 4362543159) (lf 4362543159)) (lf 15638241449) (lf 11678277678)) (node (node (lf 417827) (lf 117659824472116) (lf 417827) (lf 417827)) (node (lf 4362592303) (lf 1130537662727225452) (lf 4362592303) (lf 4362592303)) (lf 2056427) (lf 92365419511824))) (node (node (node (lf 2617368583) (lf 94568469331996) (lf 2617368583) (lf 2617368583)) (node (lf 1044936279962452104) (lf 16845471756) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 9076798002144061571270) (lf 107764488110136) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3260741)) (node (node (lf 10671480967) (lf 963857187447930910) (lf 10671480967) (lf 10671480967)) (node (lf 64324987297813) (lf 1130512368188047382) (lf 64324987297813) (lf 64324987297813)) (node (lf 1892547) (lf 140751985492038) (lf 1892547) (lf 1892547)) (lf 1335312)) (node (node (lf 1253401) (lf 94566322176044) (lf 1253401) (lf 1253401)) (node (lf 101717107875993) (lf 138003206307896) (lf 101717107875993) (lf 101717107875993)) (lf 16040943791) (lf 13087801408)) (node (node (lf 125906229469349) (lf 105561438355520) (lf 125906229469349) (lf 125906229469349)) (node (lf 1153027620231151800) (lf 127552476479496) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 3178761) (lf 98962489376784))) (node (node (node (lf 40133315338247) (lf 10469572636) (lf 40133315338247) (lf 40133315338247)) (node (lf 130303739076749) (lf 1130537656284774412) (lf 130303739076749) (lf 130303739076749)) (node (lf 104576584825608356753915930) (lf 134153707094086) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3375457)) (node (node (lf 29139004465171) (lf 6715398561528040243240) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857884217955877012) (lf 16845930564) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 15638241477) (lf 774708756708950046)) (node (node (lf 119307280490633) (lf 864786791604420654) (lf 119307280490633) (lf 119307280490633)) (node (lf 1548443) (lf 1130533261996294212) (lf 1548443) (lf 1548443)) (lf 7852679219) (lf 1015843)) (node (node (lf 100617059377319) (lf 6443139148) (lf 100617059377319) (lf 100617059377319)) (node (lf 13222035588) (lf 78074720927756) (lf 13222035588) (lf 13222035588)) (lf 3424537) (lf 6443139088)))) (node (node (node (node (lf 7158066364012550996100) (lf 810731500642664472) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046766631) (lf 1130485978969063432) (lf 7046766631) (lf 7046766631)) (node (lf 12249124504285601153092) (lf 17181032462) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 3326247)) (node (node (lf 13624254603) (lf 774706002963824670) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 1071941932995690510) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510321693) (lf 17181868148) (lf 6510321693) (lf 6510321693)) (lf 3309935)) (node (node (lf 810733705035423876) (lf 92365419872296) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 135802102669463) (lf 891802896575283236) (lf 135802102669463) (lf 135802102669463)) (lf 15638257863) (lf 94563100622883)) (node (node (lf 8117414155484147122316) (lf 864790089602433076) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8389107765) (lf 138004682965102) (lf 8389107765) (lf 8389107765)) (lf 135805928259766) (lf 783713199668314128))) (node (node (node (lf 10000375941) (lf 86871887822876) (lf 10000375941) (lf 10000375941)) (node (lf 128104447402149) (lf 1062934733338279944) (lf 128104447402149) (lf 128104447402149)) (node (lf 12544308438262509879316) (lf 129753378816036) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3391803)) (node (node (lf 774704907278172292) (lf 100066161770526) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12282405043) (lf 1130533258775068692) (lf 12282405043) (lf 12282405043)) (node (lf 193520556818524) (lf 1044953871946678310) (lf 193520556818524) (lf 193520556818524)) (lf 3539325)) (node (node (lf 118209782161559) (lf 98967589650476) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737953542169) (lf 1130531060959739942) (lf 35737953542169) (lf 35737953542169)) (lf 9224444023324234301610) (lf 107214463991860)) (node (node (lf 1466531) (lf 864791189650931766) (lf 1466531) (lf 1466531)) (node (lf 4228243487) (lf 1130538762775740532) (lf 4228243487) (lf 4228243487)) (lf 114852565098911132447113276) (lf 810742494416699408))) (node (node (node (lf 4765048839) (lf 810733699665920028) (lf 4765048839) (lf 4765048839)) (node (lf 11611234443) (lf 828747552983023628) (lf 11611234443) (lf 11611234443)) (node (lf 9076798002144061472918) (lf 129754720993336) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3227975)) (node (node (lf 9346855575561) (lf 10603986974) (lf 9346855575561) (lf 9346855575561)) (node (lf 101716973740197) (lf 1130533258909286422) (lf 101716973740197) (lf 101716973740197)) (node (lf 1990851) (lf 140753462034542) (lf 1990851) (lf 1990851)) (lf 10939990040)) (node (node (lf 31337759285257) (lf 11543511084) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288604825) (lf 1071957876786708536) (lf 106115288604825) (lf 106115288604825)) (lf 16040911023) (lf 1335372)) (node (node (lf 6641602578041397330052) (lf 12885524544) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 140750441906360) (lf 972867688592605192) (lf 140750441906360) (lf 140750441906360)) (lf 3326217) (lf 100060658843664))) (node (node (node (lf 79790579942186610048679940) (lf 963856088607408156) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1062952877763674252) (lf 698140415144149006) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 2056413) (lf 15839461484) (lf 2056413) (lf 2056413)) (lf 3514795)) (node (node (lf 29139004465157) (lf 783718700582027304) (lf 29139004465157) (lf 29139004465157)) (node (lf 31339772698647) (lf 2056408) (lf 31339772698647) (lf 31339772698647)) (lf 16443547845) (lf 107212987924510)) (node (node (lf 972878684850667668) (lf 105564793733166) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564827) (lf 1130538759554515012) (lf 1564827) (lf 1564827)) (lf 9224480056519836713138) (lf 702645106632753168)) (node (node (lf 127005875314855) (lf 786508) (lf 127005875314855) (lf 127005875314855)) (node (lf 1630279) (lf 14496661516) (lf 1630279) (lf 1630279)) (lf 3522845) (lf 8322285584))))))
set_option maxRecDepth 524288 in
private def p20859 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc441c74d7383660a346b94d698a1635a26fbcdbf0a6537d624584609be70c741b24df183760c74295820a9b9b06ec6e646698d6e19a21f8c3e107e107ce0d981f28643037c040421180de06ec19082109bdf142c2004d2f837634ba6f6c0d3003d36f60d98dbc9a5f0c6c6974deb8a1a371204fc09f092937a627485070a650bae2bc84ff05d537362958dcc8d1b177c34685329bcf1a342ef4de59af601fa352c3e900e2115420646918d621a422f2c6af0bc91a6e352869a9bc709bc276841d1bb1378630a82b68be70c1422185f31b8d377e0bb803901251a862a7861f0c861a821fdc4f707f518f6360863d06dd37460ab84669b8b06cc10e8dc48c47188c6e84ddd85fe371a6edc1770072023a329c05f0ca6371a6e1c1bb1a5d35460dd8d508ca7370c30f4623819a17a432f40878ca61ac402f80868c2b188c30a45178a42091428b45ef8d5e17ba1fcc48b08ad0b961f3804307f10b8617282e1071d02160d980849bb314ec2a341ab8356367a6ebc0e702590c4e189838e9bab0f8c1828db71b8e37066e086609aa70fa428e8d529ba714442a74dd18a2210026c5c0530801083e0dd820e8a2f13dc29c42eb85d61642043c65d1b0d021628b8d8a8003021400080869b9f0a342a74dcd863a083a6e5c3e100520fc26a5c16b1a950fee1f383fa9b9317e430143fb808e0fea6e3c1b30a3207ca6abc5211aad35f60d9815d05fe35f40424dc5851607c26e1c6430cc6361a6b4cd690c3d370633a861c9b7f30f43434dbd851a07c26b4c6430cc6100222fc3e91ad1117622e848308bd36ee27f8d6a9b730c1430d4db78a2a110c2014db58d16020c2eec6750bb936ce0b8806301250cae294806708190ca6194837b065536c601b85a29b5f13d429c4d618362358230dc1b30c3536b60a88009011d36ae30c85e98d4a17a234ec009000a052a30dc50d00b607ca2f9c12d0c361a742f942f9849a025217ac2f906e60bd2697c0731a5d054e62d815f1845053e0a98011029d36a664f8c4505ae30b22cac1b90082077a2c7c595099e163a310c6a30c41369e2c2858713c5369628181e68633034400f431586320c541c74da3878e0c8a346c6430d1917162e28686839306c4016827103913686075811a9b3f027406e45a3813a02ea2d0c5a109aa168a6cec1bb042314ac1084d37878634da0d5c4b7035519061b7864f0c8118e635486389b3716644124d9984f60a0c12f80b8835b0f2c0d64d978b3e167419084589b2b0c7c22c419d831206726c9c09d017136460c781890171363e0de825f003d35c60298d709b1b339c1af81149b170c040f9465b87860f522e2c5c50cb610026c4c01309c5361e28c840187c610021fac3e707e936161f1805f0805360e15f838e9b030ddc1c482789aff06ec29384e29afb07cc6bdccf10bad35e6120852700ca08326bbcd770fb2160c3ea4d778b0a161c3fc4d758102182e30586b10bb1189e35286269ae714cc0f88cf10d0d188e35786229ae30f8c20080810cb61abc2eb4d6f962235b62d38b0c8cd71aa43354d6b87ce35a601e83fa8af7138c2da857b09291a9e35c85af0ba3174435343ef87c20fba6b3c609187b1abc32d4c3b9876312c10a8c3c987708ac10f8c3a9acb06c40e44d6380c6023a2dcc5b30b71358616884eb0062072a060c25d0142037205ec0bd000e030267ac3c919e9357e0c383bd0246068a6aec3a30a8616f2325c67d0cfe192a6adc18b035519c624c84b887bf111408fc6710c09046608c8009023d0f760dc803b0a020ba412381e4812f0f7c1b883dc812b025c00280948b93011c1fb45c7800617242e34d598cf617de35485f69aaf06ec18d8243041d355627581c89a530fa46944d53889610326a8c521041d353e163838e998316ac6604d4d857e0c926a5c0eb02a10ff61f383fc8d330f9c0dc8049003d11463578698885310942148451092935265508a9f0929351e6a186889a8b140c02483f88cb319d432c4d438d62182a694c44d081903b6076838e8c2703ac02282ed0235173e2e786128147063c05146019a5218026a0c1d1003d181e216842b0535175630384bf0baa1a0269ccd390c0134fe0dd82109a7b03ac0a54d3b81b60a6a69cc6c10ced34de12e829a9a6b34ac25f41ad896e062c06d81ac9a6706ec29682108cab19542f1c6a50bc5349e0c48d268caf041432b85ed8d3a17b2349c6a50d2534c635886529a5f14b41074d2d8bf219e2695c6b50cf134a636086b28ce317443384d2787560672692c3a91a15348e31886a90bf534862c2839f0b75347e12e82969a3b13342cf4d1b98fa16b462d4d198ba61af268bc0a50a82342a68ac5230b3d344e1d483d49a130e746844d1186be0f52687c35b19c934360de81bf071d342e12e827e99ef16cc67b4d098b6612a42c285ba9a0f33f41e745f98d6e17e2682c1cf075a09e2317c6b70c5d340e15f8d0184ba0eb41c74cff830a12a40ca4cfd8d6a191a67dc3af021e066a67cc2bb061533de25485ba99eb062c09b81aa99e71824678c6af0c2919362ea864c8d07171434184ca99df03ac00f4ced831606b235ac6b70d6919163228ceb8d821802674c0a504fd339e1ac8ce5874e0f522fec3ad04f5174e2e985fc833706240cd44c3830a127c1cb81948983061c25783b9034511b6261846d0981338e29f83890929) (ReplayFast.packedGroup 6 0x1a1c61e8d8b0e3a3b361368a589b1706ec0c6818f1b16084c11b8a150076007c26881e29b17063c0c6869914c6141c0dd8ecb003e0fa42688a6703c6103c11e8d8b14293b2e0c7818d0d32298c010803b008a285452784151b5a14cc21d868b14ea17742808ecb02be297c11d81e09d97020c72d8053149a3b262168a668e3b0fa4533840f0e39078617481e09d8f02b40cb4649876a0c1c1e786390c913b1624f8e749d87050c0a3801e9d8311ac22e4ebf84c60a6a75ec3c9096a05246ad4ebb895a27a275cc4d5099a16420d4c4b5027206a275bc4b50272356a75ac49f1d593ace24f8ead1d6334b425f4eaf8baa06926fac4b31bea10ca756c3a1014e065a74ec4af1199108e25284231d393aae08782f4853b12cc204843285330a741be82988c870ebc3214195893634d40ca4ea98d6a39aa105c52b04153a9e24e864e9d4b041c751c43901e13a861e18d109d3f01ac1044e999d321ae273fc4190145190e08781988c6f03cc73f46338786343a316c36f0c6e0c1a16cc2bb06660b6223ac2db0c5a18cc31e864308ea10fa74ec543094a16fa74dc4a503293a66335843e9d2f080c6d14e958a9615242714e0987823822749c6bf1cd51aae33086aa9d23073c1774e8f8b1218c22fac4a10b5e17d42dd4631873e18c2746c6390c093a2e293820a9d13157414b466f8bfe19ba743c27909fa0792318c2db0c621ae42dd418186be02240c04e85874a12a42a085bc9d07043c1794e81839e0bc2734c3a91cd139fe2c082f29cfb01ac00f4e7b881204f422e4e79848e398a73bc4a10c9d39d607c81849ce71ad43274e71870609ea737c37d04f539b625085830b7539ae2c18cf69cd30f0c1ed4e67824e0c2a732c35f012d17d62e886b882c317d40b04e638076024a211c6bb0c6a108a2fac5f90be933961e0834d19c9398602281de9cbf07dc14a43d987820d541ec4e5d89e600b272dc04d01c601fa677c06919dd35d601380e51aea393272cc0e50001380621d8e009caf140c1724d1b80d6346a72ac04103c5394e16881c4823713cc08d4e51896a33b2727c06f0636083a726c4eb0059392e2858413004e13ac7214e498052020a723c4eb0a0e386c0164321804601341904d2f847634ba722c44d1971390e34680809c83109424ac449088e125271fc04307ed38f613a838e9b7b13dc17246758a2636f22a9c2e703c915462898674898b154426285529c770b444824e39857e0c9a71bcd7b03e138d627c85389c67148429c4e318a5a0832717c1711ac5355602b8d549c5b1104231402d805a09ac6b24e2b80660b440e54e2980b60bfc0f94d55813603846aa4e278a020792712c2bf078e0c9a711c47908b538861d68d0a9c3f04cc0784e1d89f2078a70dcd430d1214ca22fc4f708bd386602f85191b79385e70186089c2b083c10681e51a06078a709c50303c938461d483d506fa09fa707c03d07ed383625b8d5a823700d408d81ca9c17143411281f09a43146402f828d1a41346e1498d1a9c130d541ea4e07857e0bba132c26509c519561e283da816313b404d802f04de02c432a83ee99830f146604e0589f60ff2701cc3d1ac1380627883f09bff13a43574dfb851607c26aac28b1aa937ae28e85389bbb0eac0cd4cad878a069a329c2ff0ca5329e16080f09947329c656821f1945375601e8dc789ee0ff26e2cb1f164212526dbc4b7035136b66cb84e900661a2469883f09b57015c145850d03e1365e27485329afb37046d24d7380b23572690cd211ac1119e0b884669abb358428c828b1a4135560668dab03e13486331861f03e1329e11a821b194d346e293820c800717b40014ce3829a05441e48cc1896e33b265cc52d08191b062958d968d6f01a46d646b1844235f2357c50d1ae51aa62728dfa8be7017c2f946a3998232e2342c5b719c519fe68d8c828cfb01346f5467580a23712339c05f1ba919b61f18db68ccf017c6ee4665836235520cac5b31ab906160c281948343061c0d041a5830e06922dfc5b30b7d071e0d881c6839b06c40e641c5836207120e5c1b10395065e0c28196832706140c943f387c20fca0d1c187034507d60d981f483db06cc0f6440387c6100a0f8c1b303e107be0d981ee8c9f16cc69045bb8b6616ea202c3e3080916f62d985bc8c77193c31d45ff8c9e17fa330c67f0cf9190e33f866c8b9b190c2e645df8c86177a31fc6750cc118d635186668c631aa4318436f8d6e0dba315c6b70cc911de36084768bc31b0431a42bd8d620af22e5c6b10bc1170e35785c289971a1426544778ce611da1b7c63f06dd0af631582bc8007172c00145c38b86000a2e6c5cd00050be60bd82f89b4b017c6e34d87837236926bcc1bb1af1072627781c89ac3017c6c3422f845e35822e4c3e70b91344e1e18d129a5301c469440f1831a03c22bfc5b50afd08360dd820c841706ec1054199831206620cfc189033d079e0dc81e683cb06e40f241e1837207820f1c1b903c508260dd820887ef0f9c1fb453f8b6e14fa206c3e908190b2e0df82ca83bf06e40ef41a9831606a20d7c18b035d069e0c581a699ef0e9467b46a58a521a926abc06f1aad34ce0398d329a8b0f9c6a24283825e007a13ec27d06ea0a0a6b9c21f1ae50cae1f4844b065537f627d82e49a070f1c681411b859a046a30fc6430c3d37ee11a85329bf3)) (q (ReplayFast.packedGroup 6 0x2c9c38b84ef1aca182430684510c4e0adc1c4837f050a039453986070a76153c2888a668c530e241bf86a1052e0a6c14286c706ee09fc0c6818f0d3218a40728a731436181c29d8a670a22014c2a784010c7e1a7a314c045031e063434c82850042062c39888eb125e286c13782b70c4a18a434885dd1bc601fc558815702b2057c5688b4f147f0c6c34e4a1b94c61044764492f831e063434c80810bb2175c2ed8d31187a189c15b826f14c6293c2768e0114ea362c535823f0a4236ba475ca7316f209bc20e88ed03aa07dc11d893512820ccc5af4731831e063434c80531d921cc42168b8e8e6309bc15b86250d22378c396c42d16d11c5e0108493091212042478b2714b22cac07282b70c4a18a434885dd1bc62c6c0238aa90d921c5c03f46c9831a062c0ab815f02b22c64566831b02951a8635086c915d11c5e029842d1b891b2636486a10e2e084c5148229045608342908a3a8e2f1c5c3508b09164e072430686270e3a063c0c580dd15051c862578eae8e2f1b241bb838904fe1b1c3508b09164e12042448493091e1a140108a59142a13bc1148d650c1233c438b872114ba014433a47218a7629642778021045235946a186890c1217bc0d8800b001a1c84535852104861cb453183e10e621a0c2b9853709c51cc6287851114f2299c6a98a688e5b297c52c8377070a011c52782ef05a224fa390c5070a6610542098a6314ce29a40238e45197234cc5278a5308820bec02781591bad1c5e1bb838904fe063c0c58a4d11c51b2652a86c7007a0ddc1c4827f0d422c24593818f03161b2438b81c90c1a1a4c3138de30e3a0374547471d851e038415b4717807a063c0c58b1b083a24bc14780dd150d1b2601e86c91636107438b46c9842600f411582150e2e10745b886c916651c5e38b892e8e2b022c56080fb10211a863508b088d93148410646a1831e063434c86c700760ddc1c4827f0a761b2438a8a63142a13b43508a5d041a14142908a6b046e3b2a350c21d0d411c561378715083a24bc476871785521f1238ac26f14621c54599820d0a5a14845b48b71082608dc4754715851a087447146c9808a00ec0c7818d0d32008410981d50d9209bc38a8a311562039438b8b33051a144c02882b70c2a07c238bc213031e063434c823b047e2d3c5b8815f0a0e1c5c3548de71cb11c5e1bf838508262da45b68d33197214b4694844b064d1c561378189083a13b46f1892f109e24d434a828d0cb20fbc1f981011556286c11f841515751b26109853b0076063c0c6869914c6285427686a114ba08fc53585071d951a86146851300a21a840f846c786ee0e2413f818d06fe063c36386c90372070434c8ed5003e0fa438a871d04de3b3c5398a6314ce297438b8297051a29ac1258a1508221cb238ec3e9071206241bf8a6f17662dd45c5871d052e2d041468731015a1bb238ec511005e084c11e823f147e2e94072841100a602046f38d968e2b2c141bb838904fe063c0c686c90372007c0e086c706fe3b3c14b87148d931b1c1bb838904fe06341bf818f164e1c846ae82970376007c3648ecd0e3a29ac2b88a7a9d9b0f9c20e8af48d932c9c0c486e90d9229ba6aecb270e2b1c546ae8493031a12240c78b810376007c1f484329abb063c0c580dc949b0a3c06e8a4c964f2c9c7668a6e964f09ac1378b2697032e04147828b16892e0624984890902123c5448a9d851a3522363c377071209fc0c6837f031e2e0454e842f052a3b4436381b90d323b5400f83e91dae29745268a6314ce015c6ae840f082229ac1258a149daf09bc76c87148d8f0dfc1bb838904fe2e042178295153a06340c78ed704de1b1c38a801f07ce3b66390841d16660a2c5474ed794ba293452c828b04da1c52363c377071209fc54e818904de1b9c39080a90d8d3b465c082131daa159c7684ed5831a063c0f181b909a2007a391c3b9079d1c860c6818f0e421c8c00f4a299daa08541148a289dab2c5c10e8a249da33b44115821f162d3b46592821516792a761bb838904fe2e040c6818f1da2007c54e8b7509a60ff254ecb4103722c9c10a8a6f1cba18246788a9d08562e2a54ec51900be2a72768c377071209fc5c08b4114de0f9c1f48b75171600bc28c805f1da22c9c13584f3042a35943048cf1153b37ec2178a9c9da32d041f48b8b0a320f9c5ba802f09a2078c1098ed1174a092c51f80e5082235c2768c21316820fa45c5805f0a320f9c5ba840f1da218fc2004ed180be14640c7818b0c3a36ac0f88a9d050a03725c0c18d031e06ec00f83e707d213445c08a6f16ea2e2c0178ed1164e078c109823d047e28fc5d280e5082a142c6b84ed1831209ac7684b8187ce0fa4767826d09de1c8c5c08a6314ce00d42b38a6b0a16103c769c22b1c37386c3324b81883a0f9c2b48b809d9f13441f483e703123b3c1378ed18e461ba4364c0a90d913b3e0c6818914c6299c52c84ed03c6084c11d823d047e297c50a8a6b00521054029850b0a661a2c2ee808302ae057c08b8a4e8e3b0ddc1c4827f14de06340c78a730e2e06ec38e801f042608ac26881e314b11c5e5398a6f09ca0ddc1c4827f031a0dfc0c78a5d052e0a3438a826d14b206e434c801f14c60fa4533805f081e1aba38ac18d031e1c5c38a801e8e3b141c272818d031e06ec00f83e707d2298c533840f0a66) (q (ReplayFast.packedGroup 6 0x10ac7028321167a2c5c52e838516650c8607a804b06422ea45958a7316f20e1620a8d7486431a546c080f50096253433a861d0bba02041f1829111c61f1420a88ea819703d4036807300e2012c4a68075070a09542158d450436032c1908a9f15322a246ff8a8e86430c842eb85dd19e21a2c264867d0aa22ea2264cb3d168a37a459940cb8436351435083e3019610545128b3315a21c5433e8ab10c3a17740e640cb87c61a845358adb167a204404d80ca87c72a6420a8a8e8197032c5cc85d70e2a073455d4321864229521c2c0f500da01cc10d838508562e021c2c37f01ea01b41c48073052a25343d6421b960a084c2b6821b142a23b442780f500e6084c2b6821b11da213c07a8a1500d6086c2498489086614f42b68213070a123c50a85270d8e393c11b8229170e2a6456d8b2507c6014c07184fd109e03d45358015000a008c04d8d7f03ca0b9c1748abb0afe039c6f88285019a179c2f485c70cbe13242638d4516e11b1e11b86c6909f0104427421b84362882476cae904622c02427c4fd04ee078a10dc21b15da019451d821301ea23b4427421b9476086c5784a3b947605ec57e48ed84ee23b2521c005006e03d251dc213012928d60218d908bcb0e241bb8189031e02e405e804104f5131e208840083e300dc0484129831a063c0dd8073003d032e0d985e519e207c40f680cb098e04a42e14a3189520e942de46458c8a0f3a516c0f5000a2c0420a84131c0a2da2512c41516d9286e0398e30942b087411b8b3c8e6318a415bc731056d25461468de10ce90416191821b05fe23da001c0030209253607a8a5501c203945418061144103d607a89378ade2c4a497c4fb1ad5151e2a38af491db00ec76a48eb94d609ac59247c58f8a298a427cae9044e2bc2408ca9905162cf23e2c26b16351cb61c4837f031e062c06e8431052d0b5e16b8e528e3f02046bd86748e2f01446f286748e2b06340c4804505ce05e408a46c784662d62350c0230052298a34cc493091210ca34bccf30ce91a56013802314b118962158695082a104c3124695946a103c518469389f60fd2347ca9f15822b8433e80e702b22d1409682fb1a7d1a36026804f152a34a453f4685829a2b42341c0531c95196602f86ae8c5308ac726462588562da22f1c053080505360c6818b089a0532287c1d904f113de27b8e3285af182c03f40f581ea2c120e6c04f02b201fa07ac377071209fc36381cd01ea288416b803d15ea00e4137841d0a1e1074215894d156a103c2b38aba8a1f10ac4a6850f0a8f2be42078b008a1f00ec01c850f0a36151c6d7450f8312213c1bb838505ee143c49a45478312213c01c803b06ee0e14045824d10220bbc07c893485af008450a803d0076298c5938a5905ae159c53542d789da08ac3328d430d1210ac533840f0a1614ca07aca55039a1b1c0108377071209fc07282d70a8e03d42e7842f1531173e02984e5046e104c2858e4281eb014c1f180e504de008404d85cf0c4a2dc40248047164a2aec0d882290392182430686110b86178c2ee80af01ea01fa312c0e5082202c22e7c4e5046e104c285868d0641151e010842b01ca09bc5c382370a8e176430b8625056e0a142e78047156a10bc5488dab1cb62cdc0ac815f0a4e34fc56a831b16a5173e5b4841d0f89151e2728493031a1224240848f031e34c46a181c91b8a1a645b4841d082a0fba287c101129d0b5e2b381cc8163107405841cd8d8e002c0068377071209fc249848906fe12041c2848f0d0a1a8414b86290426073411482370466151c16b8b2b1752143c5af4547870a123c52c8a6b14be143e27c85211b9a151a16bc48109261b1c244848f0d0a0e241bf86a1052e18a410981cd045208dc11982d705360084005800d06ee09fc072850f0b9e107439645cf84de1f12287c50f16e213b46f1841d082215ce34a865907dd143e28883e304de14ec290850f16322d3c27c84ed1bc61074271868f0e3e15cc341450f8a420e142478d571b9a143c27c854789c607842bf450f89120ffc247846116362b34597841d0886254216bc00b001a0e142478049164a143c58c41cd8c52084c1c4837f0d420a5c24084890926123c34286c7001600341c281cd05ae0fac38b822b044e28ec516850f8a4213dc6e684e31b5e15fa16bc1cd142a1a84584853b050a28c46f1868f08a2374c38a41cd8d8e00f43148b09039a1c5c115822716e22d3c17c8b6c839b0e241bf86a10d8e00ec5938481092600e429d8629052e0a14010837704fe122424781cd14b2378c34784510a9e14443038dc4839b084c1bb83850456089c0e6841d14d6293c2908daf14ea0bdc21d82d7126d0736276853b0312213c2a3868f0d2a1a5c22886590b9e153c1f981cd0a0a143c080820f155e0c7456246298d421b1c01086290d261c5c13684ef1aca182422888eb148600f45bc48eb850a0e241bf853b0a9e144438a803d0c0e2da238ac38906fe181c51a469386ee0e2413f828506fe0a6c34987150a7623ac50a8de30d1e181c2288dd3146923ae01d8ae88e2b290c01d8b2a8d2713b4010818904da3594304860d0c221144349865911d629cc521841d0072213c476871507e523ae29d854f1bc6144476447319a86189238bc717009200f45124717946200ec58d462987120dfc350829705360a1436380210c52) (ReplayFast.packedGroup 6 0x9f254ac12f06312a260ea82ee83f707ec5094a5382220bba4ffc39707c507ee0fd835d0e2907ee0fd82b112bd13ce1bd838309e51dc60df8a528ab304e429e45499a320faa0fdca89075a27fc0c4810f0ee21dd41598559125215242a581cf03f60dec17749ff8732220c25485590a8216f44ff86bd0ba60f8a548c49719f52a3e2db8261071d2a261558992850704d41414a8780c2024253fc3ad071e0bbc0ec8d8e8633035c18c4a7d895216f253dc3bf034929e635a85bc94eb03646f64a73831a0b0468040d589520e945358184819f035406745f58b0617d2537c1c105dd1e4606383bf0f2129ae68c8cf694d312044c54a67816a007a531c58b05e1297e2c582f294bb042c089801e94b3162c17a482386920cdc4114a558a02162a29fc3491035058e0938162819f033c00f4417882e14fa529c2c1003d27de25284a113ed293e2c082f694870a5c521829a84cb3434132838e946b0edc51a4a4d80d63732521c06b041d28fe0ce819b007e168a51dc0c11b3e341251ac3b512dd28b604e8d04944b04ac0d0428185020bda408c3ad1021285600b815091db0acc15588fe91d70194104481184f61f3e16f838e8f8b0ed468347938c9a0f3a3c8c4b10349124e0e7849305dd1e1609584b103451dfe2548eac8ab30acc15582b11252264c4af81cf04ba17f2140c383050115562aa855909c51cb61d7819a8e3f073c12b4717875a076c2adc25d04f5155e2ab855b09c51c5615989288d93126421f462380b2188a363c4ff07e9131e02984c6839b00940e646b1875e3a0a350c39d1ce91a661d68e808d2b00c4729468f8456391a341c2310d051a3602b8dfa857b06dc15e45d78742175a1f5c3a507d51a1603381f083c314040f0467d80663802339c0711c8919b610f8daa8ccb0174336453d896e14f213bc4fd04ed197e0398cb88c6f01246c34625878a3ada2ebc4a71d8d171e1d284a90bf21ad40c2863719ed154625080fb074a06122a3c1f71b450f8e25383e28a7b0f2c06d81ae83f707ec27185b505863402279c2c1091107ee0fd855b1a3d132609184c087bf12b424f84bc80570f7c0d14003813600ac00143c9878e397a09bc13707920c8a249c38306e6073c13d4489852e0a6c04e8e7c89030e6473643eb8952065a1f1c0a9032d0c3e24d84be84ef010413b81e6861b0c3c1b6830c86430144705411b9a86046a175c06301d605a40a840bf831a063c05f421b889616820e5c35f049d00060e5800100ce290c6c880f4829b048c56440cb811e02440bd8250800300045108a4301962c141c4837f125e36440a680f500ca018414a821b00c22a0a10dc0650a8e2bb414587ce839700045104159806a13cc6b2414d9b222532094c0151b11000600080cb8ada2c12036c4f31c550086010878501f61e4a010c10101fa1dfa000c07504362c141c4818906fe01b40008dfd1602104c20a8a2516d236440028021007e01043128ab116362de4216829b09d62a3c02680e3051e1e44065807f0e2e17642eb8b331a8617bc2968cb91a66072c694844105f603dc0968ad08197055c0ac8684817f06e4020801e80032c040368075160a02fc1f48001004200a40138025025237f40654001817e10ac03680bf00020fa410d814d0252010c01f804105d6038c2168a8e829b01b405f8001029a086c5828dfd16661cb40288a8f01c602045c08320800301b4000814d800a3642000c0bf0856000427483eb017e086c3968b81029a0134190838581c60202190c5d70bba33c43458e0b09910536544814d00a21aba000c0bf07d201b4094803f0002038c190842d14f90c8621583e902520104296807309d2086c071814d070a141c344868b1b5a350c2ee8321010610b43464001843602fc1f4812900da00fc02084e900020f8c2eb8cf10bde10ac1f48129008200fc03a838906fe120414d8a1b1a66095c18d852d0d1a01cc6f4868f088232e2240c0c307090f8e1f48129007e010427480010a5a0204026868d08620e166f4814d89261224240848f085a3522000c0050d121a2c6988d430bba0fc40408001009e055c1908aa5029a2ada190c2930d910bae0c58b1b156213ac5bc85070a661a243458d430bba08bc00081cd169e055c51f8ad0852703f40e540cb96362ac427e884f04ee079c1738254817f01b458280cb0526008401480270312063c05f82771c0a2c6a149cd9105d60104002821b04ce0a4c6a1866515d10a4e149865d1bde2be2149c18f0316014c028804d166e2a4414980dc85d7062405e40cb80da086c0c480cb00a6142c1758d91017a00840208267165619946b3840085d7142c10d818905d6364405e8021008601041338b1b09d6386a175c50b00a6086c2e28de88197086c0c48b8f1b2228d405e802100822da41338b1f1bd2351c332406d84362c1407a894d000a012c03680cb00d60e1451682eb14ba008c04085dd0d16381426442eb843603d4065806b070a2c140368a2d07c601a4025894d0a1a14f43508023004a299c529832114e6293c32c86b109ce297c1758a748a7b03d4025894d043602042eb8cf11c160a3410d850d129a35c45c743e381ea012c4a68a6b167a2ea4011871e870b10bc065432194d6294c52e8a79082619ca065c06d0d321594582406d80ea03d403980cb04a60dfc0368389052a012c002821b160a)))) (q (q (ReplayFast.packedGroup 6 0x7fe25483a503fe0faa568c0411c4d2b2600c800b01712b16020803f05dd2aee4e88aab8b32283a547ca7f157602ea53fc00f000a02ea529c1d514a528ee1d7885a938328ec01d82ee90b7043c4e086428d5b11ac64341618d5a058453f46ad90b605841ac86ac95131a746b1485b82c2216c53fca7f12bd2a0e69e819a94ff0ac44f64a6b8b82319a42dc85b0cb70e9c32d45f581b617d2356c929055e257a31dc63b0d59299e0de81bb052d28ee177898103c5157e2af829a945b15e468e858a9443166473349d5875e044c54449c193023954177498b8ad210ca4c0c2ef0a020bca4bdc419086525be3158669084211cc21e491f874639b2488c25104ae019469f490b869601e40b348ff878a33b2476c0fb15c12326294859e916312dc67a485b90b60a944c944458b3210d409584448eff29ac3bf485b82c2257a0ffc5ff03fd16fe56885bf179d211e01f8d988057166421a84b10055208e6cf80051b2504d609a8db69037018403282948abf157c1078294827704ec74b4751875a07644c04303875a076456041fb8152064a0b0c1fb02c20c0c1e189ec890b1214399c0b301451c361d283e28beb157414c45bf846e087465d430383f60c0c4f6450f863236da20bc3a519fd0c0e20b83590605105e0b0837d075a0c0c0e7827b0ade025a12fc10f02f9081e74a841709c50586562825f06b20d6c2df816104ba1c3410385210a1e24a441a8079144217d2386c16104be0d341ac825d0aba290a2faca2317ae340411582df1795143e1d687150a1d16fe0b0855d1a3d143e287808c84bf344c0b041fd857e0c8a0b0c1fb03fa05844f6835b06b20d34475820900de299c3a8416182c22b120ffc6bf0b7d05860fe816104be0eb41ed834d06b20d6c2fa81ff11fe25bc40d88b1024630c410f8571186917d61ed80630be9097e1d683db069a0d641ad87330e1a097c38a875183fe23fc4b7881b116201e40918bc88e1b0eb41ad835907b60764386473387b61a74386c08d0beb07fc3a8416182c212dc0d5425f8ade09f20d5cd5b00d233b20b0c18b03fa0d641a6870d075a0f6c1ad85f502c21d4c41387331a1a0e3c6c7810b033206ac12f8827075a1d4c38688231d8623fc40d846500f22f52399caef14461ccc10e88fe904f0eb408980b50331208e12f8ec308ca0aa448589250b3216846424753811a1c5401c819882c338340fe835906b60cb450981210ea623fc40d885b00f2058407d898a8ea707f41ac81fe8ea323fc40d8079179a087c2b88bd68e672bbc1468569161517d60fe8359069a1c341d683db06b6284c0df838305860b0416f827b04f206ac41185f48357062c0d581a68beb1c342fa81508e1b1ccc154870c8beb0cb474a84070ad6158c61d852f108e165c1d285f5123d1c5601b808c8d730c640d3451d945e08d451e432788f211f4219430383fe264a060c0c11b3e09fa0ffc2a9125107f60fd83ad07aa1d4c3a8897b0a3a23b40e78303057e07f40ff869905de1ae412b84f50e2a232451d80c7178e2a0c54280e5151e0e3c5fb84e3007e15e46c780eb064d1c5615f81cf075a0bbc0fd83d50ea63af438a8465104e2f5403d89d48d7307ec47681cf075a0c0c15f82ef0a3a07f41ea897b0ea61ae448888c91476031c5418a85071e363c084808e9223073c1d682bf05de07ec1ea87531d7a1c5423285c1190d1c560c582bf021233d42438a7e860723b40e7851d075a0f544bd8d330606095c2908d3f00d601bc0d388c9018e2f1c60a80e517ee36f4609841113a90c0e1d683d5138223b40e7851d12f61d443a980650606209c38a88c91476031c0918c0d1556052a38ace0d0d72073c1d68aab159212d438a8cec8d73073c1d68039006e1ae238acec31b1e28b2181c51d00ca1c5447683ad07aa27044bd808b15ea232451d80c7183a30441818c0d02e2305a476c3ad07aa24444bd451d875a0f544bd87510ea62bc40e7824f04a223b44e082bf064a0c8c34c82ef0a3a2aac031857909ea00e400f84e3031e2a3a476c3ad07aa25ec57881cf04a2093c4768827067a311c145828d182231842b0806115322be601b808e91db0eb41ea897b15e2073c128824f0ea6022c0448af5119228ec0638c0f18220a3417f8c19181a158455588ec95eb1d443a98a9495e30eb41ea89118552244256ac06115aa0232576c51d0b3d2b861d28cff0bfe3a4a56dc06101222b5600380dc95a32b44111822117ad2b466258239179905861d2816119fd2a5625b8d5b152a33b2566c1eb06722f92564c06302a12b160fd89ec958300dc13c4a7f875a0e3c53f81111b1d2aee0048150953f0a6c14a852700ca083a533c2091d3e01bc0d348238166299a38bc25704a21c560328d9c8a97097451a453f8a961c5a0fdca1303f614fc38a8ab1104609740e789d1076a0e6468383ad04f615044fb85bc946b0f2c54f4981816a09e229fc53f142523b66c7827a8d7334141c182ee8a7f07ec4768a35069e0eb40e782bf05de03cc1cc8abb0d7217dc155881b130214fc03d816695770d3c15f86990b0227dc2dd4a3583f6208c51a8a6987320f3c32386b5055629a255bcdf11d1634cc1048e9f156b01bc6fa4ab1878e09741d681cf069e07dc13d8d1f0ac20942557c3b5066a0f3a555c2c101d60bba554c3990b752a962e08b14953f157469d4a99839e) (ReplayFast.packedGroup 6 0x25843868856816315a413080b104be15c438f856f07ea099c57f87ad07ee370c5e442618ad2097c130857105be15bc5ea8c17190231f4639898701c60a3c20980990c451eb65ea8c17190231245f38c0c87ef2bf45ea8c17190231f4681828f046e038c3d642df85be02c441383f70ad215c42b78bc885bf02c412f85c10ae2209c1fb8189069a0d641e88dc305be1f345f84b7989661162241c48316f11fce65f85c70fe514b629684e2978b12bc7584b8b978a2f1c0728bf6816315a45f6825f0ade15c41fa80b104be15c45f683f517d62fc412a856f17160ebc2e088ed07a92fc663e8bd5182e31ac20a80e30f652fb62b482610ade15c45c5cbc91716044c05e426184be15c42e0834d06b2370c5ea8c1717ce038c3dd4047808e0fda103c4e304c2081a447cbed111e2fc25f3cca517e2087c5f34ccd8742061263fc2a5129531861558c4f856224ca5f7c8f305621ee241cc37b06e20bc2058c0bd182e31ac5ff8c7d17aa31fc5e2841501610fe61fc8432802f005c00480ba904706e45f7425f8ad2097a396c0b903b239c4562451d8a3a08cc11b8b5a84bf170441c856f0ae210b43968c4f075a0d6c6898e110182208c034825e989f11ac6278d1318c1313e1d683d118c20974627827b03120b7a630c00707ee2f22396c0d1078a343c2358c61130d0b7e1d682df05ce1cb40cc847f1c79313e1d680d304ba388413d8041017130c62cf8460910f221c667841119a92fbe0de827a930f2e2c5e480430171223e2078bee910f104c20a8ccc8f3b126c24c89868f37223c3cd82b30f391e6e443879a8a9b13f42a642c188720b0241ccc4f10720d7406185c1074e2ccc2b8825703aa168c6738643076627e467a846d0e4219e42fc8c3099eb1e643fa8ccb8f9632fe2eb8cb98bf232be33c846c9073313c06185710b820e9c1ad8d0f19ca0dec1d983c507863a7c42d89f90b7e11b439086791126171c41c41fd827e07f21facd4507ea172427f82f497d72fac119823517e12fae5f582371995329610e8237197d313e235856f0ae210b46278c6188d62f24089c11307ed313e05e8b8a988f0d642e04c31914a3ab441f4c138f961f4c15187ee91db0f041e18d32808f01240234113875e044c02181988f1b127c24c87948f031e343dc878111da1ed2608c3af0ee20bcc17881b914b92f7e6088be7042a2f7a608c229043a329242ac8550e450846108845697cb06e45f244dd89a613742a642c18582387a606c04d01c625423cec79d055a223a06ec49d09361fca003c007000a0372487c49d093e126443d47ab8f56243a5f2c1bb049d2f3e0bd846a917722ec1a3833711192f2e2578d34978b038c0708bc4892b109424a84090bca03d25e4cc7317aa31fc6408c7d18d6144420984c709ca08dc6fb4855872e0e541cc88549767019c5d4c03b0121175625785d503451f3e01d8a8685c70b8c3e74ba5895a12f25ccc11102120c623e6c7cd173208641188be697332f7c1128ca48f9b32bc5f88217197d0a0627f858a808f0eb4021804705011e7e3cf87cc96eb01a403581fc910f0ac44434b5f893a2aa23d8c2a512f10a9e15387b0925b127424d89dc8307060c0be844d08c523e6147828b189d1f3644d88ab054a1e823d8c7cd16be1ec447447cd925a23e415787cc854f2dd415344d589aa2e3e266858a94c706e40df84e109a6298a44cc89f1146226444bc4810732341a3cfc79f112e0aac3ce479f85460ac43cf488f911e226c15787a0971731cc5ea8bff18fe31f401180e50b9d2e1e1df87209177223c19d88ba91330cdc44c47b185420a943d849f9893a126c24c89f8970312bc1dc8eae96f3122c219457985e615e44c0467f8ae219fa3dec66108d90a9e15387bd055a1eb25bac2b105560acc4714a5f872a0e643e449819302297a50ac92d074625f2489c00f1429108e2a183a308451eae48983a311d10a9e15182a70f552d7e15482a10f85243e4878e6d1225164626f84d10b2129f61dc88de940f101c23049b9874a17e435a83eb14fa02945af42db8b0e0b6a2cac5951cc20662188c38f06220a52475c5010b1915f62be8a07137115f62c2857c82532da409484e2861702d408681988023005c00880dc825304a400d80dc85330ef418540d981b20a62098c20911d601bc0be40ff826203fa5b8c3c51c1905260a4853c860f0e642de4287850e0c1a09ac319026a007a2bdc5290af519561d5865487af0eac1eb413783ee0d5c09b4b6d820230a216dc39d05b62c625b4c019002603722d7c5990b5d2d7e2a0827c940f161c503457d8b0626c2165c57d08720b2a5acc1f7078e347a324c2bb065e19225a9c01701712d3e2c484a101fa18c25a2cb191a3239da5a0c1d10116095a59ec1b90376094216dc10105b52cde01b80b896670f146884b2f87520f6a570c4a915c10f5e1e0835307ad147e28f84e2965715e475c859e8a8f0f241c1854696370d041e745cd874a2c6a07fc2c50a8d03de07b80ff0b992c9e1018294964b09ec0208b1f89f20792300c6010c9d2b865708d08963717e435a8cff05aa33da58cc39d094604040c24b17895204047474b05876a0f3a580c3a5095217e435a8b008f0b0ef43c24b0187d6345c2de4af58bf20612578c0491c250c2e09584b106163a340d144f589ea163216dcd2305b52b8635e85d30d41)) (q (ReplayFast.packedGroup 6 0x2fcc109850d0a652ef62da8b7f1a2a2dea5d7c9ef06b226f25c7c5b505d12bb62178a9285d30ba4475424983da092458143259cae381413f43018b6a16742cf844105f60c920f6caed160614d40dc84f90a3e2e3c57981ed010a16dc2da8ce909c60c04195c571172d0c0618084110eb10c966be89868603084c2da8b350a320c045bf859d0b3e110422782fb065636946e085e286032cd41c083870b2e0c04192874e971f2bb40428a3d16af15c4525451f8b6e16d41f4851e95db0214298825495cf16dc248838d090e11fc5bf8b6b07d215ea571c5030b6a162a556c5ad148d2a8e2918a44952f169c26a8b6287df10741f74a81882a3922352c413082a2daa351cd4517ed199e5cd8413147107b604282550a6a07b2273cb830822292a0f6c1b9070e0e04191808504aa13e40f685b70b6a33a427183e9070e0e04191875909ce199c5248b9508222dfa333c74f06020c1456744e794562ce42088b34865728e45c2841116dd07b62da8aec810b16d41c08387047a091c04281ed09ce0c8c33388c906560e1c1c08323090e123422c85a086570cac6a2838707020c8c351840f16a216d42d6859f171e2df2351c38707020c8c2da8b550b5a167c5c78b928ccf07b41238af30b562c422d2cb670b562f0a273c03b1c5e091c2d286a509ce07b22d2c08503da351457b840f15f5139e6068b5688ab2e142078b6e83db092c58140858496139c0f68085171107b6273824b19e608f47018b3e810b139c125821319e633c41238b5b047a2cfc2d28add0b6a10b454d828b00ae1a340f680850a0a0bec22a8bae8b4b016c33382ff0cea2e240f68bbd1755139e6798c3d19e2091c10984e70b4a14343518ad91c522d5a351c66d0a1a1a8c5678a81152e2b9c1808da503de2b5c146843115c52a5e1958d6115ad1a8e2868e291b722d941958d6116a9169611e8aee89cf084c11e824709ce1a2469885a50a0a143454b8cde8b4b084c6798cf10b6a1a8c556866d03e60bec5518cbf0a52115622a85a4997f30f41098cf10cea07cc17d85b5197e16942918d61172132fe220844f08062e12551c21319e633c433a824715462a345b084311c062d52551c21319e633c433a8c3d010a2a8c5dd84311ac22e52556c6a3047a33cc61e8aad08022ce2556c23d048e2cc43528cbe952f08f41f4803b0b6e16d40dc8ce909c62cd428081d7169219f455681691b411a8e109823d19e633c42da86a3199e14a419584550b4a0bec59d866d03de0a3454b842f1615333e11e8cfe8d4708f412386a3199e32fc02f85ab172933fe57d805f15dd333e5aa805f16611a8e11e8247199e33fc1c08387064a1adc35186b71a0233d45b24d018d6e0c045d14cff999e08f41238cf319e22bbc3368aa306022a32667c23d048e33cc6788cff199e19b455185ab151933fe11e821319e633c467f81ef15dd33fe11e8cff16960a342188bba99ff0e1c1c0823d048e0c9435b8cf58b562d5a35bc44d02e21ada679c687048e08f4125821309ce2c0a674c5b70b6a06e41f3850309c52ef614584311535139e2db8491071a121c23f81b909ce0fa466a85030af62ef266accd516622d442868d9699ab0fa42db84910b6a0e34243847f037233542bd84e30a4a33a42d58b7e99d337a42d58bba99af2ed46f48b7699ab13f42808cd50a1a16b45a44cd58d5216b45db44e789ce335466f8cd716aa2cc42178d731519337e285850d1671335e3548d9716ee158c5c14cd58b6e16d40dc83e70a06138c2918bbc999f2cc465fc5ab16952ef65de8b651b76169c5b14bbd8b5a2ef2606c5ab17452ef66dd85ab177d139e2738b55172237a42d68b6b1b762e4a273c50b09ce2d843548bb50ade2ef2273c50b1bd214cc2738c0d1a422cd2606cd21181932964978b9c981b36ec5a44bf797122dcc2088a3c97e713a42738b7c97e3146410a868d19e605625f6c065048202425f5c26d1ac92f9e032803b047a02425e4c3ab03312c163258b04978f0cdc5824b879a5a0f7a58dc15b01ce00cc0814ad185d22b4253dc0290472142c6da8d9694cf299c66b4a79885e337a533cbf30822334230ac05f051a19d430a82b4944b014410e8080930f14646c24573883a00bc2b98de292f7048c2d4c3bd0ba911de25484b91a5633da20dcaa90b520f3a1b5c583094a16cc21a84ad0ce219dc33c86690d6a10f42dd85b906d6106c23b455787523822279c2c30aae13ca42dc3cf0fe7192c23647cd87262c6a258ce770b123a62253c39d03091116258844483f7129c0fd4357877a289207fc35701fd0e261ce8ec486ef0e24000854106ee09fa244ca6709111dc61d78a5d0ee20bda3d6c3b7076a25ca396c3a30b751c7e257889485830e6453c410982120b02311c4af095a2372058c5690161125612f87a9097a19dc675878b1abe1f9a16fc0c7170d097e25787a88307346474d40bd8b8e0fac1c18ce8816302f423580b0817b02f41ad85c0817b17042b8818304aa1c7c12f83a707aa0dec476832719f602f42368b8b05be19e20c1c5c1074e0f541c0837b0cb633942b880b104be15bc2318183095612543d685bf0f76188c3968b8a8f5b04c4105816d1be9188e23686230cf1060e67d810f03060c9a396c4b309561cb424a897a8c47216c05e8b8b05bf0b7c3cc43f79d361f0a1fac0c714f50b7e3f987ca84c3) (q (ReplayFast.packedGroup 6 0xe0404141ed8b5a2d9a082c2ed1619021e0fa810500e62e3c0438bad177e142c5f9823f169207b4343829483db08fc5a4805f0a1616d461e84030882167429186591771021e0fa8b11010e04140398081047e07b459f829f157a088c0bc84cd012a0c0410e8a3c853f0a7c5b941ed83da2bbc11fc5b50a560c742cf41ed971e2fcc0398081047e15a4153821f0cb20c045bd84cd03da088c56142a78a1634c43448295843e14ca11fcb8f00e60a5411f89870882168417d82a7043e369211fc23f0cb90a9e30b823f9a6208fa14fc67d0ca230f414f852b1ac22cfa14fc5b50b3a167c220831d130e2cfa14ac10500e6020411182e702f213341b1831d012a0a5451e8b3f043a0c0214aca4b169a0894180408783ea0ffc03980810b6a121c2468b6f17462e3c5d080871572088c266859d1b2a167a043c3ff0b6a123424386c11676021c33e42919232245c2c4890483eb07d40828b03171e35b20fac10503ea33d45cd41f583ea09de0828b0283eb0a4408282770b5607d427480730ad214745b0865917ce2cc213bc51500e602046cb8687187a19942d58acf04ee131c5174291820a07745b94277807636ca0fac59703ea2e3c2d2423f97822e0c0f68ac6844701142a941f59762169c5e04105820a088c04084f90ace01cc2db838b0b6a0e040dc857103ea1c2c2718521052e076e0ed8b4c83eb15c40fa8521043a2d32111c5671615076e14688fa820b2d5c1ff80810922121c2b387cf086501ce08281db1a8a01cc2b884e683eb020471a407380e60cac0edc1db020a01cc35141db820a01cc6a281af8d4a28dc2078a32820b01cc040803b03ea076c58f8af1020a2e2422a809500ca018c56b8b3900c22a4c248848707020e1c0bd81af16a9041604081db15e200ec58f81f500c2018c032809515ee0e041c58295081e2a6c59f8b9b051605ec08241db810202540fa8061090e005403985b7092216d40dc81db04462e2427c823f09c5088e0fa806300e62b5c0328b3900c22a4c0408491090e0e041c381af16aa05ec13b41af835e0cb411182ff06461ebc44680c711ee157421941db83ea0e04031806501020e1c0ed840f053e0cb41918305054e0de41c38ad905222b4a182c379070e2cec59a829182ee0a42153c2ff0446243214fc379070e09dc0bd817716a20a466dd82f284ef01cc6a2845483b707d4030848700e612440ed8b03047f146c219410595ba2cfc1c08387020a2d6a0edc381071607d40308065052a005404085b70b6a06e427181db1a1e0a9a0fac081175101ce0fa815d00e635145b941f580e635142da8b6f03ba14a45bf41dd8b56169c5a88b8f16f9075e2d38bb881ef169c5234073837216d42db83e900e6138c292808503aa1054040838b070203dc5158a45085a0a7c50c8291043e240a07bc081176501ce0ea841500e3140427e84e907c210b407b804b00e201cc0338a1f145628e45208a47143214342158a450a760a440eb831f1491075e0d98575060a132c30f81f481ef1334216850109fa13a41f0837908fe103421581d70076011402081dd147229045238a19148a28740cf8a171a52112c283853b0876107404d8a1f149221e44d6875b00aa15d407b84ca83af1334206842d0a0213f40eb8a39148e112c2d38a4883af0fa4040838b09220de40dc86850126028c13f801f0212077a0eacb0302bb06e427c851e810302040eb823b047e06e4042850103a9013e027815d150107565818b0d0b5a2bca040c08115f502162db85b507d214b2040c081010a075c11f8a3d047628bc2da81d50b5a162c52341d583ae08fc0428081147a08ec51785011559020604081d7047e2c0a041c3d50b8102060eb808119d214ac04185ad0b562b8c5df408383ae0204674852b04762a5c5b240818826142c02981d70476084c2e2808316a22d8c13b81d5039e365c014868b0bba020407280e314c2168c54640838b8a075c04182ed174210040ae8ae50b562efc22783248803104c0298a7a85db16d452a42778b6a23aa041c5c516fa020c0ab815f02ba2acc3098ad2810717145be84130a16014c10984010cc618fc2ef868b01063964354802514ca2ddc55982ed04ed17160eb823b0b8a16b45a845c58426104c28580530b8a186a192c5b50649186e2858d96864b14ac2ce431f8b6a14a2124c5a71691075e0eb8aee843716d446441ed881e19f20ebc3250d0e33c404281ed03ae09241098b8f148e169c5248a3904360bec18f861b143d086e2da821b1a2a28dc70c8a44864b02140f681d70c3a28cc5258c470649187604281d70492143430e8a47147216d42d38a4915da103c51b85298a52112c2ce4aed8426365a30ecb8f03d9075e12481d70c3a104c0288d688c3b075c67886870492084c30e8d4516de10546f48b9f08562e1230ecd4503da2e3c0eb861d0bba0144124821315da2a040ab846a95db2dac5be85a717062dfc10d82e986a617020ebc051049207b410982e9082a104c5c78bbd03ae2bb45b58675175d2bb61f38051037219b433a8bc308562bb25e1c5b709220e34243847f17722e442bd85a717752ef633a832516d62ebe2158b7a864b18dc024838b06f20c92174c1ed0b6a0ba458681ed049235140288bc30d1617743448d3117e60c8410986750a1a07cc17d85a7177a00a46e58a250b0e160c1558bae9787) (ReplayFast.packedGroup 6 0x88e04685570035083e046801b0752020426b80150786347c1118e09041d088e00d808d07523a820acc3c50c4a2ccc687843f03ca1644111801b04ce0f3404083e919b233846638cb5042a1852046c15900360ea41e083d506a61c4c36c8015001a056400d83a907820f541a9808d044e01e4370422799ca16441118bd882b3089c0ac874a844f1dd4200836d0efa06441e6832508a21c0c1e2846d09c619e473987488037006c0ac875883cf0d3471c41e38b061cb20edc277188900be65182270456085465d401b801a134400d81e30802076c0178223001a13440f18c9f188202ec2b887070456323205dcc9f188215bc1368c92805f0d6c755401b805e13c426b84d1001a006c05d864303ce0d7c27780970ae22442017c4f10eea0fc4195862509f20fbc01784ad0ed90cae1f8832b095e0fbc27cc6ed054a1ba21f7c49f005e3ac41f743f187e21b0a278c3c306be0f9c200445d82f605bc22e44ef8756382221dc38b0875139e250843501fa12c2271c015001a339c04680b089970d5468940818ad20202263c47908c111de7378b2e88a31d5c37a86550e05112e65c8388853f1b64154873884470a7c111443f8e9e16643b7443b808a09ea040c0810eb110761d0826f032d10063be802f0de90fce022838b06f209ea1f3c3ab07a902061f3808118e10fc601786d487df1b5475a8726871b1194643432b86561b8a1b6c49d09361d7219dccb7042a3322195c02f0dfd0c964bd86e0864734e4236431d808a385218bcb190cde10fa0acc46b02b10c161a085850732193c31886bf06da1e4a17fc359012d0bde2088bd685330aec199859905310bd619d81eb19790bb6654821d17c10bae1ad8096853f160c14f42e787322aba040c3e918f602042078c90854f073c17a429f8b0a1cfa148c2f702f20bc213bcbdd042e3152125c6790d6a39da122c3c51ca107fe2778bea83fb09ac0ff415985d609dc0fe829f049632c4148824500be0bac13b82a704260f9c6688cdd02b20b9c3048c2119e219d453c424585d607f413b829f048a330a175c571053d0566136815885cf09b45f8429f853e31f216ac47903350a9e14f856d0ade336a14fc291081e0f9c635429187d231ca13bc3e918e6135c268853907ce31f42078c6a83fb0f9c1f481fd110e15c453341fd84ee15c40fe427787ce0fa453342238eca161c3a241fd87d20f9c44741df960a11b20eec65318c9076e26884df0b1500be3ac83e907ce02040178c6918da104c5e88c6b03be11b433c86b519ee076c0bd85ad18ad076e00a800d011d00be3ac8081002a07f4208840f18fa2f5c1118c5d005e02941f58ddb0bf217fc61286790d7e11b467b82d503b900be3ac81fd081e020463e841117ae088c62e8c91002a0034600802f04ee376c717808f184a30d40ab80e703b619e423681de83b7076c2e686570d6a076c67b84f107e509de20e856f1911088e00a800d044507f63ac808107d200540068c75082a2f4c63981fd18b2088e0bd808e83fb134426f858b0eb20fa40408c750b5a31da040c3e9010215c463d408183fa10442b88bdd09a2135c29c856d0426093412582450ace325c6338c4518aa326c276803500be1a5c04041fd87ce15c463841838306175a0fac35103f906d60da81b706dd07b62c1847683c31ef435e41df83ba2d143b041dd8da205843a041db8bf21ad420b843b19ed03562c080f301a9075e2a48a3081bf0c5c6fc407f81be01fa0eac4eb0a65024e5ea80e3182d021e27681ec810b00d41f8408184da089c6b240459a8a0112039c3a51a0e28c2038c17b01250116022808700e22e24043832a80e30754022c045010a10ac5854045810202145d980850a0e0114272807301020e2c1c08071146608dc299868719e2075c13b8b3483af0a341904071810a01142728073010215cc0eb81db142e2b4452380711a621a246f4804f0b4e08fc524407180e6020433e8a1d00e2088a0edc07309ca15cc2a08081046e37a43448d3103b62b4458680730cfa2a9c039808105ce0a420edc07301020e2c1bc827f03c229dc33e8a5105ce39820ebc0730a6214746f4868708a2021428380450a7602040eb854f050a0a3450d8a2a83af020403980451bd202143d980e30d0e1144283853b07160e042a7842d0c0e0a3450d8a8a810b021c57d4045810e01140428b8c82bb169c5c940858ade2e5a022c073010216dc2da81b907d205740228b73174e213c27e8a6d010a138c0178b3f0a0a14945d5828d03ae2ecc51e41d7843a03940288e3714490116215808107160e040228277009f087c577404583b6075c02281f51769011603980811bd21a243458d310bba07d40228029005e29043428a70808b07d4274807301020fc402281e303be13342808bb70cfa2afc5ce82e71a522d74038804f15bd0116039808106f211fc01d80450082290455f819f14e2396407d884283b7021c0dc8b7709fa077457341d787d201cc2db8491071a121c23f81b903b6335c6f484fd010a15ec66a8bbb171e075a0edc68719e206e40ed8bb509fa02145a3866d085a2a820edc68719e2076c040829587160e0413bc6071435076e040838b06f20e0414b81db0ade09fc5a18685051a0c8452041db80e602040ed41f58b6e15320f6c02f07dd041617d844105d5021e13b8105010e07b4043808386f2))))) (q (q (q (ReplayFast.packedGroup 6 0x7427081b9039636342c68429092209b46224429837232dc2148c2e8877093c1ed442984da1222127c1fd037a06fc127838f049e0f540dc81bb14520624269800b003a1384574826d0e0a339c0e58d8d09221634169c4891851093e1d383ab07a62f94169824f037606e42b8802e85a70f4c1d381bb09c206e4169802f09ea06e40dd8443047d0bb62c2843e85a70f4c5f286c4832f029435e85d3032d08fe21482ec83fb0004686843b074e07f40dd81bd037230ec1698719047e30fc2b082a1052e1caa11fc719037206ec61d800b037a007410a826b054231345fd872b0ac208fa169c1b9037630ec26981bd09c2163416985850922070c61f856105420a5c39a42d3837606e46288215188107f61d583a709a613840dc82d30dca1c2438787050b1a16140fe42d387560e9c227800b00322cf405b82d2889f0eac1d3800b003a0f4c6c6844f0d9907f60fe8c40889f134c270858d037236a221dc001087634320e5c1bb0372072a21dc44f07560e9c21d824f8016006405b824f08d10b4e04b856b05a5113e1d5800b003202dc1d384dd09be2cf4169c4e10372300c62f8c3f089e13d438c82d31925137e1d583a7001600740dc835f1b1a300c613844f0911136e2c286f081eb002c0098019031202dc07a44d7837a06fc1d48823126e0e3a268c6d30b0a1b32214c229042a2fa21fcc42907f112c65fc82d317f9110e221843f0e85110e2c2844289231c642c2872489131c6436e80f90dcd11a6384870f09a613842c685851809116e2c28c4088ab1c242c2870e88a306ec0de8b3d0ac20a5a227c26f04d630fa221c5870ec510fe2c1873c88770abc394424f8e0a029c372408b81160744127441783ee3532055c0ab0152215a206c00f000a02e2200c12b066616641de8cf887eb19140d143f1857e0d4417943e9824a17521c5c3c319cd0e16256867086f3192c25e4317895e0fd2069c25d0166034c73f42bd87321c8a04ec4a302020c5a01fc09d007e0032149cced06e20672042c0311a62350c149808480ff01341c24023809a008c03f40e981d20bf415e85f10259000e20b800307d50db61cc8e6d19fa0b9a006c00d19dd0cae00684f2863f00346084319801a1dc2103c00d040d0c060068b9885d3003452e4135801a04d2141c00d05050a7e006850e852b00342aa4281801a1ae213bc00d152909960068a7484a7003418c40cf801a033a124c00d04c908fe00684888437003474a41d5801a3b0a041c00d1b1d007e006801e809f2c540278082835f1284258411b81d605a401c811a82bb351c11740f791a60e8c44e406393ea21dc4d58b4513e1013e1f88277162a01140ae806300ea094c07b8569009e0e2c1c0829711f62bbc1468b0a81ef104c20a8aff0ad215bc57d838b07020a5c027831f01ee07545a540f781ee10b41b640f7808a0e2c1bc827b11c60fa4575406380c62c5413b815d085603dc1c58381052e013c02283791456094c522828d0ade09ec19588e281ef2c540ae85b5090e123403380f7035e05bc0bd845b081a1704266821b06b6163210dc0f71add06be215842d00ce2be40228aef14ae2bac542836d03cd03de58a83790436170470483530129018e07b8b11162a06bc0ae804f15f615a413b82490b4208fc227866708aa018c0b7803d011d08fe243848d08b215bc2e083cd179e08fa124cb1502ba013c57d856906f215bc2e083cd1c120d4c04a823f94562914195861481ef2c540d7829f02ba0e2c1c080f7047e09241408569052e2e44146893285030114590826d0ade2e32124c597162a121c2468249050205ec14a4281808a2c8c1368280853f0de42b7843a852b15bc234829f08c2018c57c4281994a1152124c40f162a057411f804f0b4e15a42e083cd0c2a2ee41408b7a847f2ce420781d5966a0a0412441af82ba06bc57d8aef00be057466f804f162a011411f8599130e198c31f861f0d1619d42b481d5165908fe58a815d009e2714174891a835f013c02281af1456289c5248a3709d60c0432c8aa2835f013c0228b1115de06bc27584e909ca2c744978b28835f2bec18086590a462c2a0aec40114462c540d7843f080208fc0ae8294887f0e2c1c0860705d234ca14ac23f052a11045888afb15fe110c565817308d10a56200843f047e01145758b1115f614240ea8dbf0bc506be200843f047e0a54511891b02bb104c0d78b950502057207bc1af050203da21fc045045608dc5134401848202540bd8afe87e309dc58142818b6a0a021f7c24100e10fa61368b0686db1244243847f091a0a2c54e433f8a160752195c045144e09b4520429f808a0cac14f8b28865709b41358a70864b13b401a826d1da50a7e1378a5a84ef15c458a41e781c2079a113c397093e2f140cb419381f6064a111c00d04fe09ec04e8d40841f00341e3825d057e340c539818f06ee2b1400f8b75164d079e115826b0e6102fe00680bf01e905660ac8bd7043a312a0acc237043e2f32040c10f1d2100363ba800d03c20202094c397178d00360068756811b0e4c19f83ce81031dac240877c80370f040f340158786347a006c01b0752135c2688015001a137c046820f0446167c69f815909ae136c10784df09a204a400a82231a7e020411388f90e71089e00a84d7041e088c69f801b04ce0f3404083e9182a303c60c829f0c29) (ReplayFast.packedGroup 6 0x3514621802718a6008c6478c2b0062010c142828f1932013464a809b17b6038c028409b8046323c6bc805f18c901460118c8f1a8a310c1158c2b006207fc30885dd004e314c0e68683186e31e43398c84809b3514621802718a6008c6478c2b0062010c1478c990a4e0a1411584fb1bfa301c07086290c2217741fe8005007a083469f8bdb04ae073418d8c368087010c5ed80e3009a32546fe81e7180d013611581ff04da0ada021c1e7180e00f40138c5305ca2fb427f8050804730ac0af8c1d023631e401181c718a5008e22f8bdb01c600940268dc71a8a010c6218c07045209ac04d8023019a0a1450d824318ca032c34a860b1cb5008e04d80250bce17a42e58d430bb602bc0e280f90045046e6158dbd180e071c6298d450236310a0e3c027038d057e0af81c79a8a310a038c07118c9057e615802718a636f42168c0718f2046e13580310a2e2f6c11480e500a613dc1218c6505ae032e0af83fb185501460288c6480bf36ec028c5ad1939009e0138bdb00be31e40288c6f08be323c2758215085624bc64c8c95051a09b429d82c1183a19b430b86190d22350c3138dd90a8a07fc0e382b5094a00c4182405180a20b0460e4051806a017c63c802717b6019c10a81c103d2015c0288c07006e10ac64c86750c2e350c0ff8c950ada032c642405180ae017c63c821503e63972013c05118de009c02f8c7902360932036c6af03b90146028805f18f208540368c8f05c619d43368c9908623072171c0270c2e350c31481ff180e37f464a42c180be0a5e2168c78849b10b460e411b8516017c63c8215049a07fc64a811b0ada323a08dc2150a1a10541908cf10235093602881f38c1233c433a81dc80db017c63c842d183a08546de8c0700da07762158c9880db144c6aa405f842a017c0f9806d03ba2f6c2088c6f1b7a301c13580e50ace254464c41dd83e6146402f821503ba31bc01a824d0c2e350c14b424d8cea1a3464c842f183907766ea81f2839310bc64c406d83e6017c10a82c117b601b4637892f1b7a325460381c90c1233c433a8567193101b60f982c117b60ffc10a81dd00da3194126816f01290b0601381f3042a380c304829783fe15b464a41f3991e0a5c0f98e170c510a5e6478519042a07040f48413081e2f6c6378c8503e600f4065862900c2182460e8cf10d1907ce6478c0703e6103c71f8c6e823713ac08d41f389d6146410a8e0302371a1c29941058cda3072036c105185601b43048c85187a261c2208466820b146402f811b0c2e19740f98105130d077663c81dd05f232120eecc37042a0772127c49d0b0a1a9c3274009801200140a84249970e0e22103c34102e900ae1de802a8327128c0c941bf878e0c420dec913151d011e349804683770a5410341638726192209bc33d144103d619e816281ab011417140b786ba294a039c499093a248200ec729016e00741d488230e6e06ec07a83c516d201cc2b182f080e731541458c1e803b1ca40de81b900e6208c2fe83b1003901ce05b87290eaa01cc1b883b30a82035439a872f073212942de86bf0c9a0f3c196834114c61caa06ac2ab0da61b3c1cc84a50b7a1afc32683cf065a0d0453186cc80e7150406a82ab01ea1b4c1d8807281ab06fc0de80010e5e013c09b838f07621baa039c3b70de61504039832d01aa007209bc7350d9602a40eb40f58a82000468681bb15de2c541468563049d02de05b87550e52013c19d40b78e5203d405b83490dbd02de09b8191016d04de26c84d3037606f427081bf0de606241d88823026e0a5c1248563162904de37983b1104615041e383cb058204dc1cc877885831b6c37e86fb0df20b9c25282c10c8d03d639480f5016f06e40de8ac904f20dc405b40f587220ec407a839907261c3c3a1826f86ba298a07ac3b1104615041c880f5016e0f1c09b832d14c609ba09bc7230c8e1d7c3bc86b507a503d61ce81bf0e221c043bc81370e9a03d43b343d3894a0c1a1cec32d0e221c041e5845087230acc36b42f191f20bc21bcc05b0cea32646dc8c8a86770f0c26b42f1981e0a3460c42d38162058208ec39d07c500763a3801d00160474379844309a613842c98b6d0ecd045e269800b003a13840dc811714b109be1a083370e75093e0de81bf16122c2c1c740d5875a035211fc34f082d03560df81b905e2035417741fd893a2d7c0e5cd2b1749065e15d8b4e805704ac015417586f20f3a0a6c4af022b127425e40f5876a225a05bc1bb037a3a22053c0a707861ca439b82a50dad029e02780f507560e9c05381fd0886134c270858d001606e400c80b681eb029c0fe81bd037e0e3c0dc826d15d1029e05381bd002600740df80f506b633941d386dd0e360e3c0c586f70296053207ac0a7039606f40df811501ea0e3a08ac4d309c20eac1e9858d092204540cb870506be0b4a08ac00b003a05d408a4197837606e419d40a78e520f5405381b9037600bc10984d909a614e2053c1fd09a613840dc8391074e0eac3bc80a70dca1c24254858d08aa34240cb823e814f138459e84f5001606e400c80a70dde136c05bc0b7047d029e3a3800b0372006405b823f09a2029c258423f84de09b460541cb83fa093c21d809707560e9c0e5842909a606ec27081b90b1a08fc382826d196d10a60dd81b9092211541368be3043a32aa0e5c4d30016)) (q (ReplayFast.packedGroup 6 0x8de20c8732845f20cc508821f0ffa079c44081ad045e08d61558990845f3aec117855113c108be24e8eb0845727342d082299556008a10fc21f044f28343fe8a0308ca160c0b082238b1e320a10fc21f035a079a10fca1103ce1ff424e83c5132211b433c86b50c9e26dc673821b8552249a0f3c1e7141d084e25781c513c1079e4198a110ffa079c0ff88dd0426188c10a825d093a12fc5c082b30cee030c4938ceb079213244e7421585622572109c1e713d107fe0ff87fc841f089c106c0e1170107fe4c882ab13d107ae15887b083cf283c3fe81e711ba20cc0f58a1083e7193c43041ef960219e20f3c8dd03ce284200dc579003507ae25781eb124e01e40f789cf0246357c19c86050bee05920f7c49d029a19e435a864f036226da0f5c49d12f605344e7867906a61ad4327865b136d079e4c8849d05be1ff20eec1c511ad075e327896483ab3a7c104806f1959029e01380a683a7209c67d8643021e11ec059805300260dec0788056839b0f041a983e68397180c302836f0c720a1a0e4c1cf1371071e1a48174838b39b46958670837717e433c86708373192c5e341b1869a196a0d7c40916f103363bd87730ed203343348cae834f209c01a410b8872050c0858ca682bf0f14021415d879600c40d34135893a072c327411b878a004c6ee411783d60c32066c3e107ca0332082c409011d03ee6358e0f17a903960838056813b161c04e40d98b420062067c3990772106a066c583094210f2065c0790686059a057c1d30a6e095a053c25d06e60b1413d8d0b0082007204dce77035e1af423786610ce102661cc87c51551021e16685850b1e318a042c4af11b500fe01f8085100e0404415408581f203f443a403f90be207c07d89a88017002c01f407f8016083a038c00b04450036005800c80db002c195406580160c6202fc00b0375016e005830080b3002c1744057801604d2029c00b05050146005829e809b002c14a404980160a02021c00b04ed00f60058264806b002c12940318016033a013c00b0435007e00581d4803b002c00f401388f2356a005c01300160074156875480171c440188013006a009c3bc800b069e1d5436f874d06da1d9a01ac4e10ef2134c2c681b905da02ec00e40318062004e00980a680631bcc0dc85c10ef2311400e826b04da075a00cc5990045004e133801c8017134c005801309c200642c5831f022d00b624e8d351ced009e1d7826e804b07e406c4023805a009c647802318de009420a8bdb081e31e40338049190900b60138c8f004631bc012841517b6103c63c842b19320144033802d188600c430b86190d221a6c650856f192a14ec6f18c0703e208f46e78c528063009c647802318de009420a8bdb081e31e40168c4308563214018844d186e0de45f38c528063009c647802318de00942078c790cbe314c2168104805b00c46328025004631bc0138c8f081e31e4642841517b60f840d88035007a05c40bb8c371856039c11782d10c12183c2f68b1b032210b460e802d00aa301c2e18037013202e201ec025004631bc0138c8f081e31e420a8bdb00ce2be4603802d804e323c0118c6f004a103c63c842b193213a40164031804e323c0118c6f004a10545ed840f18f210ac64c8067190a13a40bd8af9180e39e4621802d805a09ac30686270e3a0932014c2d51ab5009601e8c7900a2008c6378027191e13a40128bdb00a632740218d31009a32540438c0700ae14cc34585dd005200c202bc027191e084c11c823118ca2b446214053804e323c0118c6f008634c42d6867d190a3194615817908d501460138c8f0a0e077201ec027191e142c0118c6f004a2f6c11b8c851b2e142c02986870d1630f42ee803c80871a2432e85d9004631bc0128bdb0052009c64782371bd201fc64c8c1d086231e4029850b190a00f62018a8108823742012c02318de009c647803d18a6010c63c850b004a321402880570cba1a246f48c991a36307402c8e2d0805015e0118c6f190a00f4629806500a2377c6158025004e323c2748d311a8619f464e805718ca05ec1ee880f010a310a02bc065004e323c587822f188600ec28084d50639014601e8c53008631e40138c8f0a16008c637823d18860c9464a804d8ade3282012c027191e00941158c42804b00f46298065004e323c01d80251909010e01e8c5300ca009c6478c850086012611580250076310a021c03d18a6010c5f38c428087321401e8c5300ca01246ef8c2b1436370c32f844d0086301c01b83ef18ca389471d4049807a314c11e8c43048231946428065004e323c0118c6f085632646ed8de902ba30aa021c027191e1a3c0ee403d804e323c10f803d18f2010c6b98c1c8087009c647802318de13a401e8c790cb2072201ec043007a3072021c02318de009c64784e900ae01b201ec027191e14340118c6f09d210c464c86af1bd20a3402d8687186e33c40f782fb0d6e3212018c07f0499009e2b88ca0804717240114025842608d40384023804e310c2818d6b0086307414b8bdb0046323c6158025004e310c0188c950b9e039472b8c06806301247024027808630740118c8f1856009c0188c95007a1a246a186291bfa301a01ecbdb191e08ac01e403197b6323c115803103fe350c344803d852e104c19f4027804e314c647803d00be31941208a868087) (q (ReplayFast.packedGroup 6 0x1741d687f3055622b45e382b31152222415f834f039e1a64177858101e6130c2fd85f90cd619e4364846f0ce101fe2a580630fe63af41cb82ab00fe32e41f1407f978e25aa031c4b300660804552846d0cee33ac02e83ad041a09742ae8213078e340c03f8ab10536347c2478351063637cc0314213842609741d6821503d6073c1ae855b0ade319a10ac3ad08d6321c62d856f01620d94123827a840300cc0d6820084270cdc435420d907e0c5c42e41eb8566212a0f4c1e11cd505c624f820e808301046c9403f807e321a03bccb91631018e216846080bb163c2e08c9f1aee170401981eb16262c54255844103d20a142ae8c9b190e11ac7208c7b0a22018c262869f0c7e101403b805d17ba05c461c41e98b1e327c10681e883d717042c781eb03d2327a0f5c54b0066243c23686790d021ad43268ebd0f5a07ac24087cd10c604a44cd41eb83d621ec09489c8841b243c100820f055622d2100c2ab10b904664ff88d281f708043fd409391b622e4470814d101900fe08c8c23007e15c463e80fb18e610242168c170126038457c8bfe81f7103c20980fa84031e643ed8b45100503e607c8201081e0bda100cc75082a2f4a07ccc6918da104c5e8402180421e543c380f90fa9067e1d8801d009604340cf41ff8ae216fa0a3c04b033101260a3804883d707ac55441f3839e17f20f5c64f0732160c5e3899683d3369c4d285831341077e197817483af11ec71141c984be12f433c86b50fde200c24087fa8067170401981c90b8200cc0eb41dd8f461e8424087a683af011c63887f50ff60fb43f841c98b1e07220dbc78b0ff61f6c07e81b6839335dc64f41b790061fec04d87da836711ac76084591a2a120a0cbc9810af210dc23040478d8e011a099c0b30265054673b8830829b03f404d4133816a007a097c47d014504b620582010a5d044e21b857e820702d40e8827c819f120c5bc40c58166014203ac6bd0cc2053202bc6810c9a1f32028c13d0265012e059812e8067062402884af154a015c019804b13f22e0425e80c70cf21a0435a864d00ea0d244bd82bd13a6340c4ca40759062120441b404b93f201d2019c05100ae0ee425781910882055c12189f9032e0b3408781090c8617040598c2d003a012c09e8c3901ce2e0425e8113018a19dc33c868118e2178435a864d0066040c2f585ef02a204b40d981b70eee0cdc0678308832f014402b8075877212bc25e86790d021ad432687cd136612044de4057954a0144257818913be126c25f86770cf233ac35a831712fe01d44148d5f1386340c02b407580a212bc4ef849b097e19dc675831712fe19e435a8aa50312090c03a8cfb0212190c68180b3138600741de81a50aba030c204832680eb277c24d89a70c9e27ba02bc9a713ca39dc4f74051832e014402b80751d7a0d840e4834914d507264128821065e0e4c0ef407580ae2794236867b0ba217dc33c862f1d7a072441489c3067a0b3415d80fd0b0e0d8448581670b620b7448a80750a62070412b41c980a2269a0d3c37d0356020a02bc057032f233446d846d0cf21ad424088e0830304f40c04133826600720afc8031cee1f6a0aec15d0489042e198819680a3042c4138051028f00d40a3801f010608da0aec10b034d015e1218eb706f606a409c80d100ae0394751408187620202065cd59019504be05a801c813332e475a403180622842036c2bb06660b6a018c7fd00ca00c40368241025e257444080990efd04be1d58ea112ba0abc493406d941e01b40188065025e06b431983a903e504be036803100ca1ff4097815d02be26444408317044e0724301415f8c4620f41d281dc82bb094c097c21b132101b6032803100da13bc115406d80ca00c40b1815f09de0ea40f483c30c6639a4750822e80631ff4018806d02ba27a41588853114204bc4ad415d806201b40ae87fd03ae0acc0f5887f124a05842ae8b59136a273419782bb162e280a0f5c49d11ba2f1410683eb1101075e018806d13ce21bc46383a5042505763fe81ff055621644c788af025f12a4107406d8ffa01b410a89e880db283c3fe89e9025e00c403282b3124e188c24e806d097e19e435a824d16bd01b61d8825d021e14fc1ae81cf0ea2341403682ee825f1ff40f5812f006201943fe826705560acc4c788af11fa127425784bf0cf21a0435a864d16be0af42c0832d02ba075a133c0310ffa07fe4f38979118e0c5c675867713ce0534463415d821e0a9a097c9310556251a018c1ad03fd00a61e5825d0762090c014815d0062014c2428cec805304bc083802884cb0c5c6758677095e0c3a129c3a9166509364db85891409090e1d8830a848325741528990847b0d7c1f34235816611ec02b805301e108be12e85690ade290c13d84cd03c907ce0f98b01195d07ce24e883d179607ca113c49d11ba26dc3008316817b17e405e421f9b923ad20f4c1e90ff907e61d181c483d3127446e82df1321079e23c8a3e82ff043c0bf4163821a02d45e440cd8b6a353a001c0cd0005054606685c281d70f0c1d4825d0626344a04cc583140901961138833142208bc0f3821f0ffa0ac411a83cb0ffa127406d853d0a96157409082b30bea28d475f88f103d207e40fb837502a2250c0de800901d60cd404c8163033e160449c832700ca34bc18f4235846a1ff210fc21f13d1) (ReplayFast.packedGroup 6 0x193433c86b5170203240c385b3073216ec15e82890c8215dc16780e8806702a40008033189e1f4a019cebd0162127400080a90066010432386b5060e1f2c2a187f480830a8c02040b18066200a054c0330fdd029e2eb894a813f0eb402e405b87320d2442d401f803e356a027c5b30b120cc415d80fd08e900ce000803300023182020c7c90f060b9c3e0403398fe25fa00acced06fa04bc149400784a2095401d808e800b097400340018066016c00283c304ba0ea4000801506aa04fc27780cd01be009c020855d1a6d0056019805b000a00042ae80151a6d0016002803301ba016c000854b009e02e424a4001800203041bb407f896634cc0538b7880c7200c4dc879880bb1ad4054405b8066016c02e82eb000a00cc05f805d800a00cc02d8b2f07820f1406e849480b700cc02e80cf1a1e0ecc1be837b000a189412f80dd01620c0c25e867719d612cc084803306b60014312825f07521ea403181a5013e016c08780c300fe10240cb40cf8066017400280bf8c4a097c06e87fb097a19e435a815e80c71e6440181ed0ff50176002803301ba01740318ce50929018e02e80bf006600141d4818b096a0f141228ebd1ab606ac1ea8e9f028605743c080630ad60fcc40881a703b202c438a827c80c7018c0ac40bf80660ea402e8359039e339c672837d107209ec26a856b122102f61d284af038902a674280bc814f34cc108405d836e001601980051cd20172045c46b17a901760198005012e0174732808b19360ea41ed83c1078a0ecc55b8c55051a029c061879d0e4222d2053cc1f01c2038c6048bdd0d0a05bc0bd80ce80bb001401983a907b60f041e283b3012e022c02e8c9b156e315414680a701862b545ee821d00e61c8444440a7983e038c04a8bdc80bb00cc00283a907b60f141e0809706b20172051c84b12560fac48e80a91095027e20c847d0916058c6ee805102ee041c0d7819e8117159c01983a9000a027c1ec809f000a00cc05180a70856159404b83a9011611da053c0a30066027c05b862502b203b2051c09f000a3994019409f800a1ab202ec9f900b9001e101809f017e0e3a002c007000a00cc26580a6800b00cc00380d5014e001400ac3a91d42344c319825d0786028c259855d002a370c526846102e6115a002c3a91d4218cc12e83c30abe001411740df840a0632020c25d07520102053c033000e035402780b9014d0356000894d018315042f240b99a2609741d4831501d606fc06f8ec108620052053c0070066344c1e183a90aba0054053810505a60d8a053c23b0ade156a04fc2c7040a029a035c0d504f1018e7318c3a807f0e0c0788082802324ac2e3884a800f00cc003806300220ea4169856f0ae2027c060803f00d6056204fc3c50c4a3af41b183d4811700ec1ad845d03ca01c62678d1c80c7001c01983a90966018c04a86251c1202dc2b785710ad201c4219832709061064045803f187600ec0f28051099e1334618408b86b633ec59b8e1080e31a145d9827c80c7001c01983a9048a0b4c2b8803f02b2286c05b83c11c120f5418d8df11d8100fe38f8073097e19e435a803f1d4e240416f8892807f23d416f888a80232b6c3128094800f00cc1d4803f07aa0f14003856f0ae2054c060400780660ea401f83d506fa001c0e7856f0bf9001e0388063011200cc1d4803f07aa0df4008800709660f041c0837b013e376c751801d046e106473f808b1315027e01f858f0cfd018e01983a9007e0f541be80710022001c1e0814708d6019c2598063086e06ca038c033007e12cc1d483d5078a2e2c057814b0ae20b9421280f913f2233c16f898480230744560400780660ea401f83d5078a027c003801100d215bc038409f806600fc1d483d50172040c25980510832052c717837d1cfe08dc1c0837f0966027c25584530ad20fe20a5c5710ad20954476843281730f541e083c515122e2c2b8856904aa02e4476806f064e2a0a0a3c08f03a200dc13e856b028e1c5c0a5418d8b360ca20a5cd331d810476500811d1379022e22484471a66022c04f41038ae22d0201fc03f00660d7c2354071810601c2024cc1b01c62f6201fc04900660d641af803e81731a74206814a813f12ac05c8d91013d012601983d106b20d4c1af89f90ade040c024805d80ba0b7c049405d80ba2072024c4b31ab6050c02440419a4a010413d4169964a09fa0a5cb530295054e035806104a9051e0e882508273054c5ea410584ba206c048803b158103b6039889505be240a06bc18d01d9032e24e849b105902de6998e9f1d1608241058ab480bb11b433b8ceb00ba12bc6af896312da05344b8405d80ba22b2051c48d05960e3a03fc01d0096028a031c10516f1017645988a7029a202a02dc13d02d2051a023c0fd019612ea019c0470066279443981e913dd011e019805d008e17045898063035a097c58a8d030f1a01fa023c05d008e1704106803300c61e340e4810902ae0eb475e8eb7035204e406b805b006a0dec1be8c39185a076405b80e705223a7c13c842d03e228b462a8c7b03b617cc011420d88d6011a100c3ad039e0d3c54c88470231011e031805d0ff61fc43fa83ed008e31aa03fc4bd0d02193403f4119875a124a03fc79902521f9a031c20100ba0eb403f8063093e083c23686790bf22c0408c420180fe018c24f820f072e)))) (q (q (ReplayFast.packedGroup 6 0x9ca032c03100ca023408d80cb09360b7c609411b8236023415587f480070e9425787210baa12f4696800282370234032892d02360b7c06584af023b1f0c0fc87ea823724b416f87ec80cb017408d404180820cb4032411b80021e7a08ac49d09322362046c05512d101961d6811b0229015602a811f00ba265404688b480ab01744ca88b5095e047402e899500ca25dc065836b12e9000e02a80030309051e09585a8811b12bc49983a30119047e0008ce5023d048e1cc81c480cb22ac257897712fa28540e2405d80ca0174091897f0c4a050e458811e8247048c032c1430002052c03280cb1162168401185991339050e0a180650fb5050e0a1814b02ba1894032803102be12b4759893e828705740a58065028e0d7c0a182a511c9057e152884c82bb019402e89a681331f6c49f809910c9056e4318eb31279052e03280111041051e1e283e682870a8415487be80cb019402e8143078a343a0a1c7ef13de277c4f282a506d6032c4a541378b062112093c011105101960088837024e011c032412790620dac417412590ae22140fc887c823f168401189730b32264202ec11f00ba1f4a091c0111039047e02e8c4f019612b44ca811d873202360e2898c80bb017415587d907320a8c3df80cb095a07143ea405d80ba0aac1db811d0196074c256811f011a1e2a08fc0110f1104761e682ab18250176155880307321e341db80ab01960eb425681c5174a19e4054832d00ba1e5208dc05d0cf104660c381230396068414582890c590416200863b0b5d03d607a8be11966089465440f581ea08641188be881eb331410b8bf481e312cc028846081db168411489d081d7111408f835681d30d44073c2bf1475027621a809c803f12d400f400381ce000a070c599049d02fe24e8306802327e40088047017e27f45008ba50cf21ad424089fa817f00444ef8a01008e00444fe8ba50cf6174407089af13f6160c05f8ce5138d0386023801113fa139c4fd40df84c6016a06cc39507322582055c7cb05461f4a051c58116bd00661c1837505e5004600885c1008e0e32008c047002200c40518047093600640558ce50b4203641e28ce70046166448640d9893603b41b580d906b2196c06f80eb11b5036644a897b121902ae00c84ad097a19ec2fb807901560d2c0b2811b024a22fc0d882a9116902ae09380e0803302ac2d0801913a604d44ce40ab895a12f433c86b50cf617dc05581cd121204d449540ab80f20d2c08d8165024a03c2051c0470062200c1b587fa80c703643f34011808e004405580631102215c25681951109018e65c85d703262562008c49b00c6032c25684bb0cf617dc33c85f90cee1784082801101d221ac09380f501e6046407080a282330bfc1ac856f023103a61f1870d06ce0da409b89d28023018c065849b095a12ec33c85f9020a1ad41d4834d03620afc07482a9002208040e786990a820bbc2c080f30b7207ec4424105820a221409a8864820b1c3408e40638936011c3cc87fd07be19e42fc85d70f961e641ef86790bf21a843ed86770bc20ea43cc880300c62c0402e81cf0fa60cb41a687bb020a1f9a097ce9b0fc9046e0b3816501e6048408d40ed81da238208bc0d9117d04160938599022d03ae1df83e881cb1f7c158894081c70e541c9893481c301e419c8164808f0004019895314020e8c23686790d6a39b44fd4033806606b40708047101903860238001095e20dc0ca8816814f0fdc3f6404788da011c33c86b5000203f202dc3c71b05011e02385c10d59011e082805b0cee33ac2578d5f0002029c33c86b50936073467280e5008e0abc49540a793a606544a2405b88da000433c85f901c21a0432686790bf219dc6758001014e130402d87990562215a053c0e30cf217e400080a681c712bc33c800101c633940754005808a0012053c0a710e5039674d864f127d038e33b867919d617e46af80e2808f1f2449e881511e6011c4ab40338066262401980e481f332e475640e580021fd41528952815b0714468407f83c23a6a019c0330002078407c4033825e11ac01984b3000202b41d588ff1d7a039451f847b00fd04be000849b08da19e435a812f05be03f2097c46d020b19e435a8001020502b623686790bf2000405682a504c1040e4018e9b0f9502b600080ac81fb238474d88a481cb321c624856901c903e64ca8e9b126503c6470864f117103b641b897b13a503ae35a85f901d6221474d885681d7175c225893e81d311b433c881d10ba03a422583a712d103a635a899510ba3a6c753893300ba25a2072c28d1901038e43585d71289038645285d7107d02b66658798815702ac3cc80ad0f95037e4b9897b1169035608680e4819f0d6c0bf408186ba0202065c001006103261e3823e80d7344c12e83c306ee0ea403540c187720fd205fc33d0b5d02e61db83b9116902c60e28830811b127404640a9893a0e640ba408d8732071a020c49f072e05d2019c041015200cc40e88b507721e7425784bf0d021934046867719d6357c33c86b5131225cc4b48995057e065455482bd1266160419683450d32240a054c04112fd016e1cb84c302b61c8a020c9f901520edc020803300b60b7c0008c1280b7016c47040a9925a02a416f87ee815300cc4664041819600cc414880d088220dc1dc84af097e19dc67581a30d02) (ReplayFast.packedGroup 6 0xab448380c1170205d406182a3065a0cdc046854713350306090813f01820cdc4cd407f81be015403f88e081c3126c1f6867108e2107a06fc0df00320e544d789f9014d037e02a88d481b312b410340c9872a029e1dc80a6817b0ac402a80190f5200c43fd83850d0219341dc87cd0fb502b61258384815727bc4f28b45134d015e02b84be8153006449f40a7895e081a02bc3b900ad01ce41f805580aa06b43fd8959054a263202ac055014e18942ac8072814f00c425681ad00ba22c40168085895a274c01d86ab0ce100ee2c3803a80e725fc63f87ee80ab06b463080aa80770ccc2d7401b940a282c4e5833301c10066166801900ba00cc256801b022a12f433c86b501fa02b200dc073059a006402a801b125a0aac06e401b859a008c00c8055006601cc01d8351057e006c25682df02ba047435882a30b0207f43e44073804601cc548890e80e70b34011801900aa0efc00d8033095a110416f85d502ba048401ec463019d00ee01d849901ee1f8415589be80770efc2ea82df00e604ac15187dc803706441668019006612b402e801b00760e8475987a3038a1e9a01dc2cd0032017401e401b893e0b3400c8033095a015401183bf010a0afc1a8803b014e0f7c2ea8679024217e466682a301e604741d3801a814f087c3c8403b893e064401d82df0cf21f1c75487c8810b0efc24f808507be175433c812b0d6a1f9473587e0810b127c16f4073877e0b7c2ea812b0f8101be1d7835d015201147034019835a01cc011806f021e0ebc00c835d010a22fc0d6806f00e6029c00c83af0046043c1ae8085076a226405e8115097a0ac412f40bd879a19e435a82b103b902a61ae83af057e03fc06f813b13aa0072053c073035a008c31980a7119501f60a389c280e700641c580730b82118c643407393f201f405484af097a19e435a82b1004600640398395037204bc07240a98032008c0378a91071612bc25e86790d6a059c4f7407d80fa00641c5894a810b0afc2bc80c880fb12bc4ac896101b20712039c3c700f901be0d6806f114a01bc42b806f12b202f44b0806f835a01cc41f8085074201cc03781ad023d029e74e80a6810b01cc0d688e080e7243c0118073010a18cc1d184af0152071443640a9895e12f433c86b5074616f439685b30cee33ac0c383b9170202a426082ad04d2030c09081370c7a049c17e8110810b12bc25e86810c9a19dc67580230c6621c41ca8b8109820ab406181211092049c5e3886880e701cc48783a1095e12f433c85f90d6a10742de4073921e01cc25784bd074219dc6758b8109820ab406181210372274c093892a80e7008c31989ee80df01bc03984af1d66049203ec1f703e901ce081806e800712bc25e8679030e16cc1d281c5036a000a037c1ad107e06b401e808511c100f6487889f007a1af42e9815e807b20ec73588a280770f7c1c28850803301f40d6801900e6047425787a0803301f403989ef01ce12bc24e84bd0cf21ad433b8ceb004601bc08d812300fa17044a5872d0b0204a4084801902f6321a00cc123021e0ebc4e08eab00320dec01d803d153d04a601887851385048e08783af057e0d444e0411b80fa039c257811b00e621c475989488237039c25781031d66052a088c58310cd040e257810281cf01f40d680230222039c3198e9c8223224c15788a281cf008c0d68633014f23140fc889a80fb029c03e84af14be037407383470f7207143da40a780fa12bc15982b111e6048c477407d879a046a037c02300de0d6c1968155095e044467d8497097a19e435a80e70f5617045ee812900fa029c3f440e7895e12f4340864d01ce0af45f7411182aa12bc011806f06b60cb448784bd0cf21a0435a864d10aa04443d54155804601bc1ad811b835a1e6a088c94b055e1fba073c4af077205d41598a5e80e718cc011406f835a196c07380230b822f7463388bb022205f40908073044208e462a806f192101ce03985d5077a2432088c4af004603cc088810f121e12f433c86810bf21ad4326811b047208b46488e1d1889046e25787ab0236130c158815c81cf196c07340df831e037a073c5c117ba008c07381ad121e1704633879b046612bc25e86790d6a212c4958e6b124504a609487f0802f190c00b8a7f02a9047608e87ec82530acc4ec411b91d2239c09488408047046c00082cd00ca05bc55280231a06119457e40238236032c008802282df046c0658011059a01940d880228237011c08d80110c4620dc40b81f91061059e4a581e313c905964e581f91289057e41f87a91d5a22920a7caf50cf101be0378d50804711042d08d9b0045049e1a7854682370b340d6806580ca33940088033088201740a7880d08821194619812b104903de191878480cb00cc0088127095a20dc1cc80b0806700c4032803301ed040e4b0815f10ad00ce02e808d02ca00cc000849b05be1f2c000849b05be12bc0ae81830bae06ec3fc40338002023402e816509360b7c3e5808d093601740b282df0066190c0528001021e0efc0c3835b074e096c40181030b660e8c2a1811a82cb000423686790d6a03f207bc0f7000212bc4a989fb03f228020afc1ed12b105763cb879503f21e3a0a5c87d03f2215a07bc05d11a902b646980f7015902163bf8eb30b06021208fc7a304be071208dc6b30d7618f431082b914de)) (q (ReplayFast.packedGroup 6 0x10601a8161007700043fb40358002268c00082ab0fad004600087d71332004445b4033806600040b0802b8f4a00ac3f140338002266401588b680070004001802d888222c407640238002284a001c003004602e41a0800114d20052011c01b0002110427780ec8043000455d401b800227b2001c003003300044c9401580022002001c00300020aac4004011818e03aa001ca0b000613bc03f88e0800727ac000c003035a00440118043000600641d6801b002a006c00880230006006412e863300021e6441f887300ea02fc2a081f303d5006e00d80110046000c319880311c205c44f7401b80022212008c01b0022000404c401b805a0084008801b137900b6008800110c90086000801100061f6c43289a702e206b445c401b8006032c1d4801583de0f7a008c0210066004400a8cb9003500460198043005a0044055402180660084021809d026a282a010c033000600540188021003612bc2ff86bf006a0524051403582a220da016c033000600b402183a9013a0f7c0f78a0a8067000443e8885029a02b402188088043032c0218001093e12f433c85f90712129c58c80211d66204a008c3930002243c2568011076a077a00ac2490029006e06580430002243c1c480a50f15005604e883080230004435809d139500060088000800f15c400340018002005440681ad0005005600084af0046208441b839f016100160c4810f06a2381c022805a80030004001802d005223540008043095a000c016802904ba005424d84bf0cf219ec35a85d1000a233447080bf0a82014c45c81f305662252002c02d005218cc27788b911b600ec45f4001802a27e4001802d04ba010c00080050036051c4e9899d073201d42de8541056607cc486401b80360002002c3b10312001200dc3b900e6010a000c02d076206240018001000b034c2ae80048003010c001807d0c66030401680010086006c0568084800b09741e380cd1a3e0814002802704f500563c58003002a00cc31987da8067000c016802904ba0ec402181890fb6200c3f78033021e07f41c38045149d0056001802d0052010c01a80150996027a00ac015000500ce00187db0f52016c07b87e6802b1e2c3fd87ef005a12641c98029014e1ea2001c011000600cc05d4003808200440198003002a2072020c033000611040a1803300060174402809d103100ce0088055008e010440480030066017202ac00300ba011c029c0a90059011e02080471012000c02e80771061011e001805d005a011c06582ab00a5011e016800313de094c02382a91255011e0168001008e032a029c7fb013a1e62023c8b100c50106020800300ba011c09a80308083000c020801505561e2a020c4b713de0f1447f8d5b01a220dc0298243005900ce5a28830800700cc00188b48067000c02a808d0082000c41f8003005a032c24e8135174a00cc45c806f0cf10106001804100ab015404940a391c2053446d4041805a0004065804100060aac46684ef022d023600188e080831ea4001c08d0006010442e40038006023448782de8007023407d87d30f32200c16680110005023604680a28177032c016881c811b011c01889f905be02344ca80ad1319028e023803101ba02ec3fd87d3100600b40568385077e0ec43ed86790baa043c35a812b0fce13bc1f880a30fdd02ee008882f103a09943c54003877e000a00ac0150059011e0238001005902a609a80ca8087032c0164003893a000a01ac1350f4d005601a810701aa0054007804a806b090c021837b0762066411a819a802b12dc086810701aa00d400a40a59d5a2c644ac409f85321f9a04dc0511d4a0072043c479033901ce1c980d88083023403b898c806722e402084ad006501be1ad809e8083233447088b901720102032c10f00dd015e046896680ab0b340324033859a00ca008c1570021013e1cf804e805b01544ac805500ae12bc054802d12c1015e05e80558032015c039809b00aa26cc257858f014a0d7c2778a0b02ca0ccc04340a5875600642ca8a0b014a116a02ac07300aa236a04dc05500e6236c05d84af013502ee03987fa814b26cc0e1892281373acc43e40738932015c02a80730756037c04d88cf095e0b7c33886790d6a247c4c18ea1055e246204dc0df00ae01cc1d584990032163c04d84af05be12e433c862f0d6a247c4de839b0b0e02ec27781c10b2a0b6475089708137006402b807300aa22e42c3809b01e62f2405280c308e2238421188d48187126425c802d0cf2030c469409b8136238206fc05500321ea43ed84af005a200a064c40901e101ce064849901f201cc25780df005a221206fc01903f2056a064c05500321e641d087a9095e03240e287d88193126408084af029e12f203fc07f13a5030607b899c80af015c060894a81870fb44b740c180ae015400c892d0192030c25784bd0cf218ac33486b51d3603044eb40c39196030c46040c980ae015400c88c3133e276c257839b038a2772061ce9b0d7618d435e86610a8603840ca84af118903064f189a507da161c2c7843d08e6108420f82710b82334c31b8cb680ff161c199810480af01fc06084af0936015c064407f818201fc06140c980fe02a2061c01901c624d44a78499014d030603f80bd80aa229203fc0df017a006403f80c109360322060c49b095e06541dc84af072a) (q (ReplayFast.packedGroup 5 0x15400980b30062000c01a81ad1982002c0348ddd003e00a402584970092011c029803b0776096413a804f007a0d640ea8753005611945ef405780aa00c400183c50756002465681e71ab5004e0ce801308f206aa02ac3c51c1a00c40018141028a338c01880030282051401a80571792012c6d8846502720d3402a4057828a00c400180d100b20152009c199033a352c009400d878a23fc0068d5a803f02cc1e280b5003e00c4001804300ab1194000822280a70f141d5818900a623fc6ad80ef001a0e3c23f8ddc80a70f141d58479090e035c6ee404d80860052000c0010af9012600087e2808f00043e840418002274201fc001127500f600087d6806b000441a403380022552015c0010f6d00a600087fe804f000446f40218002220a008c00113e5003e002800f1cd213bc1d88ea10786058c117400f8002003c2c7857d1905003e000800f000a058c00884ef0b1e15f4105807103ca37ac010817b01ea24a2010c001004100460018031000a058c11e835f1cca0dec008809b016615bc70840118002003c00281cd165639941af8003006202242be80150ad215c40088153053900462138048801f00140b1800300620ec42c7800f0022041c01380290096020c69381d702d63a1c7084029801e000c73d8030804f000c0188011020e08f41af837b022606040258d271c2211ec23c8027080e115a007c00f000a163c001803109de058c1d8802904120244015817902e6066c0cc847b0166012c01f80f101360b24203802702d20564017402b801e00140b1809109de082401540298966058c11e835f06f6026c08980b31792349c708816d08f6281c013400f800a000c01881630052003a017c001125100b609e817700ce066c23d84c6801f003c27780b7019211ec6ee817902ee00ae04b800103fe24a2014c003006200142c7823d06be0224057837b0226017c02685350259008601789288023090c1d8819b033203140eb40058002163c2be85c1193d000e00181ad000200440b08011000a000c010806501d100160008011075e000c12e8029000a0584010c2cd006600ea008c0450022110400080ec802313bc008401b80022822008c0230b0a005400d80110562005e000895e80230004001801b00460e7c0148a7d068227dc68385ba80070004001801100ae010c3e8401180220004016401180022824001803500820044220802b0042005c01e402180020d6c08784410b420084687837b010204c402388bd05ea2242023c001018e03ac4e8402b800200aa008c001002226c2020c033008100d62778001000600d40b08014808b00044dd404180020102021c00102c1) (ReplayFast.packedGroup 4 0x2a0004003800300120012001c0150002000c00c801500160aa4017400b800a00340e6800a801b013402280030032008c1cf85b3006a010415d83310035000e001800b802a001e01a800f00260082001c003006a00140038015012a004404540078aba0f5c0fb8353004a001a001c005078615740268015006a00441f38363004a0074005808e8003001400b800506be007c000801907860f9c0064001809a00140018000803f0014001801e800313bc0008023004e1dfc0104027807e00cc5a28856803b00042c78bd8802f00bc00182af002d0026004802680370eec08c401180f60042009cae10045003e02180448007000c2ab800c8007058c1d4800f0006043c3218cfb09de0d6c01880b308fa0424028801d019e05f401680610af20b0c68a829c801b0084020801500860114036801a800b01340024009802a004c1d583c5001212d46ad8133033a11fc0cc8625006a06ac1228ebd0082008c00d810b008a339c0068753005e01e403581d5159a0062009c013003f0a9400b40138012091406d8018801b062402c80a105c1002e01c803717910026018800300aa2dc4489800900ae0eac25b81bd001a0662004c0550062000c1e283ab0016002405a80871ab5002e1e283ab07aa0f1470683ab078a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20859 : (runProg 6 (evenMask 217) (s20859,get4 s20859 0) p20859).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h16 h24 h44 h60 h63 h64 h80 h88 h103 h104 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u120 (R u104 (R u103 Z2059 103) 104) 120)
  have u100 := (R u120 (R u104 (R u103 Z2062 103) 104) 120)
  have u112 := (R u120 (R u104 (R u103 Z2064 103) 104) 120)
  have u72 := (R u120 (R u104 (R u103 Z2066 103) 104) 120)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s20859 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R (R Z4897 u63 63) u72 72) u112 112) u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z972,(R (R (R (R Z5816 u63 63) u102 102) u126 126) u127 127),Z972,Z972⟩,⟨(R Z1788 u39 39),(R (R Z6940 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z3460⟩,⟨⟨Z164,(R (R Z5182 u63 63) u127 127),Z164,Z164⟩,⟨Z1146,Z6108,Z1146,Z1146⟩,⟨(R u109 Z2317 109),(R (R (R Z7470 u16 16) u44 44) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3764⟩,⟨⟨Z478,(R Z5338 u126 126),Z478,Z478⟩,⟨Z1369,(R (R Z6326 u16 16) u80 80),Z1369,Z1369⟩,(R u113 Z2557 113),(R (R Z4250 u63 63) u127 127)⟩,⟨⟨(R Z616 u80 80),(R (R Z5546 u100 100) u112 112),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1492 93),(R Z6566 u64 64),(R u93 Z1492 93),(R u93 Z1492 93)⟩,Z2946,(R Z4735 u72 72)⟩⟩,⟨⟨⟨Z35,(R (R Z4990 u63 63) u127 127),Z35,Z35⟩,⟨Z997,(R (R Z5970 u16 16) u80 80),Z997,Z997⟩,⟨(R Z1946 u40 40),(R (R Z7157 u44 44) u64 64),(R Z1946 u40 40),(R Z1946 u40 40)⟩,Z3531⟩,⟨⟨(R u65 Z232 65),Z5216,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1202 24),Z6156,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u45 Z2335 45),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3825⟩,⟨⟨Z512,(R (R Z5401 u106 106) u126 126),Z512,Z512⟩,⟨Z1406,Z6368,Z1406,Z1406⟩,(R u113 Z2605 113),(R Z4334 u102 102)⟩,⟨⟨(R Z745 u16 16),(R Z5601 u106 106),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1508 29),(R Z6644 u44 44),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R (R Z3048 u124 124) u127 127),(R Z4773 u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5073,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,Z6012,Z1023,Z1023⟩,⟨Z2189,(R (R Z7408 u16 16) u80 80),Z2189,Z2189⟩,Z3596⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R Z5258 u100 100),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨(R u93 Z1286 93),Z6218,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R Z7616 u44 44),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩,Z3881⟩,⟨⟨Z550,(R Z5445 u102 102),Z550,Z550⟩,⟨(R u60 Z1426 60),Z6430,(R u60 Z1426 60),(R u60 Z1426 60)⟩,Z2734,(R Z4452 u112 112)⟩,⟨⟨Z883,(R Z5658 u112 112),Z883,Z883⟩,⟨(R u93 Z1580 93),(R Z6708 u64 64),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R (R (R (R Z3313 u112 112) u124 124) u126 126) u127 127),(R Z4801 u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5121,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1077 93),Z6060,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2241,(R (R Z7440 u16 16) u80 80),Z2241,Z2241⟩,Z3649⟩,⟨⟨(R u24 Z356 24),(R (R (R Z5312 u63 63) u126 126) u127 127),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1336,Z6278,Z1336,Z1336⟩,⟨(R u113 Z2519 113),Z7849,(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R (R Z4120 u63 63) u127 127)⟩,⟨⟨(R Z586 u16 16),(R (R (R Z5508 u63 63) u126 126) u127 127),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1462 u124 124),Z6520,(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u120 Z2867 120),(R (R Z4656 u106 106) u112 112)⟩,⟨⟨Z931,(R Z5732 u106 106),Z931,Z931⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6803,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z3373,(R (R Z4842 u72 72) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4920 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z983,(R (R (R (R Z5846 u63 63) u106 106) u112 112) u127 127),Z983,Z983⟩,⟨(R u103 Z1809 103),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z3488⟩,⟨⟨Z175,Z5194,Z175,Z175⟩,⟨(R u24 Z1151 24),Z6118,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u109 Z2321 109),(R (R Z7474 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3794⟩,⟨⟨Z488,(R (R Z5351 u63 63) u127 127),Z488,Z488⟩,⟨Z1382,(R (R Z6334 u16 16) u80 80),Z1382,Z1382⟩,(R u49 Z2577 49),Z4262⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z5558 u63 63) u102 102) u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1496 93),Z6580,(R u93 Z1496 93),(R u93 Z1496 93)⟩,Z2965,(R (R Z4749 u72 72) u126 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5011 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1001 24),Z5978,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u104 (R u103 Z2008 103) 104),(R (R Z7199 u16 16) u80 80),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,Z3550⟩,⟨⟨Z262,Z5223,Z262,Z262⟩,⟨(R u24 Z1207 24),Z6178,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u45 Z2339 45),Z7498,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3861⟩,⟨⟨Z524,(R (R (R Z5411 u63 63) u112 112) u127 127),Z524,Z524⟩,⟨Z1410,Z6384,Z1410,Z1410⟩,(R u113 Z2615 113),(R (R Z4366 u63 63) u127 127)⟩,⟨⟨(R Z772 u80 80),(R (R Z5610 u100 100) u106 106),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1528 93),Z6658,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u60 Z3056 60),(R (R (R Z4783 u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5086 u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1030,Z6024,Z1030,Z1030⟩,⟨Z2220,(R (R (R Z7416 u16 16) u44 44) u80 80),Z2220,Z2220⟩,Z3616⟩,⟨⟨Z317,(R Z5263 u112 112),Z317,Z317⟩,⟨(R u93 Z1299 93),(R (R Z6234 u16 16) u80 80),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u49 Z2498 49),(R Z7631 u64 64),(R u49 Z2498 49),(R u49 Z2498 49)⟩,(R Z3992 u72 72)⟩,⟨⟨Z557,(R Z5462 u126 126),Z557,Z557⟩,⟨(R u60 Z1432 60),Z6440,(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u120 Z2764 120),(R (R Z4468 u63 63) u127 127)⟩,⟨⟨Z906,(R (R Z5691 u106 106) u126 126),Z906,Z906⟩,⟨(R u93 Z1591 93),(R (R Z6764 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z3320,(R (R Z4811 u72 72) u126 126)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5136 u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1099 24),(R Z6074 u44 44),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R Z7444 u16 16) u80 80),(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,Z3708⟩,⟨⟨(R u1 Z420 1),Z5316,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1348,(R (R Z6294 u16 16) u80 80),Z1348,Z1348⟩,(R u49 Z2525 49),Z4132⟩,⟨⟨Z593,(R (R Z5520 u63 63) u127 127),Z593,Z593⟩,⟨(R u29 Z1469 29),Z6534,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u120 (R u104 Z2874 104) 120),(R (R (R Z4671 u63 63) u106 106) u127 127)⟩,⟨⟨Z936,(R (R Z5742 u63 63) u127 127),Z936,Z936⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6815,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z3385,(R (R Z4850 u72 72) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4957 u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z988,(R (R (R Z5862 u63 63) u126 126) u127 127),Z988,Z988⟩,⟨Z1822,(R (R Z7071 u16 16) u80 80),Z1822,Z1822⟩,Z3495⟩,⟨⟨(R (R Z190 u72 72) u100 100),(R Z5203 u112 112),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1167,Z6134,Z1167,Z1167⟩,⟨(R u109 Z2325 109),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3811⟩,⟨⟨Z499,(R Z5368 u112 112),Z499,Z499⟩,⟨Z1388,(R (R Z6344 u16 16) u80 80),Z1388,Z1388⟩,(R u49 Z2587 49),(R (R Z4310 u63 63) u127 127)⟩,⟨⟨Z671,(R (R Z5576 u63 63) u127 127),Z671,Z671⟩,⟨Z1500,Z6588,Z1500,Z1500⟩,(R (R Z2996 u106 106) u124 124),(R Z4754 u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5041 u63 63) u106 106) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1005,Z5990,Z1005,Z1005⟩,⟨(R u103 Z2022 103),(R (R Z7294 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z3566⟩,⟨⟨Z270,(R Z5230 u112 112),Z270,Z270⟩,⟨(R u24 Z1215 24),Z6194,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u45 Z2395 45),(R (R Z7551 u44 44) u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3868⟩,⟨⟨Z541,Z5425,Z541,Z541⟩,⟨Z1416,Z6408,Z1416,Z1416⟩,Z2628,(R Z4388 u102 102)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5633 u106 106) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1534 93),(R Z6672 u64 64),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z4788 u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5095 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1037 u88 88),Z6036,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2230,(R (R Z7420 u16 16) u80 80),Z2230,Z2230⟩,Z3632⟩,⟨⟨(R u103 Z341 103),(R (R Z5278 u102 102) u106 106),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1321,Z6254,Z1321,Z1321⟩,⟨(R u113 Z2509 113),(R (R Z7753 u44 44) u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R (R Z4032 u72 72) u112 112)⟩,⟨⟨Z562,(R Z5475 u102 102),Z562,Z562⟩,⟨Z1442,Z6496,Z1442,Z1442⟩,(R (R (R Z2811 u39 39) u56 56) u63 63),(R Z4534 u112 112)⟩,⟨⟨Z921,(R (R (R Z5701 u63 63) u112 112) u127 127),Z921,Z921⟩,⟨Z1639,(R (R Z6783 u16 16) u80 80),Z1639,Z1639⟩,Z3333,(R (R Z4821 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5146 u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1114,Z6084,Z1114,Z1114⟩,⟨(R u45 Z2303 45),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3719⟩,⟨⟨Z455,Z5321,Z455,Z455⟩,⟨Z1355,(R (R Z6306 u16 16) u80 80),Z1355,Z1355⟩,(R u49 Z2530 49),(R Z4182 u126 126)⟩,⟨⟨Z600,(R Z5530 u126 126),Z600,Z600⟩,⟨(R u93 Z1484 93),Z6546,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u120 (R u104 Z2883 104) 120),(R (R (R Z4706 u63 63) u112 112) u127 127)⟩,⟨⟨Z959,(R (R (R (R Z5773 u63 63) u100 100) u106 106) u127 127),Z959,Z959⟩,⟨Z1736,(R Z6863 u44 44),Z1736,Z1736⟩,Z3424,(R (R (R (R Z4867 u63 63) u72 72) u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4972 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z993,Z5960,Z993,Z993⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z7078 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z3501⟩,⟨⟨Z194,Z5210,Z194,Z194⟩,⟨(R Z1197 u88 88),Z6146,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z2330 45),(R (R Z7484 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3818⟩,⟨⟨(R Z508 u106 106),(R (R Z5380 u100 100) u126 126),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1393,Z6358,Z1393,Z1393⟩,(R u49 Z2591 49),Z4318⟩,⟨⟨(R Z718 u80 80),(R Z5593 u112 112),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1504 29),(R Z6630 u44 44),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u60 Z3009 60),(R (R (R Z4767 u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5057,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1009,(R Z6004 u44 44),Z1009,Z1009⟩,⟨(R u109 Z2122 109),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3575⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z5246 u63 63) u127 127),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1254,(R Z6208 u44 44),Z1254,Z1254⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),(R Z7581 u44 44),(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,Z3876⟩,⟨⟨Z545,Z5437,Z545,Z545⟩,⟨Z1421,Z6416,Z1421,Z1421⟩,(R (R Z2678 u100 100) u124 124),(R (R Z4420 u63 63) u127 127)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5645 u112 112) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1556 29),Z6692,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R Z3179 u64 64),(R (R Z4797 u72 72) u126 126)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5109,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1042,Z6046,Z1042,Z1042⟩,⟨Z2237,(R (R Z7435 u16 16) u80 80),Z2237,Z2237⟩,Z3639⟩,⟨⟨(R u103 Z345 103),(R (R Z5296 u106 106) u126 126),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1329,(R Z6268 u44 44),Z1329,Z1329⟩,⟨(R u113 Z2514 113),Z7794,(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R (R (R Z4048 u63 63) u72 72) u127 127)⟩,⟨⟨Z567,(R (R (R Z5493 u63 63) u106 106) u127 127),Z567,Z567⟩,⟨Z1450,Z6510,Z1450,Z1450⟩,(R u120 (R u103 Z2819 103) 120),(R (R (R Z4588 u63 63) u100 100) u127 127)⟩,⟨⟨Z926,(R (R (R Z5716 u63 63) u100 100) u127 127),Z926,Z926⟩,⟨(R Z1655 u80 80),(R (R Z6790 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z3352,(R (R Z4836 u72 72) u126 126)⟩⟩,⟨⟨⟨Z158,(R (R Z5158 u102 102) u106 106),Z158,Z158⟩,⟨(R Z1142 u88 88),Z6094,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2313 109),(R (R Z7459 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3759⟩,⟨⟨Z471,Z5329,Z471,Z471⟩,⟨Z1359,(R (R Z6314 u16 16) u80 80),Z1359,Z1359⟩,(R u113 Z2552 113),Z4206⟩,⟨⟨Z607,Z5536,Z607,Z607⟩,⟨(R u93 Z1488 93),Z6554,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2921 113),(R (R (R Z4730 u63 63) u126 126) u127 127)⟩,⟨⟨Z968,(R (R (R Z5800 u102 102) u106 106) u126 126),Z968,Z968⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z6932 u16 16) u80 80),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,Z3452,(R (R (R Z4887 u72 72) u106 106) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R (R Z4903 u63 63) u72 72) u126 126) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z979,(R (R Z5838 u106 106) u112 112),Z979,Z979⟩,⟨Z1789,(R (R Z6941 u16 16) u80 80),Z1789,Z1789⟩,Z3462⟩,⟨⟨Z165,(R (R (R Z5186 u63 63) u112 112) u127 127),Z165,Z165⟩,⟨(R Z1147 u88 88),(R (R Z6110 u16 16) u80 80),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2318 109),(R (R (R Z7471 u16 16) u44 44) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3765⟩,⟨⟨Z480,(R (R Z5339 u63 63) u127 127),Z480,Z480⟩,⟨Z1370,(R (R Z6328 u16 16) u80 80),Z1370,Z1370⟩,(R u113 Z2558 113),(R (R Z4252 u63 63) u127 127)⟩,⟨⟨(R Z617 u80 80),(R (R Z5549 u100 100) u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1493 93),(R Z6568 u64 64),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u60 Z2958 60),(R Z4736 u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4997 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z998,(R (R Z5972 u16 16) u80 80),Z998,Z998⟩,⟨(R Z1948 u40 40),(R (R (R Z7195 u16 16) u44 44) u80 80),(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z3545⟩,⟨⟨Z244,(R Z5220 u126 126),Z244,Z244⟩,⟨(R u24 Z1203 24),Z6164,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u45 Z2336 45),Z7490,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3830⟩,⟨⟨Z518,(R (R (R Z5402 u63 63) u106 106) u127 127),Z518,Z518⟩,⟨Z1407,(R Z6376 u44 44),Z1407,Z1407⟩,(R u113 Z2612 113),(R Z4336 u102 102)⟩,⟨⟨(R Z747 u16 16),(R Z5603 u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1509 29),(R Z6648 u44 44),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R (R Z3050 u124 124) u127 127),(R (R Z4777 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5078 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1024,Z6014,Z1024,Z1024⟩,⟨Z2209,(R (R Z7409 u16 16) u80 80),Z2209,Z2209⟩,Z3613⟩,⟨⟨Z300,(R Z5259 u102 102),Z300,Z300⟩,⟨(R u93 Z1287 93),Z6220,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R (R Z7617 u44 44) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64)⟩,(R Z3980 u72 72)⟩,⟨⟨Z551,Z5448,Z551,Z551⟩,⟨Z1427,Z6432,Z1427,Z1427⟩,Z2754,(R Z4462 u126 126)⟩,⟨⟨Z894,(R (R Z5662 u63 63) u127 127),Z894,Z894⟩,⟨(R u93 Z1581 93),(R Z6712 u64 64),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z3317,(R Z4802 u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5125 u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1082 93),Z6062,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R (R (R Z2289 u100 100) u106 106) u112 112) u124 124),(R (R Z7441 u16 16) u80 80),(R (R (R (R Z2289 u100 100) u106 106) u112 112) u124 124),(R (R (R (R Z2289 u100 100) u106 106) u112 112) u124 124)⟩,Z3651⟩,⟨⟨(R u24 Z359 24),Z5313,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1344,Z6280,Z1344,Z1344⟩,(R u113 Z2521 113),Z4124⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z5509,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R Z1463 u124 124),Z6524,(R Z1463 u124 124),(R Z1463 u124 124)⟩,(R u120 Z2868 120),(R (R Z4666 u106 106) u126 126)⟩,⟨⟨Z932,(R (R Z5736 u106 106) u126 126),Z932,Z932⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6805 u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z3375,(R (R Z4844 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4923,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z984,(R (R (R (R Z5852 u63 63) u106 106) u126 126) u127 127),Z984,Z984⟩,⟨Z1811,Z6956,Z1811,Z1811⟩,Z3489⟩,⟨⟨Z181,Z5195,Z181,Z181⟩,⟨(R u24 Z1154 24),Z6120,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z2322 109),(R (R Z7475 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3799⟩,⟨⟨Z491,(R Z5358 u112 112),Z491,Z491⟩,⟨Z1383,(R (R Z6336 u16 16) u80 80),Z1383,Z1383⟩,(R u49 Z2578 49),(R Z4276 u100 100)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5567 u106 106) u112 112),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1497 93),Z6582,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z4750 u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5014 u100 100) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1002 24),Z5980,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u104 (R u103 Z2009 103) 104),(R (R Z7200 u16 16) u80 80),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,Z3555⟩,⟨⟨Z263,Z5224,Z263,Z263⟩,⟨(R u24 Z1209 24),Z6182,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R (R (R (R Z2381 u102 102) u106 106) u112 112) u126 126),(R Z7500 u64 64),(R (R (R (R Z2381 u102 102) u106 106) u112 112) u126 126),(R (R (R (R Z2381 u102 102) u106 106) u112 112) u126 126)⟩,Z3863⟩,⟨⟨Z531,(R (R (R Z5417 u63 63) u126 126) u127 127),Z531,Z531⟩,⟨Z1411,Z6386,Z1411,Z1411⟩,(R u113 Z2616 113),Z4370⟩,⟨⟨(R Z773 u80 80),(R (R (R Z5616 u63 63) u100 100) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1529 93),Z6660,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u60 Z3061 60),(R Z4784 u72 72)⟩⟩,⟨⟨⟨Z88,(R (R Z5087 u63 63) u127 127),Z88,Z88⟩,⟨Z1031,(R Z6028 u64 64),Z1031,Z1031⟩,⟨Z2223,(R (R Z7417 u16 16) u80 80),Z2223,Z2223⟩,Z3618⟩,⟨⟨Z321,(R Z5266 u126 126),Z321,Z321⟩,⟨Z1304,(R (R Z6236 u16 16) u80 80),Z1304,Z1304⟩,⟨(R u49 Z2505 49),(R Z7712 u44 44),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3994 u72 72)⟩,⟨⟨Z559,(R (R Z5463 u63 63) u127 127),Z559,Z559⟩,⟨(R u60 Z1433 60),Z6444,(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u120 Z2773 120),(R Z4476 u100 100)⟩,⟨⟨Z907,(R (R (R Z5692 u63 63) u106 106) u127 127),Z907,Z907⟩,⟨(R u93 Z1593 93),(R (R Z6779 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z3323,(R (R (R Z4812 u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5137 u63 63) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1107 24),Z6078,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R (R (R (R Z2294 u100 100) u106 106) u112 112) u124 124),(R (R (R Z7446 u16 16) u44 44) u80 80),(R (R (R (R Z2294 u100 100) u106 106) u112 112) u124 124),(R (R (R (R Z2294 u100 100) u106 106) u112 112) u124 124)⟩,Z3710⟩,⟨⟨(R u65 Z434 65),(R Z5317 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1349,(R (R Z6296 u16 16) u80 80),Z1349,Z1349⟩,(R u49 Z2526 49),Z4134⟩,⟨⟨Z594,(R Z5523 u102 102),Z594,Z594⟩,⟨(R u29 Z1471 29),Z6536,(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u120 Z2877 120),(R (R (R Z4672 u63 63) u106 106) u127 127)⟩,⟨⟨Z941,(R (R Z5745 u112 112) u126 126),Z941,Z941⟩,⟨Z1712,(R Z6832 u44 44),Z1712,Z1712⟩,Z3412,(R (R Z4852 u72 72) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4959 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z989,(R (R (R (R Z5868 u63 63) u112 112) u126 126) u127 127),Z989,Z989⟩,⟨Z1828,(R (R Z7072 u16 16) u80 80),Z1828,Z1828⟩,Z3496⟩,⟨⟨(R Z191 u100 100),(R Z5206 u126 126),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1193,Z6136,Z1193,Z1193⟩,⟨(R u109 Z2326 109),(R (R Z7480 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3813⟩,⟨⟨Z502,(R Z5371 u126 126),Z502,Z502⟩,⟨Z1389,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1389,Z1389⟩,(R u49 Z2588 49),(R (R Z4312 u63 63) u127 127)⟩,⟨⟨(R Z693 u16 16),(R (R (R Z5580 u63 63) u112 112) u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1501 29),Z6592,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R (R Z2997 u106 106) u126 126),(R Z4755 u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5046 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1006 24),Z5992,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u103 Z2029 103),(R (R (R Z7300 u16 16) u44 44) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z3569⟩,⟨⟨Z281,(R Z5233 u126 126),Z281,Z281⟩,⟨(R u24 Z1218 24),Z6196,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7554,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3873⟩,⟨⟨Z542,(R (R Z5430 u63 63) u127 127),Z542,Z542⟩,⟨(R u60 Z1417 60),Z6410,(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R Z2651 u56 56),(R Z4404 u112 112)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5637 u63 63) u106 106) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1553,Z6674,Z1553,Z1553⟩,(R u45 (R u29 Z3115 29) 45),(R (R Z4789 u72 72) u100 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5096,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1038 u88 88),Z6038,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2231,(R (R Z7421 u16 16) u80 80),Z2231,Z2231⟩,Z3633⟩,⟨⟨(R u103 Z342 103),(R (R Z5283 u102 102) u126 126),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1322,Z6256,Z1322,Z1322⟩,⟨(R u113 Z2510 113),(R Z7767 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R (R Z4042 u72 72) u126 126)⟩,⟨⟨Z563,(R (R (R Z5480 u63 63) u102 102) u127 127),Z563,Z563⟩,⟨Z1444,Z6498,Z1444,Z1444⟩,(R (R (R Z2812 u39 39) u56 56) u63 63),(R Z4536 u112 112)⟩,⟨⟨Z922,(R (R (R Z5707 u63 63) u126 126) u127 127),Z922,Z922⟩,⟨Z1645,(R (R Z6784 u16 16) u80 80),Z1645,Z1645⟩,Z3337,(R (R (R Z4825 u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5147 u63 63) u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1120,Z6086,Z1120,Z1120⟩,⟨(R u45 Z2306 45),(R (R (R Z7454 u16 16) u44 44) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3733⟩,⟨⟨Z459,(R Z5325 u126 126),Z459,Z459⟩,⟨Z1356,(R (R Z6308 u16 16) u80 80),Z1356,Z1356⟩,(R u49 Z2532 49),(R (R Z4186 u63 63) u127 127)⟩,⟨⟨Z601,(R (R Z5531 u63 63) u127 127),Z601,Z601⟩,⟨(R u93 Z1485 93),Z6548,(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2893,(R (R (R Z4707 u63 63) u112 112) u127 127)⟩,⟨⟨Z960,(R (R (R (R Z5782 u63 63) u100 100) u112 112) u127 127),Z960,Z960⟩,⟨Z1737,(R (R Z6868 u44 44) u64 64),Z1737,Z1737⟩,Z3427,(R (R (R Z4874 u72 72) u102 102) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4974 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z994 24),Z5962,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1930,(R (R Z7079 u16 16) u80 80),Z1930,Z1930⟩,Z3503⟩,⟨⟨(R u1 Z195 1),Z5211,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1198 u88 88),Z6148,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u45 Z2331 45),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3821⟩,⟨⟨(R Z509 u106 106),(R (R (R Z5381 u63 63) u100 100) u127 127),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1394,Z6362,Z1394,Z1394⟩,(R u113 Z2602 113),Z4322⟩,⟨⟨(R Z720 u80 80),(R Z5596 u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1505 29),(R Z6632 u44 44),(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z3045,(R Z4768 u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5058,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1017,Z6006,Z1017,Z1017⟩,⟨Z2156,(R (R Z7398 u16 16) u80 80),Z2156,Z2156⟩,Z3579⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z5247,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u29 Z1255 29),Z6210,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),Z7582,(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,Z3877⟩,⟨⟨Z546,(R Z5438 u112 112),Z546,Z546⟩,⟨(R u60 Z1422 60),(R Z6424 u44 44),(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u49 Z2682 49),Z4422⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5646 u63 63) u112 112) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1564 29),Z6696,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R Z3181 u64 64),(R (R (R Z4798 u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5110 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1044 29),Z6048,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2238,(R (R (R Z7437 u16 16) u44 44) u80 80),Z2238,Z2238⟩,Z3642⟩,⟨⟨(R u103 Z346 103),(R (R (R Z5297 u63 63) u106 106) u127 127),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1330,Z6270,Z1330,Z1330⟩,⟨(R u113 Z2516 113),(R (R Z7822 u44 44) u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z4054⟩,⟨⟨Z568,(R Z5494 u112 112),Z568,Z568⟩,⟨Z1451,Z6512,Z1451,Z1451⟩,(R u120 Z2820 120),(R (R Z4593 u102 102) u106 106)⟩,⟨⟨Z927,(R (R Z5718 u102 102) u106 106),Z927,Z927⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z6791 u16 16) u80 80),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,Z3353,(R (R (R Z4837 u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨Z159,(R (R Z5176 u106 106) u126 126),Z159,Z159⟩,⟨(R Z1143 u88 88),(R Z6098 u64 64),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2314 109),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3760⟩,⟨⟨Z472,(R Z5330 u100 100),Z472,Z472⟩,⟨Z1360,(R (R Z6316 u16 16) u80 80),Z1360,Z1360⟩,(R u113 Z2554 113),(R Z4218 u102 102)⟩,⟨⟨Z611,(R Z5537 u112 112),Z611,Z611⟩,⟨(R u93 Z1489 93),Z6556,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2933 113),(R (R (R Z4731 u63 63) u126 126) u127 127)⟩,⟨⟨Z969,(R (R (R (R Z5801 u63 63) u102 102) u106 106) u127 127),Z969,Z969⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z6933 u16 16) u80 80),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,Z3454,(R (R (R (R Z4888 u63 63) u72 72) u106 106) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4907,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z980,(R (R (R Z5842 u63 63) u106 106) u127 127),Z980,Z980⟩,⟨(R Z1791 u39 39),(R (R Z6943 u16 16) u80 80),(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z3463⟩,⟨⟨Z166,(R (R (R Z5192 u63 63) u126 126) u127 127),Z166,Z166⟩,⟨Z1148,(R (R Z6112 u16 16) u80 80),Z1148,Z1148⟩,⟨(R u109 Z2319 109),(R (R (R Z7472 u16 16) u44 44) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3774⟩,⟨⟨Z483,(R Z5342 u100 100),Z483,Z483⟩,⟨Z1380,(R (R Z6330 u16 16) u80 80),Z1380,Z1380⟩,Z2575,Z4254⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z5550 u63 63) u100 100) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1494 93),(R Z6576 u44 44),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u60 Z2959 60),(R Z4738 u72 72)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5001 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z999,Z5974,Z999,Z999⟩,⟨(R u104 (R u103 Z2004 103) 104),(R (R Z7196 u16 16) u80 80),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,Z3546⟩,⟨⟨Z247,(R (R Z5221 u63 63) u127 127),Z247,Z247⟩,⟨(R u24 Z1204 24),Z6170,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u45 Z2337 45),(R Z7494 u44 44),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3854⟩,⟨⟨Z519,(R Z5403 u112 112),Z519,Z519⟩,⟨Z1408,Z6378,Z1408,Z1408⟩,(R u113 Z2613 113),(R Z4362 u126 126)⟩,⟨⟨(R Z748 u16 16),(R Z5606 u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1510 29),Z6654,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R Z3051 u127 127),(R (R Z4779 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5081 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1025,Z6016,Z1025,Z1025⟩,⟨(R Z2212 u44 44),(R (R (R Z7410 u16 16) u64 64) u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3614⟩,⟨⟨Z302,(R Z5261 u106 106),Z302,Z302⟩,⟨(R u93 Z1292 93),Z6226,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u49 Z2495 49),Z7620,(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R Z3986 u72 72)⟩,⟨⟨Z555,(R (R Z5453 u63 63) u127 127),Z555,Z555⟩,⟨Z1430,Z6434,Z1430,Z1430⟩,(R Z2756 u56 56),(R Z4464 u126 126)⟩,⟨⟨Z904,(R (R (R Z5671 u63 63) u100 100) u127 127),Z904,Z904⟩,⟨(R u93 Z1582 93),(R (R Z6716 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z3318,(R (R Z4804 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5126 u63 63) u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1083 93),Z6064,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R Z7442 u16 16) u80 80),(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,Z3672⟩,⟨⟨(R u24 Z365 24),Z5314,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1345,Z6284,Z1345,Z1345⟩,(R u49 Z2523 49),Z4126⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z5515,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R Z1464 u124 124),Z6528,(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R u120 (R u104 Z2869 104) 120),(R (R Z4668 u106 106) u126 126)⟩,⟨⟨Z933,(R (R (R Z5737 u63 63) u106 106) u127 127),Z933,Z933⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6807,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z3382,(R (R Z4847 u72 72) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4936 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z985,(R (R Z5855 u112 112) u126 126),Z985,Z985⟩,⟨(R Z1815 u100 100),(R (R Z7053 u16 16) u80 80),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z3491⟩,⟨⟨(R Z188 u72 72),Z5196,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u24 Z1155 24),Z6128,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z2323 109),(R (R Z7476 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3800⟩,⟨⟨Z496,(R (R Z5362 u63 63) u127 127),Z496,Z496⟩,⟨Z1384,(R (R Z6340 u16 16) u80 80),Z1384,Z1384⟩,(R u49 Z2579 49),(R Z4296 u112 112)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z5571 u63 63) u106 106) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1498 93),Z6584,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R (R Z2994 u124 124) u126 126),(R Z4752 u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5027 u102 102) u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1003,Z5986,Z1003,Z1003⟩,⟨(R u104 (R u103 Z2010 103) 104),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,Z3563⟩,⟨⟨Z267,(R Z5228 u106 106),Z267,Z267⟩,⟨(R u24 Z1212 24),Z6184,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u45 Z2383 45),Z7516,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3864⟩,⟨⟨Z536,Z5420,Z536,Z536⟩,⟨Z1413,Z6388,Z1413,Z1413⟩,(R u113 Z2617 113),(R Z4384 u100 100)⟩,⟨⟨(R Z774 u80 80),(R (R Z5618 u102 102) u106 106),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1531 93),Z6664,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u60 Z3067 60),(R Z4785 u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5089,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1035,Z6030,Z1035,Z1035⟩,⟨Z2224,(R (R Z7418 u16 16) u80 80),Z2224,Z2224⟩,Z3619⟩,⟨⟨(R Z323 u39 39),(R (R Z5267 u63 63) u127 127),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1307,Z6238,Z1307,Z1307⟩,⟨(R u113 Z2506 113),(R Z7734 u44 44),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3998 u72 72)⟩,⟨⟨Z560,(R (R Z5464 u100 100) u102 102),Z560,Z560⟩,⟨Z1440,(R Z6448 u64 64),Z1440,Z1440⟩,(R (R Z2785 u102 102) u126 126),(R (R Z4510 u63 63) u127 127)⟩,⟨⟨Z908,(R Z5693 u112 112),Z908,Z908⟩,⟨Z1606,(R (R Z6780 u16 16) u80 80),Z1606,Z1606⟩,Z3327,(R Z4815 u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5141 u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1108 24),Z6080,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u45 Z2297 45),(R (R Z7447 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3713⟩,⟨⟨(R u65 Z440 65),(R Z5318 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1353,(R (R Z6298 u16 16) u80 80),Z1353,Z1353⟩,(R u49 Z2528 49),Z4136⟩,⟨⟨Z595,(R Z5525 u106 106),Z595,Z595⟩,⟨(R u29 Z1473 29),(R Z6542 u44 44),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u120 (R u104 Z2878 104) 120),(R Z4688 u126 126)⟩,⟨⟨Z957,(R (R (R Z5746 u63 63) u112 112) u127 127),Z957,Z957⟩,⟨Z1723,(R Z6841 u44 44),Z1723,Z1723⟩,Z3417,(R (R Z4857 u72 72) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4964 u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z990 24),Z5954,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1834,(R (R Z7073 u16 16) u80 80),Z1834,Z1834⟩,Z3498⟩,⟨⟨(R (R Z192 u72 72) u100 100),(R (R Z5207 u63 63) u127 127),(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨(R Z1195 u88 88),(R Z6142 u44 44),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2328 109),(R (R Z7481 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3816⟩,⟨⟨Z506,(R (R Z5372 u63 63) u127 127),Z506,Z506⟩,⟨Z1390,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1390,Z1390⟩,(R u49 Z2589 49),Z4314⟩,⟨⟨(R Z694 u16 16),(R (R (R Z5586 u63 63) u126 126) u127 127),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1502 29),Z6596,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R Z4761 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5050 u63 63) u112 112) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1007 24),Z5994,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u45 Z2084 45),(R (R Z7301 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3572⟩,⟨⟨Z290,(R (R Z5234 u63 63) u127 127),Z290,Z290⟩,⟨(R (R u24 Z1223 24) u56 56),Z6198,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨(R u109 Z2421 109),Z7564,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3874⟩,⟨⟨Z543,(R Z5434 u102 102),Z543,Z543⟩,⟨Z1419,Z6412,Z1419,Z1419⟩,(R u120 Z2661 120),(R Z4414 u126 126)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5638 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1554 29),Z6676,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u109 (R u93 Z3150 93) 109),(R (R Z4792 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5100 u126 126),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1040 u88 88),(R (R Z6042 u16 16) u80 80),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2235,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2235,Z2235⟩,Z3635⟩,⟨⟨Z343,(R (R (R Z5284 u63 63) u102 102) u127 127),Z343,Z343⟩,⟨Z1323,Z6258,Z1323,Z1323⟩,⟨(R u113 Z2512 113),(R Z7776 u44 44),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R (R Z4044 u72 72) u126 126)⟩,⟨⟨Z564,(R (R Z5489 u106 106) u112 112),Z564,Z564⟩,⟨Z1445,Z6500,Z1445,Z1445⟩,(R u120 (R u103 Z2816 103) 120),(R (R Z4550 u63 63) u127 127)⟩,⟨⟨Z923,(R (R Z5712 u100 100) u112 112),Z923,Z923⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R (R Z6786 u16 16) u44 44) u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,Z3339,(R (R Z4831 u72 72) u106 106)⟩⟩,⟨⟨⟨Z141,(R (R Z5150 u100 100) u106 106),Z141,Z141⟩,⟨Z1127,Z6090,Z1127,Z1127⟩,⟨(R u45 Z2308 45),(R (R Z7455 u16 16) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3756⟩,⟨⟨Z460,Z5327,Z460,Z460⟩,⟨Z1357,(R (R Z6310 u16 16) u80 80),Z1357,Z1357⟩,(R u113 Z2550 113),(R (R Z4188 u63 63) u127 127)⟩,⟨⟨Z605,(R Z5533 u102 102),Z605,Z605⟩,⟨(R u93 Z1486 93),Z6550,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2895 49),(R (R (R Z4708 u63 63) u112 112) u127 127)⟩,⟨⟨Z962,(R (R (R (R Z5788 u63 63) u100 100) u126 126) u127 127),Z962,Z962⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),Z6871,(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,Z3433,(R (R (R (R Z4875 u63 63) u72 72) u102 102) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4978 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z995 24),Z5964,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1943,(R (R Z7080 u16 16) u80 80),Z1943,Z1943⟩,Z3505⟩,⟨⟨(R u65 Z221 65),(R Z5213 u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1199 u88 88),Z6150,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u45 Z2332 45),(R (R Z7486 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3823⟩,⟨⟨(R Z510 u106 106),(R (R (R Z5389 u63 63) u102 102) u127 127),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1395,Z6364,Z1395,Z1395⟩,(R u113 Z2603 113),(R Z4332 u100 100)⟩,⟨⟨(R Z721 u80 80),(R (R Z5597 u63 63) u127 127),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1506 29),(R Z6636 u44 44),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R (R Z3046 u124 124) u127 127),(R Z4769 u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5067,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1018,Z6008,Z1018,Z1018⟩,⟨(R Z2157 u44 44),(R (R Z7405 u16 16) u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3589⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z5253 u112 112),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1278,Z6212,Z1278,Z1278⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z7586,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3878⟩,⟨⟨Z547,(R Z5441 u126 126),Z547,Z547⟩,⟨(R u60 Z1423 60),Z6426,(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u113 Z2708 113),(R Z4442 u106 106)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5652 u63 63) u126 126) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1565 29),(R Z6700 u64 64),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R Z3182 u64 64),(R Z4799 u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5114 u63 63) u127 127),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1070 93),Z6050,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2239,(R (R Z7438 u16 16) u80 80),Z2239,Z2239⟩,Z3644⟩,⟨⟨(R Z347 u72 72),(R (R Z5302 u63 63) u127 127),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1331,Z6272,Z1331,Z1331⟩,⟨(R u113 Z2517 113),(R (R Z7826 u44 44) u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z4062⟩,⟨⟨Z573,(R (R Z5498 u63 63) u127 127),Z573,Z573⟩,⟨Z1453,Z6516,Z1453,Z1453⟩,(R u120 (R u103 Z2823 103) 120),(R (R Z4616 u102 102) u126 126)⟩,⟨⟨Z929,(R (R Z5723 u102 102) u126 126),Z929,Z929⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,Z3357,(R Z4838 u72 72)⟩⟩,⟨⟨⟨Z160,(R (R (R Z5177 u63 63) u106 106) u127 127),Z160,Z160⟩,⟨(R Z1144 u88 88),Z6102,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2315 109),(R (R (R Z7468 u16 16) u44 44) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3762⟩,⟨⟨Z475,Z5334,Z475,Z475⟩,⟨Z1363,(R (R (R Z6322 u16 16) u44 44) u80 80),Z1363,Z1363⟩,(R u113 Z2555 113),(R Z4246 u126 126)⟩,⟨⟨(R Z612 u80 80),(R Z5540 u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1490 93),Z6560,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2939 113),(R (R (R Z4732 u63 63) u126 126) u127 127)⟩,⟨⟨Z970,(R (R (R Z5806 u63 63) u102 102) u127 127),Z970,Z970⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z6935 u16 16) u80 80),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,Z3456,(R (R (R Z4893 u63 63) u72 72) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4911 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z981,(R (R (R Z5845 u106 106) u112 112) u126 126),Z981,Z981⟩,⟨(R u103 Z1808 103),(R (R Z6944 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z3467⟩,⟨⟨Z167,Z5193,Z167,Z167⟩,⟨(R u24 Z1149 24),Z6114,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u109 Z2320 109),(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3793⟩,⟨⟨Z486,(R Z5350 u126 126),Z486,Z486⟩,⟨Z1381,(R (R Z6332 u16 16) u80 80),Z1381,Z1381⟩,(R u49 Z2576 49),Z4256⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5552 u102 102) u106 106),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1495 93),Z6578,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u60 Z2962 60),(R (R Z4744 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5007 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1000 24),Z5976,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u104 (R u103 Z2007 103) 104),(R (R Z7197 u16 16) u80 80),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,Z3547⟩,⟨⟨Z261,Z5222,Z261,Z261⟩,⟨(R u24 Z1206 24),(R (R Z6176 u16 16) u80 80),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u45 Z2338 45),Z7495,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3860⟩,⟨⟨Z522,(R (R Z5407 u63 63) u127 127),Z522,Z522⟩,⟨Z1409,Z6382,Z1409,Z1409⟩,(R u113 Z2614 113),(R Z4364 u126 126)⟩,⟨⟨(R Z771 u80 80),(R (R Z5607 u63 63) u127 127),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1527 93),Z6656,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u60 Z3054 60),(R (R Z4782 u72 72) u126 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5083 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1029,Z6020,Z1029,Z1029⟩,⟨Z2217,(R (R Z7412 u16 16) u80 80),Z2217,Z2217⟩,Z3615⟩,⟨⟨Z308,Z5262,Z308,Z308⟩,⟨(R u93 Z1293 93),(R Z6232 u64 64),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u49 Z2497 49),Z7630,(R u49 Z2497 49),(R u49 Z2497 49)⟩,(R Z3990 u72 72)⟩,⟨⟨Z556,Z5458,Z556,Z556⟩,⟨(R u60 Z1431 60),Z6436,(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R Z2757 u56 56),(R (R Z4466 u63 63) u127 127)⟩,⟨⟨Z905,(R (R (R Z5679 u63 63) u102 102) u127 127),Z905,Z905⟩,⟨(R u93 Z1590 93),(R (R Z6733 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z3319,(R (R Z4806 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5131 u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1095,Z6066,Z1095,Z1095⟩,⟨(R (R (R Z2292 u100 100) u106 106) u124 124),(R (R (R Z7443 u16 16) u64 64) u80 80),(R (R (R Z2292 u100 100) u106 106) u124 124),(R (R (R Z2292 u100 100) u106 106) u124 124)⟩,Z3675⟩,⟨⟨(R u1 Z408 1),Z5315,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1347,Z6288,Z1347,Z1347⟩,(R u49 Z2524 49),Z4130⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z5516 u112 112),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u29 Z1468 29),(R Z6532 u64 64),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u120 (R u104 Z2872 104) 120),(R (R (R Z4670 u63 63) u106 106) u127 127)⟩,⟨⟨Z934,(R Z5738 u112 112),Z934,Z934⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6811 u44 44),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z3384,(R (R (R Z4848 u63 63) u72 72) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4942 u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z986,(R (R (R Z5856 u63 63) u112 112) u127 127),Z986,Z986⟩,⟨Z1821,(R (R Z7069 u16 16) u80 80),Z1821,Z1821⟩,Z3493⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z5197,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨(R u24 Z1158 24),Z6130,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z2324 109),(R (R Z7477 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3810⟩,⟨⟨Z497,(R Z5366 u106 106),Z497,Z497⟩,⟨Z1385,(R (R Z6342 u16 16) u80 80),Z1385,Z1385⟩,(R u49 Z2586 49),(R Z4306 u126 126)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5572 u112 112),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1499 93),Z6586,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R (R (R Z2995 u106 106) u124 124) u126 126),(R Z4753 u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5028 u63 63) u102 102) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1004,Z5988,Z1004,Z1004⟩,⟨(R u104 (R u103 Z2013 103) 104),(R Z7291 u64 64),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,Z3564⟩,⟨⟨Z268,Z5229,Z268,Z268⟩,⟨(R u24 Z1213 24),Z6190,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u45 Z2386 45),(R Z7546 u44 44),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3866⟩,⟨⟨Z539,(R Z5422 u102 102),Z539,Z539⟩,⟨Z1414,Z6394,Z1414,Z1414⟩,Z2626,(R Z4386 u102 102)⟩,⟨⟨Z776,(R (R (R Z5624 u63 63) u102 102) u127 127),Z776,Z776⟩,⟨(R u93 Z1532 93),Z6668,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z4787 u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5093 u102 102),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1036 u88 88),Z6034,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2225,(R (R Z7419 u16 16) u80 80),Z2225,Z2225⟩,Z3620⟩,⟨⟨Z340,(R (R (R Z5276 u63 63) u100 100) u127 127),Z340,Z340⟩,⟨Z1311,Z6252,Z1311,Z1311⟩,⟨(R u113 Z2508 113),(R Z7748 u44 44),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R (R Z4014 u72 72) u102 102)⟩,⟨⟨Z561,(R (R Z5474 u102 102) u106 106),Z561,Z561⟩,⟨Z1441,Z6494,Z1441,Z1441⟩,(R (R Z2810 u39 39) u56 56),(R (R Z4512 u63 63) u127 127)⟩,⟨⟨Z920,(R (R Z5697 u63 63) u127 127),Z920,Z920⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z6782 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z3328,(R (R Z4816 u72 72) u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5142,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1111 24),Z6082,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u45 Z2302 45),(R (R Z7451 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3715⟩,⟨⟨(R u65 Z446 65),(R Z5320 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1354,(R (R Z6300 u16 16) u80 80),Z1354,Z1354⟩,(R u49 Z2529 49),Z4138⟩,⟨⟨Z599,(R Z5527 u112 112),Z599,Z599⟩,⟨(R u29 Z1483 29),(R Z6544 u44 44),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u120 (R u104 Z2880 104) 120),(R (R Z4692 u63 63) u127 127)⟩,⟨⟨Z958,(R (R (R Z5752 u63 63) u126 126) u127 127),Z958,Z958⟩,⟨Z1735,(R Z6849 u44 44),Z1735,Z1735⟩,Z3422,(R (R (R Z4858 u63 63) u72 72) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4965 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z992,Z5956,Z992,Z992⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R (R Z7075 u16 16) u44 44) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z3500⟩,⟨⟨(R (R Z193 u72 72) u100 100),Z5208,(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨(R Z1196 u88 88),(R Z6144 u44 44),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2329,(R (R (R Z7482 u16 16) u64 64) u80 80),Z2329,Z2329⟩,Z3817⟩,⟨⟨(R Z507 u106 106),(R (R Z5375 u100 100) u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1391,Z6350,Z1391,Z1391⟩,(R u49 Z2590 49),Z4316⟩,⟨⟨(R Z695 u16 16),(R Z5591 u106 106),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1503 29),(R Z6600 u64 64),(R u29 Z1503 29),(R u29 Z1503 29)⟩,Z2999,(R (R Z4766 u72 72) u126 126)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5056 u63 63) u126 126) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1008 24),Z5996,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u109 Z2121 109),(R (R Z7305 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3574⟩,⟨⟨(R Z294 u72 72),(R Z5242 u112 112),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R u24 Z1224 24) u56 56),(R Z6206 u44 44),(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z7565 u64 64),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3875⟩,⟨⟨Z544,(R Z5436 u106 106),Z544,Z544⟩,⟨(R u60 Z1420 60),Z6414,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u120 Z2667 120),(R (R Z4418 u63 63) u127 127)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5642 u63 63) u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1555 29),Z6680,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u109 (R u93 Z3151 93) 109),(R (R Z4794 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5101 u63 63) u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1041 u88 88),(R (R Z6044 u16 16) u80 80),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2236,(R (R Z7434 u16 16) u80 80),Z2236,Z2236⟩,Z3637⟩,⟨⟨(R u103 Z344 103),(R Z5292 u106 106),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1327,Z6260,Z1327,Z1327⟩,⟨(R u113 Z2513 113),(R (R Z7781 u44 44) u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R (R (R Z4046 u63 63) u72 72) u127 127)⟩,⟨⟨Z565,(R (R Z5492 u106 106) u126 126),Z565,Z565⟩,⟨Z1447,(R Z6508 u44 44),Z1447,Z1447⟩,(R u120 Z2817 120),(R (R Z4552 u63 63) u127 127)⟩,⟨⟨Z924,(R (R Z5715 u100 100) u126 126),Z924,Z924⟩,⟨(R Z1654 u88 88),(R (R Z6787 u16 16) u80 80),(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z3351,(R (R Z4833 u72 72) u112 112)⟩⟩,⟨⟨⟨Z148,(R (R (R Z5156 u63 63) u100 100) u127 127),Z148,Z148⟩,⟨Z1140,Z6092,Z1140,Z1140⟩,⟨(R u45 Z2312 45),(R (R Z7458 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3758⟩,⟨⟨Z465,Z5328,Z465,Z465⟩,⟨Z1358,(R (R Z6312 u16 16) u80 80),Z1358,Z1358⟩,(R u113 Z2551 113),Z4194⟩,⟨⟨Z606,(R Z5535 u106 106),Z606,Z606⟩,⟨(R u93 Z1487 93),Z6552,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2902 49),(R (R (R Z4729 u63 63) u126 126) u127 127)⟩,⟨⟨Z967,(R (R (R Z5797 u102 102) u106 106) u112 112),Z967,Z967⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R Z6886 u16 16) u80 80),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,Z3434,(R (R (R Z4884 u72 72) u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4981 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z996 24),Z5968,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1945 u40 40),(R (R (R Z7081 u16 16) u64 64) u80 80),(R Z1945 u40 40),(R Z1945 u40 40)⟩,Z3506⟩,⟨⟨(R u65 Z227 65),(R Z5215 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1200,Z6154,Z1200,Z1200⟩,⟨(R u45 Z2333 45),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3824⟩,⟨⟨(R Z511 u106 106),(R (R Z5398 u106 106) u112 112),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1396,Z6366,Z1396,Z1396⟩,(R u113 Z2604 113),(R Z4333 u102 102)⟩,⟨⟨Z722,(R Z5599 u102 102),Z722,Z722⟩,⟨(R u29 Z1507 29),(R Z6640 u44 44),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R (R Z3047 u124 124) u127 127),(R Z4770 u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5072 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1019,Z6010,Z1019,Z1019⟩,⟨(R Z2159 u44 44),(R (R Z7406 u16 16) u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3591⟩,⟨⟨(R Z298 u102 102),(R (R Z5257 u63 63) u127 127),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u93 Z1281 93),Z6216,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z7612 u44 44),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3879⟩,⟨⟨Z548,(R (R Z5442 u63 63) u127 127),Z548,Z548⟩,⟨Z1425,Z6428,Z1425,Z1425⟩,Z2731,(R Z4444 u106 106)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5656 u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1567 29),Z6704,(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z3183,(R Z4800 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5117 u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1076 93),Z6058,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2240,(R (R Z7439 u16 16) u80 80),Z2240,Z2240⟩,Z3645⟩,⟨⟨Z354,(R (R (R Z5306 u63 63) u112 112) u127 127),Z354,Z354⟩,⟨Z1335,Z6276,Z1335,Z1335⟩,⟨(R u113 Z2518 113),(R (R Z7829 u44 44) u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R (R Z4118 u63 63) u127 127)⟩,⟨⟨Z579,(R (R (R Z5502 u63 63) u112 112) u127 127),Z579,Z579⟩,⟨Z1456,Z6518,Z1456,Z1456⟩,(R u103 Z2832 103),(R (R (R Z4618 u63 63) u102 102) u127 127)⟩,⟨⟨Z930,(R (R (R Z5724 u63 63) u102 102) u127 127),Z930,Z930⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6799 u44 44),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,Z3359,(R (R Z4840 u72 72) u102 102)⟩⟩,⟨⟨⟨Z162,(R Z5178 u112 112),Z162,Z162⟩,⟨(R Z1145 u88 88),Z6106,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2316 109),(R (R (R Z7469 u16 16) u44 44) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3763⟩,⟨⟨Z476,(R Z5335 u112 112),Z476,Z476⟩,⟨Z1368,(R (R (R Z6324 u16 16) u44 44) u80 80),Z1368,Z1368⟩,(R u113 Z2556 113),(R Z4248 u126 126)⟩,⟨⟨(R Z614 u80 80),(R (R Z5541 u63 63) u127 127),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1491 93),Z6564,(R u93 Z1491 93),(R u93 Z1491 93)⟩,Z2942,(R Z4733 u72 72)⟩,⟨⟨Z971,(R (R (R (R Z5810 u63 63) u102 102) u112 112) u127 127),Z971,Z971⟩,⟨Z1765,(R (R (R Z6939 u16 16) u44 44) u80 80),Z1765,Z1765⟩,Z3458,(R (R (R Z4896 u72 72) u112 112) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20859 ok20859)
