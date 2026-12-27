import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s36176 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277079) (lf 140750642348100) (lf 57349)) (node (lf 855771350710796430) (lf 14362001475) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953559221) (lf 7527082324569524437036) (lf 12953559221) (lf 12953559221)) (node (lf 6510321749) (lf 78074720927756) (lf 6510321749) (lf 6510321749))) (node (node (lf 7305658333200028598407) (lf 3211591) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11342749833) (lf 109960827043856) (lf 11342749833) (lf 11342749833)) (node (lf 98531217821732469624815622) (lf 7527136373262611120182) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449944167) (lf 9932767252) (lf 7449944167) (lf 7449944167))) (node (node (lf 7527046286980976582794) (lf 3449251) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11745468585) (lf 16107044888) (lf 11745468585) (lf 11745468585)) (node (lf 59928820162573) (lf 972862740790706184) (lf 59928820162573) (lf 59928820162573)) (node (lf 1067481769849749676) (lf 108862791794726) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 98966046916740) (lf 13087522846) (lf 98966046916740) (lf 98966046916740)) (node (lf 65424633159703) (lf 7379481342685233922078) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254343) (lf 1044953871208480856) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880247) (lf 7969741127546529169444) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1335435) (lf 3473695) (lf 140751984590928) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 1080943082922508304) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581247) (lf 11543412780) (lf 1581247) (lf 1581247)) (node (lf 1585320401457348696) (lf 129751768203276) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 110510650499205) (lf 3391829) (lf 110510650499205) (lf 110510650499205)) (node (lf 11611234443) (lf 783713199668314136) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745223) (lf 123157516910646) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781927) (lf 8560181044298291658772) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731956871) (lf 89620801110040) (lf 9731956871) (lf 9731956871)) (node (lf 12953395345) (lf 8855193845887406506012) (lf 12953395345) (lf 12953395345)) (node (lf 1062970472097464460) (lf 1044920335634071572) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040911023) (lf 16376070260) (lf 16040911023) (lf 16040911023))) (node (node (lf 84023517546408279781031942) (lf 963864889196724268) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135801968418983) (lf 7896071241543333707806) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164807) (lf 9002677715489687502856) (lf 135804116164807) (lf 135804116164807)) (node (lf 17249001663) (lf 1153030367264423972) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 9463472261) (lf 3375405) (lf 9463472261) (lf 9463472261)) (node (lf 30239724199943) (lf 7895918111459421437968) (lf 30239724199943) (lf 30239724199943)) (node (lf 12953559225) (lf 105564793733166) (lf 12953559225) (lf 12953559225)) (node (lf 1876131) (lf 1044936278015803404) (lf 1876131) (lf 1876131))) (node (node (lf 1155085) (lf 3440993) (lf 1155085) (lf 1155085)) (node (lf 15906218155) (lf 864786790262095896) (lf 15906218155) (lf 15906218155)) (node (lf 119310502125765) (lf 123158187999296) (lf 119310502125765) (lf 119310502125765)) (node (lf 128108474212521) (lf 118757322850326) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 44531361882121) (lf 756694358065217564) (lf 44531361882121) (lf 44531361882121)) (node (lf 12282405043) (lf 8264961085922410414108) (lf 12282405043) (lf 12282405043)) (node (lf 53331750395921) (lf 13154345028) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175194345) (lf 17181491270) (lf 16175194345) (lf 16175194345))) (node (node (lf 48929945346057) (lf 12215148598) (lf 48929945346057) (lf 48929945346057)) (node (lf 101717040857256) (lf 95668786282536) (lf 101717040857256) (lf 101717040857256)) (node (lf 53332287332425) (lf 7969732104954111623176) (lf 53332287332425) (lf 53332287332425)) (node (lf 3219847) (lf 1153051258119880742) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1543626759) (lf 3473723) (lf 1543626759) (lf 1543626759)) (node (lf 57727112241189) (lf 7527082309176361648144) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681079912863791333380) (lf 100067638165556) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 90169483231246) (lf 7315693637) (lf 7315693637))) (node (node (lf 95118293049483) (lf 3309933) (lf 95118293049483) (lf 95118293049483)) (node (lf 61026049777679) (lf 963880277192015896) (lf 61026049777679) (lf 61026049777679)) (node (lf 1663051) (lf 117661435084876) (lf 1663051) (lf 1663051)) (node (lf 62129722662957) (lf 8707908120375079010326) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 14161207443) (lf 10940022812) (lf 14161207443) (lf 14161207443)) (node (lf 103916265447589) (lf 8855446047466539712540) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309215443) (lf 2097307) (lf 16309215443) (lf 16309215443)) (node (lf 1108019665060905138) (lf 134155988795496) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 10478164980977407000588) (lf 963882483530252364) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1548459) (lf 8855337967672552390696) (lf 1548459) (lf 1548459)) (node (lf 778333) (lf 9002893888271801679880) (lf 778333) (lf 778333)) (node (lf 3457291) (lf 140751985377368) (lf 3457291) (lf 3457291))))) (node (node (node (node (lf 155659) (lf 3473689) (lf 8707908145663846449220) (lf 155659)) (node (lf 1335331) (lf 15033983072) (lf 1335331) (lf 1335331)) (node (lf 12685058205) (lf 7084369473998944649260) (lf 12685058205) (lf 12685058205)) (node (lf 6241820701) (lf 82472767504396) (lf 6241820701) (lf 6241820701))) (node (node (lf 13745036271621) (lf 3342663) (lf 13745036271621) (lf 13745036271621)) (node (lf 128104447385737) (lf 8265105194513416765456) (lf 128104447385737) (lf 128104447385737)) (node (lf 13490512007) (lf 105565330604086) (lf 13490512007) (lf 13490512007)) (node (lf 7449927751) (lf 134150351650836) (lf 7449927751) (lf 7449927751))) (node (node (lf 17043571204107) (lf 3416479) (lf 17043571204107) (lf 17043571204107)) (node (lf 12953444521) (lf 6715326497336932417564) (lf 12953444521) (lf 12953444521)) (node (lf 100344827885064449117683724) (lf 10403020812) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129856897071) (lf 129753513033766) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 17044108140563) (lf 900812289283219496) (lf 17044108140563) (lf 17044108140563)) (node (lf 11437512780695877238806) (lf 8264925058224903012382) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 65426780905495) (lf 1099009161364930670) (lf 65426780905495) (lf 65426780905495)) (node (lf 1112522164304265398) (lf 972878685588357156) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 7158066364012550996100) (lf 3227941) (lf 8707908156658962727000) (lf 7158066364012550996100)) (node (lf 99517145063557) (lf 6641530507245635469328) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819226783) (lf 131952938975276) (lf 12819226783) (lf 12819226783)) (node (lf 141302345474265) (lf 17181016076) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 900799099506311300) (lf 3539285) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8633859947400709554314) (lf 819747494782369816) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874309) (lf 7896107289032050409536) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274537) (lf 140747421122580) (lf 7047274537) (lf 7047274537))) (node (node (lf 96217938911371) (lf 109955995164696) (lf 96217938911371) (lf 96217938911371)) (node (lf 864786797510852752) (lf 8855211860285916020764) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 13624729743) (lf 738672804676984854) (lf 13624729743) (lf 13624729743)) (node (lf 62129856946257) (lf 13153992772) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 100615985488007) (lf 11543273516) (lf 100615985488007) (lf 100615985488007)) (node (lf 7010591510958326464662) (lf 7896107270340352737310) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 972895731106496662) (lf 91268592222216) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 140753999085758) (lf 1153051257985663012) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 10000375941) (lf 3359023) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120682653817520134) (lf 7895963147455695224848) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 565315) (lf 918829987132964910) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 8560172032700990390284) (lf 1892515) (lf 1892515))) (node (node (lf 42333143932939) (lf 3539297) (lf 42333143932939) (lf 42333143932939)) (node (lf 11611185293) (lf 864790088797028376) (lf 11611185293) (lf 11611185293)) (node (lf 119310502125705) (lf 112163608428616) (lf 119310502125705) (lf 119310502125705)) (node (lf 8855486620552901755048) (lf 135249997512726) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1225023080250834952) (lf 864776894858919964) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 16308953267) (lf 8855301932278463594524) (lf 16308953267) (lf 16308953267)) (node (lf 62127843385361) (lf 1007696) (lf 62127843385361) (lf 62127843385361)) (node (lf 17248952557) (lf 15972810832) (lf 17248952557) (lf 17248952557))) (node (node (lf 1261056275853262868) (lf 12885450816) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 499763) (lf 98967321215016) (lf 499763) (lf 499763)) (node (lf 48933972287513) (lf 1153012773199069192) (lf 48933972287513) (lf 48933972287513)) (node (lf 3350935) (lf 972886383511928902) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764917767) (lf 3440961) (lf 4764917767) (lf 4764917767)) (node (lf 1333122667058085896) (lf 7527091316375616405520) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 112713432342661) (lf 8855301945472603127860) (lf 112713432342661) (lf 112713432342661)) (node (lf 6778560549) (lf 9530114062) (lf 6778560549) (lf 6778560549))) (node (node (lf 95117487743109) (lf 3285391) (lf 95117487743109) (lf 95117487743109)) (node (lf 11142328850567594852366) (lf 112155823800344) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13758980235) (lf 14362001492) (lf 13758980235) (lf 13758980235)) (node (lf 110016382146554406048989228) (lf 12349374500) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 15944596496389) (lf 774708756708950046) (lf 15944596496389) (lf 15944596496389)) (node (lf 134702591025317) (lf 7084306415907579953182) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327403610181) (lf 101166076616740) (lf 64327403610181) (lf 64327403610181)) (node (lf 7852433461) (lf 134156257230956) (lf 7852433461) (lf 7852433461))) (node (node (lf 103914386137229) (lf 13691543628) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564827) (lf 8855355982071061905448) (lf 1564827) (lf 1564827)) (node (lf 778315) (lf 8560181037701221892104) (lf 778315) (lf 778315)) (node (lf 3162383) (lf 1099008063799459948) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204357) (lf 3391773) (lf 1062958370958999622) (lf 1204357)) (node (lf 1351843) (lf 702640708586242064) (lf 1351843) (lf 1351843)) (node (lf 4362592303) (lf 105564659515436) (lf 4362592303) (lf 4362592303)) (node (lf 14832738461) (lf 90169349013516) (lf 14832738461) (lf 14832738461))) (node (node (lf 79791760533807327459983364) (lf 3391821) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128105521160329) (lf 810733698323546136) (lf 128105521160329) (lf 128105521160329)) (node (lf 1646665) (lf 7896125297933001785398) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 7969732111551181389844) (lf 16040927463) (lf 16040927463))) (node (node (lf 25840603750407) (lf 918841536031588368) (lf 25840603750407) (lf 25840603750407)) (node (lf 16174817455) (lf 8264852999531353325596) (lf 16174817455) (lf 16174817455)) (node (lf 130305886871749) (lf 1044920335097200652) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175194347) (lf 17181229094) (lf 16175194347) (lf 16175194347))) (node (node (lf 30238650343447) (lf 11275624488) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107957911) (lf 8855247890182446678046) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511405016791359471638) (lf 7305541231908302716936) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7852597337) (lf 140749837729828) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 2483101701) (lf 3162407) (lf 1153055660595642472) (lf 2483101701)) (node (lf 125906229436549) (lf 85771570872336) (lf 125906229436549) (lf 125906229436549)) (node (lf 175926223028284) (lf 7084369475098456277038) (lf 175926223028284) (lf 175926223028284)) (node (lf 17181712604) (lf 7305649320498383061004) (lf 17181712604) (lf 17181712604))) (node (node (lf 900812294115631236) (lf 3539287) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 59926403915789) (lf 1008898681950502936) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259970569) (lf 8855355995265201438784) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584161833) (lf 9003074038853966594068) (lf 7584161833) (lf 7584161833))) (node (node (lf 10671480967) (lf 117660831105048) (lf 10671480967) (lf 10671480967)) (node (lf 1080969475363504272) (lf 95667980976156) (lf 1080969475363504272) (lf 1080969475363504272)) (node (lf 13557612686) (lf 1044920335768289302) (lf 13557612686) (lf 13557612686)) (node (lf 1657386792662171752) (lf 130855037943876) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 819742003734659206) (lf 963865988708352046) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651826838) (lf 7896125284738862252062) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 9127460872) (lf 1777753) (lf 1777753)) (node (lf 17248952545) (lf 1062950678270148646) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13221666949) (lf 3522869) (lf 13221666949) (lf 13221666949)) (node (lf 100617059360903) (lf 7084324422609508073488) (lf 100617059360903) (lf 100617059360903)) (node (lf 1614019) (lf 963865983540953134) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 1062926485121794060) (lf 1990851) (lf 1990851))) (node (node (lf 24740957921293) (lf 3309923) (lf 24740957921293) (lf 24740957921293)) (node (lf 15906218125) (lf 864791188308672536) (lf 15906218125) (lf 15906218125)) (node (lf 128106595131529) (lf 8855401035659521736776) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449976939) (lf 101165136740374) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731940489) (lf 918820090991370268) (lf 9731940489) (lf 9731940489)) (node (lf 29140480991253) (lf 918820091528314908) (lf 29140480991253) (lf 29140480991253)) (node (lf 12396716465226405969936) (lf 15570264168) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7852679219) (lf 127557845188696) (lf 7852679219) (lf 7852679219))) (node (node (lf 253979) (lf 963880277192015939) (lf 253979) (lf 253979)) (node (lf 516147) (lf 7527136365566029725736) (lf 516147) (lf 516147)) (node (lf 6510288921) (lf 1044936277747367944) (lf 6510288921) (lf 6510288921)) (node (lf 3547567) (lf 127555697705040) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 3547567) (lf 11208302727) (lf 11208302727)) (node (lf 128104447402149) (lf 864770298930003984) (lf 128104447402149) (lf 128104447402149)) (node (lf 918844288368394372) (lf 918833285667848244) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15638241445) (lf 134149948997646) (lf 15638241445) (lf 15638241445))) (node (node (lf 112711552868493) (lf 3408241) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040452267) (lf 117653516222488) (lf 16040452267) (lf 16040452267)) (node (lf 44535388921925) (lf 123159664394326) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057823949) (lf 118758262374436) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 46732801187861) (lf 900806791725080606) (lf 46732801187861) (lf 46732801187861)) (node (lf 6936804533563976614036) (lf 8264898036627138740254) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400632900) (lf 1044926383417786406) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443654324) (lf 135255903092846) (lf 16443654324) (lf 16443654324))) (node (node (lf 990895282651873420) (lf 131954482479188) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 855787295240175770) (lf 8855401018067335692328) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1810643) (lf 1044909887320621064) (lf 1810643) (lf 1810643)) (node (lf 3408145) (lf 140753998643318) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1204359) (lf 3522845) (lf 8707908146763358076998) (lf 1204359)) (node (lf 1351717) (lf 864770297587499024) (lf 1351717) (lf 1351717)) (node (lf 4228243487) (lf 8265060173910305767468) (lf 4228243487) (lf 4228243487)) (node (lf 6376054815) (lf 108861046964236) (lf 6376054815) (lf 6376054815))) (node (node (lf 79791760605869320014209028) (lf 3211601) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 3020251147) (lf 1008892084880637976) (lf 3020251147) (lf 3020251147)) (node (lf 40136939708425) (lf 1008906378532257846) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577847527) (lf 1098979474081218580) (lf 16577847527) (lf 16577847527))) (node (node (lf 87420906365067) (lf 13087408144) (lf 87420906365067) (lf 87420906365067)) (node (lf 16174653609) (lf 7084306414808068325404) (lf 16174653609) (lf 16174653609)) (node (lf 130305886822541) (lf 1044920335231418382) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194287) (lf 14497022040) (lf 16175194287) (lf 16175194287))) (node (node (lf 30238650327047) (lf 810742501865848876) (lf 30238650327047) (lf 30238650327047)) (node (lf 135802505339063) (lf 7527091324072197799966) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311441748119) (lf 81372987424776) (lf 119311441748119) (lf 119311441748119)) (node (lf 206716105719896) (lf 8781532974780047196196) (lf 206716105719896) (lf 206716105719896)))) (node (node (node (lf 4630618117) (lf 3326247) (lf 4630618117) (lf 4630618117)) (node (lf 8412526037914533249156) (lf 6641539514444890226704) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 21475369022) (lf 8264961095818015064110) (lf 21475369022) (lf 21475369022)) (node (lf 1892581) (lf 8781388846397831544844) (lf 1892581) (lf 1892581))) (node (node (lf 11476770955) (lf 3539291) (lf 11476770955) (lf 11476770955)) (node (lf 11068532865973856059404) (lf 94563637493784) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57730333745161) (lf 12885590080) (lf 57730333745161) (lf 57730333745161)) (node (lf 132506789404873) (lf 12349259798) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1187857) (lf 548888) (lf 1187857) (lf 1187857)) (node (lf 3557187603) (lf 8264952078723155656732) (lf 3557187603) (lf 3557187603)) (node (lf 53331750395977) (lf 1507355) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192107241) (lf 13288210502) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 963870386419851398) (lf 12080930868) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 106115288719529) (lf 123155906297886) (lf 106115288719529) (lf 106115288719529)) (node (lf 53332287348809) (lf 134149546344456) (lf 53332287348809) (lf 53332287348809)) (node (lf 141303352131776) (lf 8560172046994641551398) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 1006706695) (lf 3473719) (lf 1006706695) (lf 1006706695)) (node (lf 8486322021408760414342) (lf 7527055287578597376016) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1613893) (lf 117659421818926) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 8707908114877520871436) (lf 7315726437) (lf 7315726437))) (node (node (lf 81000834017446539126980612) (lf 3309929) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 1008911876090232856) (lf 1433647) (lf 1433647)) (node (lf 1044945627757707400) (lf 131954818023496) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1071986469458493610) (lf 1062931982679932950) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10134659219) (lf 963877533110681628) (lf 10134659219) (lf 10134659219)) (node (lf 11363716799950764670996) (lf 1008892084881096732) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1728595) (lf 16375832692) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 135254426697816) (lf 16443662515) (lf 16443662515))) (node (node (lf 1269907) (lf 13423370312) (lf 1269907) (lf 1269907)) (node (lf 417835) (lf 105564391079976) (lf 417835) (lf 417835)) (node (lf 15034163414) (lf 882780299124572168) (lf 15034163414) (lf 15034163414)) (node (lf 3227913) (lf 17181376592) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13355835527) (lf 3260741) (lf 13355835527) (lf 13355835527)) (node (lf 101716168335497) (lf 105562780467216) (lf 101716168335497) (lf 101716168335497)) (node (lf 1630279) (lf 12080283700) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 90169885884436) (lf 16443547845) (lf 16443547845))) (node (node (lf 112711552966797) (lf 3391859) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040452239) (lf 1008923970718318616) (lf 16040452239) (lf 16040452239)) (node (lf 42336231399437) (lf 738675560167014408) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080994218402152652) (lf 134151425392676) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 99516339626131) (lf 1080971123556745246) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857884217955877012) (lf 7084324430306089467934) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726248130400518164) (lf 107762542051396) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023543) (lf 17181884534) (lf 2023543) (lf 2023543))) (node (node (lf 10551960965571011592206) (lf 1597524) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362575901) (lf 131952670539816) (lf 4362575901) (lf 4362575901)) (node (lf 1728667) (lf 8707836055084459556872) (lf 1728667) (lf 1728667)) (node (lf 3522833) (lf 8707755023276515573828) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 90117) (lf 3375385) (lf 8560262135479863541828) (lf 90117)) (node (lf 87421510402190) (lf 15033172003) (lf 87421510402190) (lf 87421510402190)) (node (lf 12953559213) (lf 810742496564248620) (lf 12953559213) (lf 12953559213)) (node (lf 6510321741) (lf 81373255860236) (lf 6510321741) (lf 6510321741))) (node (node (lf 1122313) (lf 3227975) (lf 1122313) (lf 1122313)) (node (lf 15637749925) (lf 8855355968876922372112) (lf 15637749925) (lf 15637749925)) (node (lf 12027736550504384708614) (lf 7896071254737473241142) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986815079) (lf 118757188632596) (lf 7986815079) (lf 7986815079))) (node (node (lf 7527046286980775231620) (lf 3539321) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12953444525) (lf 6198817663272125448220) (lf 12953444525) (lf 12953444525)) (node (lf 59928551661581) (lf 1044920334828765192) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080994217999302828) (lf 11140726822) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 810733704834072708) (lf 774711505823563816) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11437260579116744491030) (lf 7527055295275178770462) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 48934106488855) (lf 1071975468972752984) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781975) (lf 8560036937906308562980) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1597579) (lf 3522847) (lf 1062977062656868432) (lf 1597579)) (node (lf 88255274414891845003001860) (lf 9663873040) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819292335) (lf 117659287601196) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401457348688) (lf 130851279847436) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 110512261111941) (lf 3424597) (lf 110512261111941) (lf 110512261111941)) (node (lf 15772000427) (lf 864777994168942616) (lf 15772000427) (lf 15772000427)) (node (lf 48933166964745) (lf 131953610063926) (lf 48933166964745) (lf 48933166964745)) (node (lf 15503777959) (lf 972858889278717972) (lf 15503777959) (lf 15503777959))) (node (node (lf 96217938927759) (lf 92369915805720) (lf 96217938927759) (lf 96217938927759)) (node (lf 16174817449) (lf 92369446043676) (lf 16174817449) (lf 16174817449)) (node (lf 8707854107422429315212) (lf 1098959681194197012) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958063) (lf 16510287990) (lf 1958063) (lf 1958063))) (node (node (lf 100615985488019) (lf 1008900885470511148) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968418967) (lf 8265006123018195828766) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116164759) (lf 82472499068936) (lf 135804116164759) (lf 135804116164759)) (node (lf 17248936127) (lf 8560262117887677497380) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 10000343173) (lf 3391789) (lf 10000343173) (lf 10000343173)) (node (lf 88858040197222780681601030) (lf 86871082516496) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 17248559293) (lf 7527172397661583638574) (lf 17248559293) (lf 17248559293)) (node (lf 1925351) (lf 1062950676525318156) (lf 1925351) (lf 1925351))) (node (node (lf 15944059559947) (lf 3473761) (lf 15944059559947) (lf 15944059559947)) (node (lf 95119232770189) (lf 95663149137944) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595147973) (lf 131954281152576) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789159081) (lf 127553416003606) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1224988445433233416) (lf 783715955829489692) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12148170899) (lf 100066027552796) (lf 12148170899) (lf 12148170899)) (node (lf 62127843418129) (lf 13288824902) (lf 62127843418129) (lf 62127843418129)) (node (lf 17248952559) (lf 14496235600) (lf 17248952559) (lf 17248952559))) (node (node (lf 48929945329673) (lf 918839888039215168) (lf 48929945329673) (lf 48929945329673)) (node (lf 105565532897448) (lf 7084360464600666636328) (lf 105565532897448) (lf 105565532897448)) (node (lf 6510288981) (lf 1153011673687425032) (lf 6510288981) (lf 6510288981)) (node (lf 3227907) (lf 972885284000301124) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2617368583) (lf 3350935) (lf 2617368583) (lf 2617368583)) (node (lf 57727112241161) (lf 810727103401459728) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681115941660810297348) (lf 864790090139303988) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 91268994875406) (lf 7315693605) (lf 7315693605))) (node (node (lf 112710479093899) (lf 3162479) (lf 112710479093899) (lf 112710479093899)) (node (lf 11142112669538808283150) (lf 1008916274136809496) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 5167996939) (lf 123158993305676) (lf 5167996939) (lf 5167996939)) (node (lf 62129722466349) (lf 1153049058022850582) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7748434236364146507923) (lf 10469531676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447573) (lf 123155772080156) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134419) (lf 2097275) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 135255500439656) (lf 2007157) (lf 2007157))) (node (node (lf 10478164998020038606868) (lf 1008918477656555596) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1548443) (lf 109962437656616) (lf 1548443) (lf 1548443)) (node (lf 761939) (lf 1153029265873731592) (lf 761939) (lf 761939)) (node (lf 3195149) (lf 1062977067757174888) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490073) (lf 1153049061109858372) (lf 77978150488493595035746308)) (node (lf 303139) (lf 16107462768) (lf 303139) (lf 303139)) (node (lf 12684992669) (lf 100067101294636) (lf 12684992669) (lf 12684992669)) (node (lf 6241755165) (lf 6051207673089068548108) (lf 6241755165) (lf 6241755165))) (node (node (lf 22541666230281) (lf 3424585) (lf 22541666230281) (lf 22541666230281)) (node (lf 12416524425) (lf 117657408552976) (lf 12416524425) (lf 12416524425)) (node (lf 15503909063) (lf 7527172402059630149686) (lf 15503909063) (lf 15503909063)) (node (lf 7449927719) (lf 135249863294996) (lf 7449927719) (lf 7449927719))) (node (node (lf 25839664226315) (lf 3383707) (lf 25839664226315) (lf 25839664226315)) (node (lf 11745435793) (lf 7526983236581629083676) (lf 11745435793) (lf 11745435793)) (node (lf 100344827939109294114947084) (lf 9396248588) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1648379043718709350) (lf 130853024677926) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 30238247673875) (lf 918826693899681832) (lf 30238247673875) (lf 30238247673875)) (node (lf 11437512784544503480342) (lf 8855220868584682405918) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 103367511432038939215151174) (lf 1108016360619688046) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986913385) (lf 1044936279626416164) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 1089541) (lf 3260709) (lf 1153049062452035672) (lf 1089541)) (node (lf 125906229469349) (lf 7084252365015470014480) (lf 125906229469349) (lf 125906229469349)) (node (lf 1564847) (lf 7084360467899201519662) (lf 1564847) (lf 1564847)) (node (lf 140752589652184) (lf 6125057699778824273932) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 7379454313395251101828) (lf 3359063) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1417261) (lf 864783491727163416) (lf 1417261) (lf 1417261)) (node (lf 44535120437257) (lf 109964048269376) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584161893) (lf 9002983966861419020308) (lf 7584161893) (lf 7584161893))) (node (node (lf 10671480971) (lf 112161125400600) (lf 10671480971) (lf 10671480971)) (node (lf 1080969475363537064) (lf 94568469331996) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 16040681615) (lf 738675561106538518) (lf 16040681615) (lf 16040681615)) (node (lf 62129856913489) (lf 118760409858116) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118208171532423) (lf 13087637548) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653869361651925158) (lf 8855337962174994251806) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108004270019068054) (lf 12349145096) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 17181884606) (lf 101166210482214) (lf 17181884606) (lf 17181884606)))) (node (node (node (lf 11074117765) (lf 3457327) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 92368640737296) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 581699) (lf 8265060175009817395246) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 891789697402585100) (lf 1990891) (lf 1990891))) (node (node (lf 42334217674763) (lf 3162467) (lf 42334217674763) (lf 42334217674763)) (node (lf 15906218149) (lf 900818886352863256) (lf 15906218149) (lf 15906218149)) (node (lf 128106595147913) (lf 1008916274136907848) (lf 128106595147913) (lf 128106595147913)) (node (lf 1049465172316979368) (lf 17181098006) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 79724190736521) (lf 900805692213452828) (lf 79724190736521) (lf 79724190736521)) (node (lf 16308920467) (lf 105563585773596) (lf 16308920467) (lf 16308920467)) (node (lf 62128917192721) (lf 14496784472) (lf 62128917192721) (lf 62128917192721)) (node (lf 17248952553) (lf 16375513168) (lf 17248952553) (lf 17248952553))) (node (node (lf 1261056275853262856) (lf 13087801408) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 499755) (lf 7084369471799921393704) (lf 499755) (lf 499755)) (node (lf 5973385241) (lf 891813890416492552) (lf 5973385241) (lf 5973385241)) (node (lf 3449251) (lf 1044943977549987910) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4765048839) (lf 3473729) (lf 4765048839) (lf 4765048839)) (node (lf 1333122667058069512) (lf 819734302656217104) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 125907571875973) (lf 105565196386356) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906709733) (lf 118756785979406) (lf 15906709733) (lf 15906709733))) (node (node (lf 112709673787525) (lf 3309935) (lf 112709673787525) (lf 112709673787525)) (node (lf 11142328850567594819598) (lf 963882476215304216) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1925323) (lf 1080987063388209236) (lf 1925323) (lf 1925323)) (node (lf 132507057873101) (lf 107763145932836) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 29139004497941) (lf 783715955963707422) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702591025301) (lf 7379454321087469649950) (lf 134702591025301) (lf 134702591025301)) (node (lf 48933972254741) (lf 1044925283906158628) (lf 48933972254741) (lf 48933972254741)) (node (lf 13724904574675183108148) (lf 135255768875116) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 846763051944411276) (lf 13690830915) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1466539) (lf 112161460944936) (lf 1466539) (lf 1466539)) (node (lf 1007711) (lf 8707754990291166740488) (lf 1007711) (lf 1007711)) (node (lf 3211535) (lf 140753327554668) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1335429) (lf 3440925) (lf 140750776565830) (lf 1335429)) (node (lf 1368227) (lf 711647907975200784) (lf 1368227) (lf 1368227)) (node (lf 4362592287) (lf 8855337969871575646252) (lf 4362592287) (lf 4362592287)) (node (lf 123160135041180) (lf 91268860657676) (lf 123160135041180) (lf 123160135041180))) (node (node (lf 79791760605864921497911300) (lf 3440973) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8560118005452542083208) (lf 864776894657298456) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 44535120453701) (lf 8265060179407863906358) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577798375) (lf 8560027921910960783380) (lf 16577798375) (lf 16577798375))) (node (node (lf 9961376916589078724614) (lf 1080971122617221136) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16174669969) (lf 8855148809891132719132) (lf 16174669969) (lf 16174669969)) (node (lf 112713566560397) (lf 1062926486128656396) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194343) (lf 13154844740) (lf 16175194343) (lf 16175194343))) (node (node (lf 47830836387863) (lf 11274838056) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802102669491) (lf 98966650126366) (lf 135802102669491) (lf 135802102669491)) (node (lf 103367511432038939215052822) (lf 7969624018563054534664) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1693418338862825560) (lf 7305793448880598712356) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 4630585349) (lf 3211559) (lf 4630585349) (lf 4630585349)) (node (lf 6641602578041397330052) (lf 6198817656675055681552) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 175926223028284) (lf 7379517380278345973806) (lf 175926223028284) (lf 175926223028284)) (node (lf 17181712600) (lf 7969732107153134878732) (lf 17181712600) (lf 17181712600))) (node (node (lf 1006739467) (lf 3359067) (lf 1006739467) (lf 1006739467)) (node (lf 11068316684945203691532) (lf 1080956277062172696) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57730333810761) (lf 112163071557696) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129453998121) (lf 1153055654958497812) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11745222791) (lf 131954482479128) (lf 11745222791) (lf 11745222791)) (node (lf 1080969475229286544) (lf 7084360458003596869660) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 15973564558) (lf 1098960780705824790) (lf 15973564558) (lf 15973564558)) (node (lf 1657386792662171728) (lf 134153572876356) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 963857191810515078) (lf 1008901984982138926) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9076653868811560468630) (lf 112160789856286) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348821) (lf 118756383326216) (lf 53332287348821) (lf 53332287348821)) (node (lf 17248952513) (lf 1071957877524906022) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13221798021) (lf 3359031) (lf 13221798021) (lf 13221798021)) (node (lf 6715398561535624495238) (lf 8855211853688846254096) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1630403) (lf 1080959575597416494) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 140746884251660) (lf 1990819) (lf 1990819))) (node (node (lf 42333143965709) (lf 3342691) (lf 42333143965709) (lf 42333143965709)) (node (lf 130303739076749) (lf 1008906378532012056) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906121) (lf 117661166649416) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040960235) (lf 1098979474215436310) (lf 16040960235) (lf 16040960235))) (node (node (lf 79724123619464) (lf 918841536836894748) (lf 79724123619464) (lf 79724123619464)) (node (lf 64324987297813) (lf 8855355975473992138780) (lf 64324987297813) (lf 64324987297813)) (node (lf 12396716473473078755344) (lf 15838576667) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 111830139851395719213236274) (lf 129756868477016) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 221195) (lf 1080973874818842696) (lf 221195) (lf 221195)) (node (lf 516139) (lf 7896071247040891846696) (lf 516139) (lf 516139)) (node (lf 5973286937) (lf 1062950676256882696) (lf 5973286937) (lf 5973286937)) (node (lf 3383707) (lf 129754720993360) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355786375) (lf 3178821) (lf 13355786375) (lf 13355786375)) (node (lf 12416524455) (lf 7896071233846752313360) (lf 12416524455) (lf 12416524455)) (node (lf 8412634141899923931268) (lf 8265060178308352278580) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443613413) (lf 135249460641806) (lf 16443613413) (lf 16443613413))) (node (node (lf 95118293049477) (lf 3441009) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226791) (lf 123151745450008) (lf 12819226791) (lf 12819226791)) (node (lf 59928820162635) (lf 131955757547606) (lf 59928820162635) (lf 59928820162635)) (node (lf 132507057823917) (lf 127554355527716) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 83418980840616371656237074) (lf 918823944785068062) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 9002857885867424759972) (lf 8855193846986918133790) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762089264516544363790356) (lf 1071947981182058534) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 134706416615604) (lf 17181818990) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 8117414155484147122316) (lf 688163) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548349) (lf 117659019165736) (lf 1548349) (lf 1548349)) (node (lf 1810635) (lf 1062924286098538504) (lf 1810635) (lf 1810635)) (node (lf 3440913) (lf 891820483728162884) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1335431) (lf 3359007) (lf 1153049061244076102) (lf 1335431)) (node (lf 29140078370853) (lf 918813493921251344) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575607) (lf 112161729380396) (lf 12953575607) (lf 12953575607)) (node (lf 1843297) (lf 9395896332) (lf 1843297) (lf 1843297))) (node (node (lf 110510650499207) (lf 3244369) (lf 110510650499207) (lf 110510650499207)) (node (lf 3154468875) (lf 1080949679992307736) (lf 3154468875) (lf 3154468875)) (node (lf 48933703852103) (lf 12214501430) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911047) (lf 882786896194338836) (lf 16040911047) (lf 16040911047))) (node (node (lf 9731956875) (lf 89620666875928) (lf 9731956875) (lf 9731956875)) (node (lf 12953428113) (lf 7527028272577902870556) (lf 12953428113) (lf 12953428113)) (node (lf 1062970472097464516) (lf 10403086356) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1958123) (lf 15570763880) (lf 1958123) (lf 1958123))) (node (node (lf 47832447049751) (lf 819749701120606252) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107859607) (lf 8264961087021922041886) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415303) (lf 7305577260705321746440) (lf 135804250415303) (lf 135804250415303)) (node (lf 206715971502168) (lf 7969885242734605287460) (lf 206715971502168) (lf 206715971502168)))) (node (node (node (lf 2483200005) (lf 3375401) (lf 2483200005) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 6715326490739862650896) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 21475369020) (lf 100067235512366) (lf 21475369020) (lf 21475369020)) (node (lf 1925349) (lf 9002749775282748817420) (lf 1925349) (lf 1925349))) (node (node (lf 11476787339) (lf 3318163) (lf 11476787339) (lf 11476787339)) (node (lf 11068532865973856010252) (lf 963864884028997656) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 99135754527527676485877828) (lf 8265105220901695832128) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 128108608430249) (lf 107762206408726) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9346855575561) (lf 1597464) (lf 9346855575561) (lf 9346855575561)) (node (lf 7717953587) (lf 98966515908636) (lf 7717953587) (lf 7717953587)) (node (lf 62127843418185) (lf 1507483) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303419363565) (lf 118760544075846) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7896026205551422750854) (lf 12080144436) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115288703145) (lf 131951999451166) (lf 106115288703145) (lf 106115288703145)) (node (lf 6510288983) (lf 135249057988616) (lf 6510288983) (lf 6510288983)) (node (lf 3162371) (lf 140748629082150) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1543577607) (lf 3359035) (lf 1543577607) (lf 1543577607)) (node (lf 8486322024707295297670) (lf 95667175669776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 46734412161093) (lf 123156980039726) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852597349) (lf 1153049057351761932) (lf 7852597349) (lf 7852597349))) (node (node (lf 86321394720907) (lf 3342697) (lf 86321394720907) (lf 86321394720907)) (node (lf 25841409253391) (lf 12885426200) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560262138234951729288) (lf 963882476215369804) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1941613) (lf 1098960780235767830) (lf 1941613) (lf 1941613))) (node (node (lf 12013707411) (lf 1008895937198424092) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740197) (lf 1080949679992766492) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839167571) (lf 16509747227) (lf 5839167571) (lf 5839167571)) (node (lf 16577880275) (lf 17181638744) (lf 16577880275) (lf 16577880275))) (node (node (lf 1269899) (lf 112155823800387) (lf 1269899) (lf 1269899)) (node (lf 94905178124558540946620442) (lf 7527172394363048755240) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14564376776) (lf 7969876220142187741192) (lf 14564376776) (lf 14564376776)) (node (lf 3293449) (lf 1044953873154637912) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208417415) (lf 3293509) (lf 11208417415) (lf 11208417415)) (node (lf 128105521160359) (lf 7527172381168909221904) (lf 128105521160359) (lf 128105521160359)) (node (lf 12027736550504451858498) (lf 117659824472116) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16443547813) (lf 12349243412) (lf 16443547813) (lf 16443547813))) (node (node (lf 6346382602072256233604) (lf 3277173) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131403384971407) (lf 1080981565829988376) (lf 131403384971407) (lf 131403384971407)) (node (lf 51132727140421) (lf 747682759421771784) (lf 51132727140421) (lf 51132727140421)) (node (lf 1080994218402152620) (lf 135250937036836) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 99516339626117) (lf 10603487262) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857885867424645268) (lf 7527046288075924013086) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 1044943975603830854) (lf 1761367) (lf 1761367)) (node (lf 7986896951) (lf 828753601907441700) (lf 7986896951) (lf 7986896951))) (node (node (lf 10551960982613777399830) (lf 1080981571400237142) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4094074925) (lf 95669054717996) (lf 4094074925) (lf 4094074925)) (node (lf 1663131) (lf 1153040260990173192) (lf 1663131) (lf 1663131)) (node (lf 3178773) (lf 972885277557784644) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 155653) (lf 3408153) (lf 8707836088069808390212) (lf 155653)) (node (lf 104464276209814) (lf 15033720928) (lf 104464276209814) (lf 104464276209814)) (node (lf 12953559197) (lf 8264952087519248678956) (lf 12953559197) (lf 12953559197)) (node (lf 6510321693) (lf 6051198665889813790732) (lf 6510321693) (lf 6510321693))) (node (node (lf 13745036271623) (lf 3260743) (lf 13745036271623) (lf 13745036271623)) (node (lf 101716168319113) (lf 112159850332176) (lf 101716168319113) (lf 101716168319113)) (node (lf 14430052551) (lf 8265006136212335362102) (lf 14430052551) (lf 14430052551)) (node (lf 7047274567) (lf 127553281785876) (lf 7047274567) (lf 7047274567))) (node (node (lf 7527046286980976582788) (lf 3187075) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11745468561) (lf 6346391615862070296604) (lf 11745468561) (lf 11745468561)) (node (lf 100344827939109294114947140) (lf 1098963530357309448) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1957999) (lf 118758396592166) (lf 1957999) (lf 1957999))) (node (node (lf 98966516703364) (lf 783718705078321192) (lf 98966516703364) (lf 98966516703364)) (node (lf 11437512784544503578662) (lf 783713202218582046) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 65426915254295) (lf 1108013062084804712) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577781943) (lf 1153012775078117412) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1335443) (lf 3178789) (lf 140753058463824) (lf 1335443)) (node (lf 88255274414894044026257412) (lf 5829873768000938803216) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819292319) (lf 8855446056262632734764) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457315920) (lf 134149814779916) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 110512261177481) (lf 3473749) (lf 110512261177481) (lf 110512261177481)) (node (lf 11745452171) (lf 10603446296) (lf 11745452171) (lf 11745452171)) (node (lf 57729259986953) (lf 7527172407557188288576) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 1044916484390387732) (lf 1908841) (lf 1908841))) (node (node (lf 10671497359) (lf 94568939094040) (lf 10671497359) (lf 10671497359)) (node (lf 16174620817) (lf 7084324429206577840156) (lf 16174620817) (lf 16174620817)) (node (lf 1062970472097415308) (lf 10403102742) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1974385) (lf 2097336) (lf 1974385) (lf 1974385))) (node (node (lf 118208171532435) (lf 1008913530458210348) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802505322663) (lf 8855301933377975222302) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116066455) (lf 9002686722688942260232) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577847487) (lf 1153040262869221412) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 11074084997) (lf 3457325) (lf 11074084997) (lf 11074084997)) (node (lf 88859811120685952419553314) (lf 7379454313390888255504) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 17248559289) (lf 8855337970971087274030) (lf 17248559289) (lf 17248559289)) (node (lf 1990887) (lf 140749837533196) (lf 1990887) (lf 1990887))) (node (node (lf 24740152582155) (lf 3490145) (lf 24740152582155) (lf 24740152582155)) (node (lf 130303739125901) (lf 963865983540641816) (lf 130303739125901) (lf 130303739125901)) (node (lf 110514274869385) (lf 918844280784126024) (lf 110514274869385) (lf 110514274869385)) (node (lf 1080992019110461640) (lf 129752439291926) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1225023080250851340) (lf 819744752848519196) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 16308936883) (lf 7527136358968959959068) (lf 16308936883) (lf 16308936883)) (node (lf 62128917192777) (lf 13288562758) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419347177) (lf 15570108496) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1261021641035644936) (lf 1008911880586788928) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 105565532881064) (lf 7527082322370501181480) (lf 105565532881064) (lf 105565532881064)) (node (lf 53332287332377) (lf 828753600028393480) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293443) (lf 1098986073566904388) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764852231) (lf 3375425) (lf 4764852231) (lf 4764852231)) (node (lf 57727112224777) (lf 98965710602256) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681115943859833552900) (lf 7896071253637961613364) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564549) (lf 12349194254) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552835723) (lf 3211631) (lf 112711552835723) (lf 112711552835723)) (node (lf 11142328850567594852390) (lf 1080973869248479256) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1679563) (lf 131955086458956) (lf 1679563) (lf 1679563)) (node (lf 13429734148749317144652) (lf 9003074039953478221846) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1220629) (lf 13087506460) (lf 1220629) (lf 1220629)) (node (lf 134702859493557) (lf 131951865233436) (lf 134702859493557) (lf 134702859493557)) (node (lf 16309182611) (lf 747687708499165220) (lf 16309182611) (lf 16309182611)) (node (lf 7852679253) (lf 17181769832) (lf 7852679253) (lf 7852679253))) (node (node (lf 10478164998020038606860) (lf 1080976068271767619) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564851) (lf 918826688598081576) (lf 1564851) (lf 1564851)) (node (lf 761931) (lf 891787498379329544) (lf 761931) (lf 761931)) (node (lf 3244301) (lf 1099005864776204392) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1106053) (lf 3522841) (lf 972886377069412422) (lf 1106053)) (node (lf 319523) (lf 16107044931) (lf 319523) (lf 319523)) (node (lf 1564735) (lf 7527136367765052981292) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 675616915288408076) (lf 15101305037) (lf 15101305037))) (node (node (lf 40133852274697) (lf 3457353) (lf 40133852274697) (lf 40133852274697)) (node (lf 15637881001) (lf 123154966773776) (lf 15637881001) (lf 15637881001)) (node (lf 14430036103) (lf 109963377180726) (lf 14430036103) (lf 14430036103)) (node (lf 7986798663) (lf 17181081620) (lf 7986798663) (lf 7986798663))) (node (node (lf 25840603766799) (lf 878287698908119056) (lf 25840603766799) (lf 25840603766799)) (node (lf 16174669993) (lf 711654508668895260) (lf 16174669993) (lf 16174669993)) (node (lf 100344827939107644646129676) (lf 882790748511567884) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13503521126143666995246) (lf 134151559610406) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 47830433718291) (lf 1008898686447255592) (lf 47830433718291) (lf 47830433718291)) (node (lf 93696104730988573316399126) (lf 95668115193886) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103366625961301253300994070) (lf 76974940848136) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986913369) (lf 1062950678135930916) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 872488965) (lf 3309861) (lf 1153051261475323992) (lf 872488965)) (node (lf 99517413499013) (lf 7526974222785304559632) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564831) (lf 8264952088618760306734) (lf 1564831) (lf 1564831)) (node (lf 15101296856) (lf 828752500785184780) (lf 15101296856) (lf 15101296856))) (node (node (lf 900812293645844612) (lf 3408215) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 59926403964965) (lf 900812289282998296) (lf 59926403964965) (lf 59926403964965)) (node (lf 57730333745221) (lf 918839882737614912) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047258153) (lf 8707908119275567382548) (lf 7047258153) (lf 7047258153))) (node (node (lf 11745222795) (lf 112163272884248) (lf 11745222795) (lf 11745222795)) (node (lf 1080959579624636560) (lf 8264925057125391384604) (lf 1080959579624636560) (lf 1080959579624636560)) (node (lf 16040648847) (lf 738672810515529750) (lf 16040648847) (lf 16040648847)) (node (lf 62129722695761) (lf 127556503011396) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118209782210711) (lf 819750800632234030) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651925142) (lf 109961766567966) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108004270018969750) (lf 107761266884616) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 17181819070) (lf 972878685722574886) (lf 17181819070) (lf 17181819070)))) (node (node (node (lf 13221601413) (lf 3391797) (lf 13221601413) (lf 13221601413)) (node (lf 100617059377319) (lf 6641602564839673528336) (lf 100617059377319) (lf 100617059377319)) (node (lf 614467) (lf 8855355985369596788782) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 972854491232206860) (lf 1925315) (lf 1925315))) (node (node (lf 24740152582149) (lf 3195235) (lf 24740152582149) (lf 24740152582149)) (node (lf 12684992653) (lf 1008905279020367896) (lf 12684992653) (lf 12684992653)) (node (lf 128107668906181) (lf 1080973869248577608) (lf 128107668906181) (lf 128107668906181)) (node (lf 1080992019110232232) (lf 9002749780780306956310) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 9731956877) (lf 900827138327379996) (lf 9731956877) (lf 9731956877)) (node (lf 8929043885775664726162) (lf 900805693018800156) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12396716473473078755400) (lf 14496522328) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1153054011731837160) (lf 16509747280) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1261056275853246472) (lf 918844280247222339) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 499739) (lf 7379517376979811090472) (lf 499739) (lf 499739)) (node (lf 6510288969) (lf 101164197216264) (lf 6510288969) (lf 6510288969)) (node (lf 3482023) (lf 1098987173078532166) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9597689991) (lf 3506497) (lf 9597689991) (lf 9597689991)) (node (lf 11342766245) (lf 8264961079325340647440) (lf 11342766245) (lf 11342766245)) (node (lf 125907840311429) (lf 900818887158333492) (lf 125907840311429) (lf 125907840311429)) (node (lf 16443580645) (lf 127552879132686) (lf 16443580645) (lf 16443580645))) (node (node (lf 95118293082253) (lf 3342703) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745452199) (lf 1080976068271767576) (lf 11745452199) (lf 11745452199)) (node (lf 1663115) (lf 15033172052) (lf 1663115) (lf 1663115)) (node (lf 132507057873069) (lf 108862657576996) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 46731190542357) (lf 819744752982736926) (lf 46731190542357) (lf 46731190542357)) (node (lf 103915996881045) (lf 7527028273677414498334) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327403610133) (lf 1071946881670430756) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443654372) (lf 17181802604) (lf 16443654372) (lf 16443654372))) (node (node (lf 990878240020267148) (lf 13691805772) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1466523) (lf 1080956277062533160) (lf 1466523) (lf 1466523)) (node (lf 680011) (lf 1153030365385375752) (lf 680011) (lf 680011)) (node (lf 3244303) (lf 1099009163311087726) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1597573) (lf 3473693) (lf 8560262136579375169606) (lf 1597573)) (node (lf 1400995) (lf 810727101253746704) (lf 1400995) (lf 1400995)) (node (lf 4228309039) (lf 109962706092076) (lf 4228309039) (lf 4228309039)) (node (lf 6510338135) (lf 12349177868) (lf 6510338135) (lf 6510338135))) (node (node (lf 79791760605869319544422404) (lf 3457357) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1400875) (lf 900805692213133336) (lf 1400875) (lf 1400875)) (node (lf 48933166964805) (lf 8855355989767643299894) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257863) (lf 101165002522644) (lf 15638257863) (lf 15638257863))) (node (node (lf 9961448974183116652550) (lf 10939924496) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12953428137) (lf 86871887822876) (lf 12953428137) (lf 12953428137)) (node (lf 130306960629957) (lf 10403037198) (lf 130306960629957) (lf 130306960629957)) (node (lf 1974511) (lf 13289062470) (lf 1974511) (lf 1974511))) (node (node (lf 47832447000599) (lf 13087604776) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015777091751) (lf 7084369466302363254814) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441748167) (lf 8559919828922833928200) (lf 119311441748167) (lf 119311441748167)) (node (lf 206716105818216) (lf 7969876235535350530084) (lf 206716105818216) (lf 206716105818216)))) (node (node (node (lf 1409392645) (lf 3227943) (lf 1409392645) (lf 1409392645)) (node (lf 8412526040113757855906) (lf 6346391609265000529936) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 175926223028284) (lf 7527091332868290822190) (lf 175926223028284) (lf 175926223028284)) (node (lf 843877) (lf 8560027917512914272268) (lf 843877) (lf 843877))) (node (node (lf 80396297311661228071944203) (lf 3391835) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 11068532865973856059428) (lf 11274616856) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 48933703852041) (lf 963875879145603136) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047028777) (lf 90170020102166) (lf 7047028777) (lf 7047028777))) (node (node (lf 11745353871) (lf 286744) (lf 11745353871) (lf 11745353871)) (node (lf 1466419) (lf 7379508363183486566428) (lf 1466419) (lf 1466419)) (node (lf 15973531790) (lf 11007123492) (lf 15973531790) (lf 15973531790)) (node (lf 1657386792662138960) (lf 135253084520516) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 963870386419851410) (lf 11678277678) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 106115288719541) (lf 10603888670) (lf 106115288719541) (lf 106115288719541)) (node (lf 5973401685) (lf 127552476479496) (lf 5973401685) (lf 5973401685)) (node (lf 17248821441) (lf 1098979475289178150) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 7231862348606289805445) (lf 3408183) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8486322024707362447522) (lf 94567664025616) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1663171) (lf 11677630510) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 8560262104693537964044) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42334217707533) (lf 3178857) (lf 42334217707533) (lf 42334217707533)) (node (lf 130304812884109) (lf 12214255640) (lf 130304812884109) (lf 130304812884109)) (node (lf 1044953874296258756) (lf 8855446071655795523656) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15906726059) (lf 140749837615126) (lf 15906726059) (lf 15906726059))) (node (node (lf 1204243) (lf 107212853379100) (lf 1204243) (lf 1204243)) (node (lf 11363716799950764785700) (lf 112160655638556) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 12396716473473078722576) (lf 15838961772) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16577896691) (lf 130856380121176) (lf 16577896691) (lf 16577896691))) (node (node (lf 1286299) (lf 13423108168) (lf 1286299) (lf 1286299)) (node (lf 516123) (lf 8265006128515753967656) (lf 516123) (lf 516123)) (node (lf 123709622509769) (lf 140749837500424) (lf 123709622509769) (lf 123709622509769)) (node (lf 3178761) (lf 130854232637520) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10134610055) (lf 3195205) (lf 10134610055) (lf 10134610055)) (node (lf 11342766217) (lf 8265006115321614434320) (lf 11342766217) (lf 11342766217)) (node (lf 1026930679425286276) (lf 112162266251316) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676933) (lf 17181032462) (lf 15906676933) (lf 15906676933))) (node (node (lf 112710479093893) (lf 3457393) (lf 112710479093893) (lf 112710479093893)) (node (lf 11745419407) (lf 131948912214040) (lf 11745419407) (lf 11745419407)) (node (lf 44535388921869) (lf 131956428636256) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507057627309) (lf 129753378816036) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 83418980840614172431630340) (lf 918841536971112478) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857885867424759956) (lf 92369580261406) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400632852) (lf 127555698122856) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 134706416615604) (lf 135256305746036) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1302559) (lf 1335380) (lf 1302559) (lf 1302559)) (node (lf 4362575925) (lf 8855446054063609479208) (lf 4362575925) (lf 4362575925)) (node (lf 1810587) (lf 140746615816200) (lf 1810587) (lf 1810587)) (node (lf 3457297) (lf 7969885260326791331908) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597575) (lf 3408159) (lf 1044953867785797712) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 79170474541072) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575599) (lf 1008900880974118956) (lf 12953575599) (lf 12953575599)) (node (lf 12986944728738600517712) (lf 118756651761676) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110512261111943) (lf 3342673) (lf 110512261111943) (lf 110512261111943)) (node (lf 7181033515) (lf 10469212184) (lf 7181033515) (lf 7181033515)) (node (lf 57729796874311) (lf 8855401025763917086774) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911015) (lf 9002893894868871446548) (lf 16040911015) (lf 16040911015))) (node (node (lf 87420906365063) (lf 85766403489816) (lf 87420906365063) (lf 87420906365063)) (node (lf 16174817453) (lf 756690504942682140) (lf 16174817453) (lf 16174817453)) (node (lf 990904631520952460) (lf 9933119508) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040943791) (lf 15839199340) (lf 16040943791) (lf 16040943791))) (node (node (lf 84023517438318590189256710) (lf 864785697394393132) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135802102669479) (lf 100066161770526) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441649815) (lf 666607517010395144) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007731) (lf 8560181053094384680996) (lf 1007731) (lf 1007731)))) (node (node (node (lf 4630683653) (lf 3424553) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 7084261372214724771856) (lf 1368103) (lf 1368103)) (node (lf 12953575609) (lf 7527136368864564609070) (lf 12953575609) (lf 12953575609)) (node (lf 1990885) (lf 1153011673955860492) (lf 1990885) (lf 1990885))) (node (node (lf 13624270987) (lf 3375457) (lf 13624270987) (lf 13624270987)) (node (lf 11611234469) (lf 1080958476085461016) (lf 11611234469) (lf 11611234469)) (node (lf 99135164195684672269221896) (lf 8855401031261475225664) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132506789388489) (lf 108861718052886) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 44531361898509) (lf 734173611149213724) (lf 44531361898509) (lf 44531361898509)) (node (lf 3691405331) (lf 7527091322972686172188) (lf 3691405331) (lf 3691405331)) (node (lf 44535388905489) (lf 1507451) (lf 44535388905489) (lf 44535388905489)) (node (lf 16175194349) (lf 127556637229126) (lf 16175194349) (lf 16175194349))) (node (node (lf 13745439023113) (lf 100061195821110) (lf 13745439023113) (lf 13745439023113)) (node (lf 864792845495992488) (lf 94569274638376) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 53332287348761) (lf 17180983304) (lf 53332287348761) (lf 53332287348761)) (node (lf 3187075) (lf 8560262118987189125158) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617319431) (lf 3391803) (lf 2617319431) (lf 2617319431)) (node (lf 1384489) (lf 6715425569931664982032) (lf 1384489) (lf 1384489)) (node (lf 97926681115943860034904130) (lf 131953073193006) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047258181) (lf 1153051256375050252) (lf 7047258181) (lf 7047258181))) (node (node (lf 95117487743115) (lf 3195245) (lf 95117487743115) (lf 95117487743115)) (node (lf 61026049810471) (lf 918844280247222296) (lf 61026049810471) (lf 61026049810471)) (node (lf 1044953874296258696) (lf 1080976068271833164) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 62129722712109) (lf 140747555340310) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 14161191059) (lf 1080949679992627228) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740181) (lf 10469670940) (lf 101716973740181) (lf 101716973740181)) (node (lf 5704933395) (lf 16510050422) (lf 5704933395) (lf 5704933395)) (node (lf 16577880243) (lf 129757942218856) (lf 16577880243) (lf 16577880243))) (node (node (lf 1286173) (lf 112163272949836) (lf 1286173) (lf 1286173)) (node (lf 1564861) (lf 7896107275837910876200) (lf 1564861) (lf 1564861)) (node (lf 123159866687688) (lf 8560172030501967134728) (lf 123159866687688) (lf 123159866687688)) (node (lf 3326217) (lf 1062968271664152664) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355901063) (lf 3342661) (lf 13355901063) (lf 13355901063)) (node (lf 128104447402121) (lf 900799095949033488) (lf 128104447402121) (lf 128104447402121)) (node (lf 12027664485213765386246) (lf 123157382692916) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15369543845) (lf 107762072190996) (lf 15369543845) (lf 15369543845))) (node (node (lf 7526974222789667537028) (lf 3252619) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 131403384938639) (lf 14362001432) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162629) (lf 101165472743432) (lf 59928820162629) (lf 59928820162629)) (node (lf 8855504637150434525356) (lf 17181212708) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 85771907383428) (lf 10940039198) (lf 85771907383428) (lf 85771907383428)) (node (lf 1499191) (lf 94568603549726) (lf 1499191) (lf 1499191)) (node (lf 48934106587207) (lf 127553751547984) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986667575) (lf 7231871364596804927524) (lf 7986667575) (lf 7986667575))) (node (node (lf 10551960982613777399822) (lf 14362001443) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4094074909) (lf 6715425585324827770924) (lf 4094074909) (lf 4094074909)) (node (lf 120960373571738) (lf 8707908112678497615880) (lf 120960373571738) (lf 120960373571738)) (node (lf 3277077) (lf 1044942872669454404) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 90119) (lf 3424537) (lf 1153040265016705092) (lf 90119)) (node (lf 104464276209806) (lf 15033172035) (lf 104464276209806) (lf 104464276209806)) (node (lf 12685058221) (lf 98967589650476) (lf 12685058221) (lf 12685058221)) (node (lf 6241820749) (lf 828743704692031500) (lf 6241820749) (lf 6241820749))) (node (node (lf 40133852209159) (lf 3293511) (lf 40133852209159) (lf 40133852209159)) (node (lf 128105521160357) (lf 9664364560) (lf 128105521160357) (lf 128105521160357)) (node (lf 15503794375) (lf 8855301946572114755638) (lf 15503794375) (lf 15503794375)) (node (lf 7047274535) (lf 129752305074196) (lf 7047274535) (lf 7047274535))) (node (node (lf 1171471) (lf 3219847) (lf 1171471) (lf 1171471)) (node (lf 16174669997) (lf 6641539521041959993372) (lf 16174669997) (lf 16174669997)) (node (lf 100344237589254090412032012) (lf 1107970729612066824) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129856929839) (lf 127554489745446) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1237015) (lf 864783498371137576) (lf 1237015) (lf 1237015)) (node (lf 11437512784544503578646) (lf 7895990176750040891422) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 65426781003847) (lf 140753058881640) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577650871) (lf 882806693040783396) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1597587) (lf 3195173) (lf 140753326932048) (lf 1597587)) (node (lf 99517413531813) (lf 6420169578360718196752) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564855) (lf 123156845821996) (lf 1564855) (lf 1564855)) (node (lf 1585320401323098192) (lf 135249326424076) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 756683911430455428) (lf 3490133) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 15772016811) (lf 810740295393411096) (lf 15772016811) (lf 15772016811)) (node (lf 48933703852101) (lf 900825484228100160) (lf 48933703852101) (lf 48933703852101)) (node (lf 7584161895) (lf 1098959680724140052) (lf 7584161895) (lf 7584161895))) (node (node (lf 11745239183) (lf 105564055535640) (lf 11745239183) (lf 11745239183)) (node (lf 16174817425) (lf 7527046286976412385308) (lf 16174817425) (lf 16174817425)) (node (lf 16040681671) (lf 10067337238) (lf 16040681671) (lf 16040681671)) (node (lf 62129856946281) (lf 108864805060676) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118209782145171) (lf 11544059948) (lf 118209782145171) (lf 118209782145171)) (node (lf 135801968320663) (lf 105563719991326) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108004270019068102) (lf 90169080578056) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 17181884654) (lf 1153049058962374692) (lf 17181884654) (lf 17181884654)))) (node (node (node (lf 13221568645) (lf 3506477) (lf 13221568645) (lf 13221568645)) (node (lf 88859811084653856798556166) (lf 756683907872915472) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1153027620231151800) (lf 109962840309806) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892547) (lf 7969876222341210996748) (lf 1892547) (lf 1892547))) (node (node (lf 42332338626571) (lf 3514795) (lf 42332338626571) (lf 42332338626571)) (node (lf 12684992677) (lf 11677319192) (lf 12684992677) (lf 12684992677)) (node (lf 128107668906183) (lf 8855355999663247949896) (lf 128107668906183) (lf 128107668906183)) (node (lf 1080992019110461608) (lf 134150485868566) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1225023080250851336) (lf 864780749122306076) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 12282388627) (lf 864776895999770652) (lf 12282388627) (lf 12282388627)) (node (lf 53331750363153) (lf 1269840) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175177961) (lf 15838576720) (lf 16175177961) (lf 16175177961))) (node (node (lf 10330573011789929414664) (lf 12886237248) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 516157) (lf 810740297540993064) (lf 516157) (lf 516157)) (node (lf 5973385289) (lf 7969741112153366380552) (lf 5973385289) (lf 5973385289)) (node (lf 3326211) (lf 108863999836230) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617434119) (lf 3408193) (lf 2617434119) (lf 2617434119)) (node (lf 1333088032240467976) (lf 7084369458605781860368) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 125907840344261) (lf 8265006135112823734324) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564517) (lf 108861181181966) (lf 7852564517) (lf 7852564517))) (node (node (lf 86321394720901) (lf 3244399) (lf 86321394720901) (lf 86321394720901)) (node (lf 11142328842320922066958) (lf 13422362648) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 15772262603) (lf 1008923970718318676) (lf 15772262603) (lf 15772262603)) (node (lf 13429734148749317144620) (lf 91270471270436) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 15944596496403) (lf 756694358199435294) (lf 15944596496403) (lf 15944596496403)) (node (lf 101716973625493) (lf 6641584558137745408030) (lf 101716973625493) (lf 101716973625493)) (node (lf 1089988771729391762) (lf 101166076878884) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7852564565) (lf 130857722298476) (lf 7852564565) (lf 7852564565))) (node (node (lf 85837127663780156267462668) (lf 1080976073842098252) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564843) (lf 8265060171711282511912) (lf 1564843) (lf 1564843)) (node (lf 778323) (lf 7969885227341442498568) (lf 778323) (lf 778323)) (node (lf 3293453) (lf 140753059119208) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138821) (lf 3375389) (lf 1044943972181082182) (lf 1138821)) (node (lf 417827) (lf 16107724912) (lf 417827) (lf 417827)) (node (lf 4362592311) (lf 8855301941074556616748) (lf 4362592311) (lf 4362592311)) (node (lf 15101304989) (lf 9002686724887965515788) (lf 15101304989) (lf 15101304989))) (node (node (lf 40134926082057) (lf 3539273) (lf 40134926082057) (lf 40134926082057)) (node (lf 15637749897) (lf 131951059927056) (lf 15637749897) (lf 15637749897)) (node (lf 8486466154191170060422) (lf 918834385179476022) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6912794663) (lf 7231862348601457147924) (lf 6912794663) (lf 6912794663))) (node (node (lf 25840603750411) (lf 900827137522073616) (lf 25840603750411) (lf 25840603750411)) (node (lf 12953444497) (lf 7895918118056491204636) (lf 12953444497) (lf 12953444497)) (node (lf 100344827939109294114897932) (lf 85221547048972) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175194347) (lf 135251071254566) (lf 16175194347) (lf 16175194347))) (node (node (lf 17044108140551) (lf 1080956280485314600) (lf 17044108140551) (lf 17044108140551)) (node (lf 101717107957927) (lf 7084360459103108497438) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151126) (lf 828739306377019400) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986815065) (lf 1098979475154960420) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 1409359877) (lf 3326245) (lf 1153051262549065832) (lf 1409359877)) (node (lf 125906229502117) (lf 702640712344371216) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581121) (lf 98967723868206) (lf 1581121) (lf 1581121)) (node (lf 140752589652184) (lf 7231862344203410636812) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 900812294115631238) (lf 3424599) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 59927477723173) (lf 963862685005709336) (lf 59927477723173) (lf 59927477723173)) (node (lf 48933166948361) (lf 7896125303430559924288) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584161865) (lf 1153049057888632852) (lf 7584161865) (lf 7584161865))) (node (node (lf 96217938911367) (lf 5637693464) (lf 96217938911367) (lf 96217938911367)) (node (lf 1080969475363537040) (lf 8855220867485170778140) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 15973564614) (lf 85222218137622) (lf 15973564614) (lf 15973564614)) (node (lf 13577312605488510992464) (lf 129755526299716) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 118209782145159) (lf 918829992434565166) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076626847213796245654) (lf 918821191039942686) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108003719927611542) (lf 108860778528776) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16510730430) (lf 1044936279760633894) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 11074183301) (lf 3424565) (lf 11074183301) (lf 11074183301)) (node (lf 100616656707719) (lf 6715389541134645952528) (lf 100616656707719) (lf 100616656707719)) (node (lf 680003) (lf 112161863598126) (lf 680003) (lf 680003)) (node (lf 1925283) (lf 1044912086343876620) (lf 1925283) (lf 1925283))) (node (node (lf 42332338626565) (lf 3228003) (lf 42332338626565) (lf 42332338626565)) (node (lf 15906349229) (lf 12080021528) (lf 15906349229) (lf 15906349229)) (node (lf 119310502109321) (lf 13422461000) (lf 119310502109321) (lf 119310502109321)) (node (lf 1080992018976014504) (lf 9002758787979561713686) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 9731956873) (lf 918823944650850332) (lf 9731956873) (lf 9731956873)) (node (lf 1482805) (lf 109961632350236) (lf 1482805) (lf 1482805)) (node (lf 12396644407632368042000) (lf 15570526312) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1990771) (lf 2097232) (lf 1990771) (lf 1990771))) (node (node (lf 237595) (lf 109956800512067) (lf 237595) (lf 237595)) (node (lf 1007677) (lf 7527091329569755938856) (lf 1007677) (lf 1007677)) (node (lf 53332287234073) (lf 972878683709308936) (lf 53332287234073) (lf 53332287234073)) (node (lf 3514795) (lf 118759604551760) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134560903) (lf 3522881) (lf 10134560903) (lf 10134560903)) (node (lf 101716168335525) (lf 100065222246416) (lf 101716168335525) (lf 101716168335525)) (node (lf 1026932878649893058) (lf 109963242962996) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15638241477) (lf 129751902421006) (lf 15638241477) (lf 15638241477))) (node (node (lf 112710479126669) (lf 3375473) (lf 112710479126669) (lf 112710479126669)) (node (lf 11745452175) (lf 13690830872) (lf 11745452175) (lf 11745452175)) (node (lf 1679437) (lf 16107044948) (lf 1679437) (lf 1679437)) (node (lf 130307900154029) (lf 11006509092) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 46732801155093) (lf 900806791724818462) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322458773) (lf 7895963155152276619294) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135043605) (lf 101166211096614) (lf 64327135043605) (lf 64327135043605)) (node (lf 134706416615604) (lf 134156391448686) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 990895282651873428) (lf 131948912214083) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1400987) (lf 11274977320) (lf 1400987) (lf 1400987)) (node (lf 104576584825608356753915930) (lf 972852292208951304) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3375377) (lf 140753864425588) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1138823) (lf 3490077) (lf 1153040265150922822) (lf 1138823)) (node (lf 1466531) (lf 819734300642705424) (lf 1466531) (lf 1466531)) (node (lf 4228309023) (lf 918828887621337132) (lf 4228309023) (lf 4228309023)) (node (lf 6510338079) (lf 107761535320076) (lf 6510338079) (lf 6510338079))) (node (node (lf 79791760605869320014209030) (lf 3178833) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3154485291) (lf 963856087935844376) (lf 3154485291) (lf 3154485291)) (node (lf 57729259987013) (lf 112162400469046) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 1062950677062189076) (lf 15638257831) (lf 15638257831))) (node (node (lf 9961448981879765196806) (lf 9664225296) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 11611218065) (lf 6641584557038233780252) (lf 11611218065) (lf 11611218065)) (node (lf 121509793800333) (lf 738675560569667598) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194287) (lf 1507408) (lf 16175194287) (lf 16175194287))) (node (node (lf 30238650327059) (lf 783720904101576748) (lf 30238650327059) (lf 30238650327059)) (node (lf 105015777091735) (lf 7379517371482252951582) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804250415315) (lf 78074452492296) (lf 135804250415315) (lf 135804250415315)) (node (lf 206716105818200) (lf 8707745998485074772004) (lf 206716105818200) (lf 206716105818200)))) (node (node (node (lf 2483134469) (lf 3309863) (lf 2483134469) (lf 2483134469)) (node (lf 8412490009117514285188) (lf 6420178585559972954128) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 175926223028284) (lf 819750795330633774) (lf 175926223028284) (lf 175926223028284)) (node (lf 106994141370981130044981282) (lf 8707601870102859120652) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9597722763) (lf 3440987) (lf 9597722763) (lf 9597722763)) (node (lf 11068532857727317475340) (lf 810742494416699416) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57729796874249) (lf 1080969471202066496) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807456308923179341512744) (lf 91269531746326) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 6420178585566483398790) (lf 1335320) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3691421747) (lf 7527082315773431414812) (lf 3691421747) (lf 3691421747)) (node (lf 130855441318030) (lf 11141341222) (lf 130855441318030) (lf 130855441318030)) (node (lf 1657386792527921232) (lf 17181474884) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 963870385950048390) (lf 13087653934) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101717107974313) (lf 117658348077086) (lf 101717107974313) (lf 101717107974313)) (node (lf 48934106603545) (lf 129751499767816) (lf 48934106603545) (lf 48934106603545)) (node (lf 141303419248833) (lf 140749837746214) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1105927) (lf 3424567) (lf 1105927) (lf 1105927)) (node (lf 8486285992611741450374) (lf 7379481334988652527632) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1728707) (lf 8855401021365870575662) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 8707836057283482812428) (lf 1876069) (lf 1876069))) (node (node (lf 42334217805837) (lf 3211625) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709974640019669132) (lf 105558753935384) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 972888033719779464) (lf 123158724870216) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040943787) (lf 9002893895968383074326) (lf 16040943787) (lf 16040943787))) (node (node (lf 1543675923) (lf 963859940924637212) (lf 1543675923) (lf 1543675923)) (node (lf 11363716799950764785684) (lf 963856087936303132) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 101553901350691461164236816) (lf 15838699628) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16443662547) (lf 134154915053656) (lf 16443662547) (lf 16443662547))) (node (node (lf 1302683) (lf 13422362691) (lf 1302683) (lf 1302683)) (node (lf 1007679) (lf 8855301938875533361192) (lf 1007679) (lf 1007679)) (node (lf 123159866687688) (lf 7305793433487435923464) (lf 123159866687688) (lf 123159866687688)) (node (lf 3211529) (lf 134152767570000) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208351879) (lf 3227973) (lf 11208351879) (lf 11208351879)) (node (lf 15637749927) (lf 8855301925681393827856) (lf 15637749927) (lf 15637749927)) (node (lf 1026932878448541828) (lf 1008905279020630068) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906676901) (lf 82473304375316) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552835717) (lf 3482023) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040452263) (lf 688152) (lf 16040452263) (lf 16040452263)) (node (lf 59928551710789) (lf 10402988040) (lf 59928551710789) (lf 59928551710789)) (node (lf 130307497500845) (lf 130852890460196) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 83418980840616371656237060) (lf 86867056287774) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9002839869819446395028) (lf 6715389548831227346974) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974708232082422267924) (lf 130854233006190) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16443539636) (lf 17181868148) (lf 16443539636) (lf 16443539636))) (node (node (lf 10551816850382935736334) (lf 688195) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362575917) (lf 123156577386536) (lf 4362575917) (lf 4362575917)) (node (lf 1728715) (lf 8560262102494514708488) (lf 1728715) (lf 1728715)) (node (lf 3490065) (lf 8560181070686570725444) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1204363) (lf 3440927) (lf 1062968266563715152) (lf 1204363)) (node (lf 88255274414894044227608610) (lf 963849490866044944) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953575583) (lf 1080958476085788716) (lf 12953575583) (lf 12953575583)) (node (lf 12986944728738600517712) (lf 127552744914956) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 92918464454789) (lf 3375445) (lf 92918464454789) (lf 92918464454789)) (node (lf 11745468587) (lf 756691601501437976) (lf 11745468587) (lf 11745468587)) (node (lf 44535120453641) (lf 117659958689846) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781959) (lf 891794095449096212) (lf 16577781959) (lf 16577781959))) (node (node (lf 96216999387271) (lf 107212852920344) (lf 96216999387271) (lf 96216999387271)) (node (lf 16174653585) (lf 8264898035527627112476) (lf 16174653585) (lf 16174653585)) (node (lf 1062962225558880396) (lf 85222083919892) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1958119) (lf 15973417070) (lf 1958119) (lf 1958119))) (node (node (lf 84023517546404981246148614) (lf 918828892922937388) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802102669463) (lf 7527136360068471586846) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415255) (lf 8559955857719852957704) (lf 135804250415255) (lf 135804250415255)) (node (lf 17249001711) (lf 9076689887159191650340) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 4630814725) (lf 3457321) (lf 4630814725) (lf 4630814725)) (node (lf 30239724216359) (lf 7526983229984559317008) (lf 30239724216359) (lf 30239724216359)) (node (lf 17248559295) (lf 8265006131814288850990) (lf 17248559295) (lf 17248559295)) (node (lf 1876163) (lf 1153012773467504652) (lf 1876163) (lf 1876163))) (node (node (lf 7453250302387237781643) (lf 3408225) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11611234445) (lf 11543085080) (lf 11611234445) (lf 11611234445)) (node (lf 99135754527527676485861384) (lf 117660629778496) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789388457) (lf 10066984982) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 44531361898505) (lf 878288799225069596) (lf 44531361898505) (lf 44531361898505)) (node (lf 7717969971) (lf 819740899725983772) (lf 7717969971) (lf 7717969971)) (node (lf 62128917192781) (lf 13154607172) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419363561) (lf 135253218738246) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 48929945346069) (lf 963870381587218467) (lf 48929945346069) (lf 48929945346069)) (node (lf 105565532897460) (lf 7084333443002902364200) (lf 105565532897460) (lf 105565532897460)) (node (lf 5973401625) (lf 828752500516749320) (lf 5973401625) (lf 5973401625)) (node (lf 3195139) (lf 1153049059096592422) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764803079) (lf 3440955) (lf 4764803079) (lf 4764803079)) (node (lf 22542605918217) (lf 7084360451406527102992) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926090784102505085681668) (lf 7084369478396991160372) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047258149) (lf 82472901722126) (lf 7047258149) (lf 7047258149))) (node (node (lf 112709673787531) (lf 3244397) (lf 112709673787531) (lf 112709673787531)) (node (lf 61027123585063) (lf 109956800512024) (lf 61027123585063) (lf 61027123585063)) (node (lf 1044953874296242312) (lf 13690896460) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 62129722662989) (lf 8781623039076013375510) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 12013723795) (lf 1080971123422527516) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025331) (lf 117658213859356) (lf 134702591025331) (lf 134702591025331)) (node (lf 5839151123) (lf 16509788278) (lf 5839151123) (lf 5839151123)) (node (lf 16309182643) (lf 130857453863016) (lf 16309182643) (lf 16309182643))) (node (node (lf 10478020865789331144716) (lf 963882481382768716) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1548467) (lf 8265042157312772997160) (lf 1548467) (lf 1548467)) (node (lf 15034163400) (lf 8707745983091911983112) (lf 15034163400) (lf 15034163400)) (node (lf 3358987) (lf 1098997068683182168) (lf 3358987) (lf 3358987)))) (node (node (node (lf 13356032135) (lf 3162439) (lf 13356032135) (lf 13356032135)) (node (lf 12416524453) (lf 8855337954478412857360) (lf 12416524453) (lf 12416524453)) (node (lf 12027736542807803314182) (lf 131953475846196) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9003074085041038983332) (lf 108861583835156) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7527046280383705464964) (lf 3424633) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781505959233624260750) (lf 15033171992) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535388872717) (lf 85221278613512) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080994218401956012) (lf 12349390886) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 98966516703378) (lf 10603749406) (lf 98966516703378) (lf 98966516703378)) (node (lf 30239992635415) (lf 7084333437505344225310) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232775721031) (lf 17181139024) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577880279) (lf 7305658340891777351716) (lf 16577880279) (lf 16577880279))) (node (node (lf 105014031999119) (lf 14362632278) (lf 105014031999119) (lf 105014031999119)) (node (lf 4094009373) (lf 7084360466799689891884) (lf 4094009373) (lf 4094009373)) (node (lf 1810525) (lf 1153049057083326472) (lf 1810525) (lf 1810525)) (node (lf 3162391) (lf 1062957271447371844) (lf 3162391) (lf 3162391)))))))
set_option maxRecDepth 524288 in
private def p36176 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x428a8accc6b22af0fd41fb8c06a2ab109c3d551538082029c00b80fe837339ec0e18f18836b06e400c81b4a2a336ac78d82651dd1453e6cc8db906a6369a8a6c211009608ca8a5c4130c2e434a8a4c4e50a611dde78c8e7b037e3ae23b8c7770c7a1dc2381c01f01c6415a37fc7030c761bfa8a3c60d0a49211647b8844a28b1da465c51438a6a14bc05e8136a2830a5c174513f8cfa08ea89ec0b701f544ee3aa876ea27319e43b75137825600a289ac39907260fc212dc4250852096a899c42307513f560ac81b29fa73f447ea87271fa5236e43188daa26319d4841512fa25e3f42110c20b006e0ac4110512f9f9e1e447eb512d82b20602895c0b7026d44a605b80fea24f41f41f8875d069941be0eb906f0bf9449610991238d42096a890c60d0c59447e316911d8be614ba88dc4510c1a11da42bc90110ad4466228867908ed081e214820683e307540f85117816e03f288ac215054200a2479cd050f1a340243fc05f11e51ef63de887f08fd444e00d865491f71a3c23fc44b08fd11be228846e9057112c03584808ed7199c112876b105623a447d511186820fc2887c379078944360be8378a21720c43ea510982c216642b3510794ca1da454348278126209c882c9070fad43fe41888d491ff43cc44b48f3889611fc04988a390fe24143ea489d9202228a3e5c723026e14c23e0c451099e1d6602384748aa719543ad85fc8a2b186c3dc45118e7619cc37c86fb09de1d6428c85530a2214543e5861b0eee3424357834f05560b2c6a38d35113a209c3e088990a9e076c0eb8139027a050468a8cf705f201b409b47cb8ce61cec37c87590a221ee42228d3a8a2b1454339873b0db61c1439888f30f9623fc87f87b9062a44046a750ff8ec618b42d8879a8aa719cc39d86f90eb2145428c86fb055613bc87f861b0f6a144431687770eda191416587232206441409c8d4f069e154a44ec20b006e197c11245539a8e342469a8553041600dc32f889d05e60892882c34f0c360cc412e8d471a1234d41058037043a209c6a787c1113234ec2a6828b096e33da881c4cd0d8943fe821873b21fe1442880c6910d8d43fe1f681d90f72100c3398777088a0b2c1b890eb80a205f23acc6730e761be437d87a321d643c416782c107e21d643b650fd8016209448287baa1f7082c8438224a1f3104421950f78f2e43d63e588fe88c31124230447b889611ea879c90510fd43c62fa85fb0a39001e00380d8a1df082c11050ed80de02a2875c6730e7643a616886faa1cf01cc2984a13943e285c0cd8a12a1cb01fc29850e3889219742548460a1c319cc3b645118ce6144428a876d0eaf1d5c2fe50df853e02ec09b50dd82b205f2082c42d0f590406080800f0209436e2a08144a1a7434c31050d98f0e1eaa86bc1d1082e06440fd50d58c46434e21b88c5118e21b2287c1d70409142628485e50a1d43463da90cf88421eb2142c61903a2064c0fc81858b1e423440f417f82fe00440c240b18422011433d8369050a08e2057c0b1001a02ba866c06f015d432e0288470a1931f5c3dfc00b0f821efa403c901100d431e21587aea18719bc2374f0184260e6c13d82589ccf016c02e805f00b2015c8618e671d7a3c0417a82131e2a09cc1cd8252a18b197c11050c38282016c75f814100ba015c78186a31e2e084c139839b04b1430621387a8a17f084c34b827704ad42f61a083aaa17701440c050b982b206da471c90511c542de33e805308e521ee45d887aa16b241c413482f8eaa1e223e4c15b07e10bce3e4882e817f076c05f42ed85e60bb41f850b38c1a42a6272851c8fa3208c31187d11191206e854881aa163096c34e86a10f5d42be3508258a15b084c12d50ab82b206c2820c60f208142a648588bca14f192c3b750a58a5a3ce2103c1d7026a081a845c1d52115428e39187aca143084c351825aa13f100c223509d8f6633023f2c8fd0fc942260ea9088a137338c3d88ce48ffb23a43fe48df91fa237a84cc60f16a9425e3aa876ca12b183428e48518fa22142849c90710e9424635182589157242c455508f902222fa421c909108542363e588aea1171844844c40503e1421e43d88bb1059410e3089042909f213c4808812a10b21d448388d6a1071b4c37d48f58d261b12367cf1b0f223c62366c6cd0c721b3a3e6c7cd11e942061e48386a0ff03d40f8507d842a085c1f8507b89d217f283cc6b10e6941de3c6878b1ea141d62079052a0e71f343fa8144a0e3219c408c90910211fde43681450f9f1f3c3fb506f82c20812836c867109b2424426506b88aa115c2fe50698b6a156c2ba50678ab6163a832c0f7045a0b5a831c0431b6541861a0905ca0bf0fe45a7505d853e101c1f8505b82ca072282cc5590bf91f4e3e988ab0b1d415e0f881ed08120602619c411081e30ca82ac2e907b20e1a829c337070d414633c8474a09f2094418c905106121be3e8886e91971ef44658636909723dc425484992162122826c1590051412e0eb8206a0930744209843703fa411e43290459216206a821c1d501f2410620581f0a07f104481ec3f9039e10dc068886d03ca205e3e78816a077073c06881e52073051421dc81112121fc20f7c1d503dd10e621d83c7087140de0e7860507f2078a313c1d10c2e104c0fd46258c4e17843125035881e10e2819c4eb0a5d) (ReplayFast.packedGroup 6 0x431245bc66f220522d63d8909c83c7073c0f141f783a207da0fec1d103f921c6308907e843f082c10f42258416089210ec20b0439088e105822283cb073c0f241e7839e079a0efc1cf03bd07860e781e088bb112422e445f8892117a232c44908c907ee0e881fa83f307440fc424b841a092a121c20d048512062258480848f08341234245841a0912241c44b0905208e4388822903321c440c480d90e220323fcc8710ff1229e46388c490c7231c453480b918e202a3e3c8630f8d1f7643187dc8f8b22ec3e248879176221a3f3c8bb0fcd1f0e47b87c2912b23dc44a488d91ee223241fc8f7107d1fd647b87f491172404445483d920220f23a9c9090ea52176484885c8fbf24243ef48919212224242fc90b10bd02d648580b490a7242c429489b91fa226a3f1c9070fc51eee48287ba8ea723e43a9463791a618da459c8d10c6d17be45c85ee90c322dc2f7485f916617ba42ec8b50bdd0f6e42f83da8fc321841ed47df90ba0f6a05ac7df01691f0e3f080b480171f0c00547bb8f76002a3e2c7c500151f1e3e3800aa2ef19cc8bb52418c961bea8dac065236948fe307862ca2cf01f48b3519980d646628c8c4a32321096e109825aa27f084489f42218cc60882884c457221123ee03588faa197114486550c388a2430a820c1d520814266306909882c707640b142a9842a0aa212bc21304ad0956109825483d707540f541ed83aa07b20f9c1d503e508ee108823a8473084411c4235842208d211bc211046d094e109825288e31144238447788a211da247c453091d0d3610b834c8acf115c2b34233842208ca101c1d7040508060eb820088e7114423943a780f60e9a8f9c69f23e53c0603d8f00a37b01dc8de50d9884e4362850c07f214142de22890b6a47b0a2c91dc151014d48e608c8028a46f09e48fe523580e2084c13a82f504ad48ce2f98532a46319e43ac522f8516053c053522d829e463216ac2d507e148ae00f80fa87631324229859b076148a62f98530a37319d48dc522786624174199506188464182912c34f0301488e0388279235120e64318838a44311141e2521f8166044a90ec38f07e1486e09b832922560cc405d874905ad48662728520a1ff43fc35b5217808e133c8b550af8da640ca1d3c213074e42ba8bdd17b0d6d48562fb85aea427084c1ce86a104a94846272852e84b3084c12c8257071e0bb2381c6110e0546a610991a8a41f22fc450c9091141483613991fca41741c421851ff889647fa848c15d0bf90d96109807f0d4609cc8488257071e0bb41b2877088c711242314249841a0922904c27307360f0a903c13b0125448e03d8213074e448a902c68508fd47f610991fca40700bc0e18094a40304b401451ff8b061202457c5ef115e240445b51fd873642428d4c6a12351236e3ee88db0d6d47ee39190c6a3f3441404a51f78c1a47aa8fac157037e067a8b2c07d22c947ce229807d0b4a123a8f7c28f23dd468e14791a2a3e3002408a51ef8e821b2246ec90711b947b63a08534a3d713942fe48e783ea06ca3f4c9050fd1233e31b88cf0e1623f447351e9808602b28cbc66f232d11d6228804d08e9479e3d8863090b7242c42d83daa3571a548d551e5859a054a8f1c40706f14786106837d07320ed412582d90651473e8e791b4a3bf476c04851dd8cd61b4c39c86fc8c6b18d423f51db8fba218c444847d889611f28ecc0430151464e03591932331475e1099090a3ab010c0535193a32620e28e9c45108e9474623f91cf822a1fb444151cd8cda465634986c690eb21d4483806b2329472e01e856b02ae118c0cf88730fff24143ff51c98bee169a8dcc451009a46e28e3c59f073e06d28e2c2ef07e10d8e1b1835d07e1470e272853287330e4c1cc82cca38319bc3634205840a44aa8dfc157033d459634a8453098e45928dec2f5217d46ee3238649005146068c08886a373146423951b78a2e144c2fe51ab8cde46aa8dac68908fd464602f9190874b09dc3a386c687430e841d283f0a367130c36448cd920e233431b51b1842609628d7c695098646b633786ca8ee70dac3b95195910223ea04cd1950121025e04b8001013146ae26186c4a3530e7412c51a7889200cc231519788a2465a8d2d1750df1468e3a086cca343204440e519f854e0fc2882d10510e946760199172a32f01448cb519b8d2e09dc3a586c6a333083434782489e031a5c7805197899a11d28cac7dd2327218c44488faa323112c34685810901463e17b90bea31b0a2c057518b885a143a8c4c37d07850b3616682bf07e1461e8498880a30b003400c836b0301460e3c4869921a1460645d88368f7b1ef4439517f85a2146407f517d8b3217f2476c8390da21c9c43188ed0e1945ee87988d4a2f30b340f4913ca2ef1bec8bac64b0ed945ce22486650ad2118a3acc453098a1d628b8c7550cf219528b7c5df090a17628b6c6790f814146228905091d30e04474419d889612040ce880111091f6e45d87daa2d701bc05643b18d3e01cc24743af875e0f941d851698082052c89448e9841a23a241ac8350fdb23f43f651678ca219148b2c59d091d458e008800d0361458600681b2a2bf194c32282f500ee095a474c68700ce0922400c8e910010a46148837b89a602ba1bbc37b07be0dda8aec4850b4d424603f9090a2b71c543d350a38856)) (q (ReplayFast.packedGroup 6 0x14d400484cb1de5155608484fb9dd21e3c9118efa88bb17442dd8afa833b107c82541178d2219ac39c86c6822b184494141099cc23b9c004811709a63bc400484911dde1ef447d88812126045c268924b0212054408a85c31dd6384401c9242822b04e447d88891072220c44d87ed0d1e018c47f855509de1c947c3811509fe13f471b866b22021b1c71c864305c21bf4125831b231104560318e2f0166140408a8f9705c219ac8808f988213002424887bd11f62204849811709a2132c269924b1c1629240ce8eeb1d6a49c40848e790afa3bec34991ed1dde13ec2e586c70cae19ac22e84fd1de915f63c68ef91dfa0dac91044fb95f624142a58af882131a3c2258063041a055c0df8108833b382c00484d10996134c3528491010613ec7754109807a1efc084819c89f713ec2dd8f93107913ee77788ff148e13ec278826b107629cc2c1857f0afa34a4696885e94e724145444a49a3da29247cf8efc94931e347c785350cda44023dec009022e132c7764117a496292408b87bd1dce3bc47798009099e124477788fb1102424c775892914e605447084a738012124477788fb1102424c03288891072133c77589290d1e112c7748a730086029c8c28d351c223be43c58efb1dfa11148f04a739dde424c9398e79007a438c27784fd2489242e27e90e291cf239c77847bd80121ef4473c4c91dd91ef65248ef082ab49d42a841179492492c00484911dde01bc66892591752019453981171f061ef47154117801211640328eef089601bc66892590922083434788fb1102220c44490930fda20e471a81550cba239c089811700060b8487184631c7213f471b890b1c0a15bc71e85111c7529ce5398f81099e3df2539c065089601bc6688491041a1a3c47d8881110622243f688391c6a29cc2678e2f02aa487a539ca731f112ea65d48f7f09923e025d4cba900de08340318bcd099238c47ce4bcd80c608347d188e71c652ea65d484c917992ea67cd84c51f29292692590b117523b9c77980631dde00242d8845909aa01cc668925909223ba47d08e10948f29242da8a46a16311e47798efd0f1e3e7e858853497533bac00484c51f3a1e3c5d48f9e91ff23ec47f854ea49b1d04880445f8ad6117a922cef522a70b448a9523b85b20cb2917c66b0d8d382e0378e0aa3c30f0c8f083c4a2f7109c1f84e8fa0c20f0a0aad09300c608340fa81b3036a3f540aa837d0496043c3df8e8f1c5e00f47024e8f925200d47474e91888a1d0c1984e3191ce38c2539c06f11a638cc059811303ea06cc7ea815522f63a4241eca4914e609ac41e8e9390d210e271ac06f19a238d4059811303ea06cc7ea81551d2645ee01a87c6a1631e7c77d4391872206da7d0c0b3125200e427f887310ee1fa43f2889b022a03642a882d905561c941958f93888a3bf2473c449016624a401c88e710e5382e92d80a699a3010491d48e78fd21eec089815511cd2f362678f9297533e843cf853496d717442dd8a1e95c311fc395917a93a323544b8d0f311f525be306851a80130024038896f121242c24b7c275001124a601c92448bbb19942314009801249ac94341a1832a1202004ce611dce3bbc926922f1252492c057813912e225bc0a88eed0bba018447d8883110a1fb440089d10226045c00480b3047e06842ed8e0a93a348bc77788fb1106226c77981931c2214d4358855119a2140439e8ef48bbb2b842c18ef31dce3bc447d88830bba226c358861b0aa925c69268eb4925348bc9268eef00e6493c92580af015a04e401580470082010c494496f979a49945b5492984063ad4030892913a22ea44b8818d12de02cc70849d180c23bcc773818903263844775820d13a202cc92e492980c224a47738e111dee49cc05982e10fd71fac08a4b6b955a2f740c98b6a979b2ab45ee81951799002e0058114a51319bc239522f8bb648ba924c34106e548be777922f00e6241c9245287a34614d2942c07104ea02aa941c40503dd4a0620f8200a4ff0d0c0b1527d8e7e1b1293dc34702c5497692e924492df044c4b7800b8fda002a93cc0390d0a49148c384808f7b00e492286850f7949de13a8071213949d644d88769c17382c2c18e32a4e7018c1068e791c223ad40ab803501661efa938ceed1de2160c75a526f8cea4862936c74b0d9949ae0398906a4d31a4429a52678cde474a932c4250401231e4638534a4c713a405f52618f8a20da92fc4ff08c118d631a8460a4bb1eec439524d80de493492dc01120754966730813d1c21495e84292509f0f3e1c27f8e2ca4ab494432e803d11ae424c23152538b76174457052518cba1ada927c69b091d493603780ad24970a2c77452499de612cc7785247a3024662922c4ff21c5490e27f845ea2e345c447d523d8bee14c2917cef109363bb28f7c7430655036e06d8028921705644858fd4a397183c20481f0a2f3183c0f64835822a20d41235171911220e412351038e7e1b32862d2330c5942c629a909d85ee41fe34e8256a0af10b4825503b8366242e0db842520952426351848e920f1a542474905a45218b2480c1bf239509661398258833b01a40ce476b84161daa47ec1d520ad23e61ff903a8a231b4c28848f7842642c2367c6cf1e41234e020923c91a301b491748c78d2247ba1d2c66b074923160a69178917711448b848b98416) (q (ReplayFast.packedGroup 6 0x1b22955c1c10b064aaa9c9c63f0c8200a29c8c4530a5d4e3e3a286c6a71b132c365538b83b2076c228804700511f8e3f180d8a713045c29753878d2e1b1a13dc69704f61b1a9c2c6430d8908ee027823aa3a302cc8e8538380ca4742240c05f09014e060ec81d502f946ee0ec81d70b3a06ca87dc1d903b646ea41bd199106e221c2414b2789222c9c87d8460964f07545938171182d4dfe2309105012523ae44388eaa6fb185c9a951bf8af60df402d81bd237d4dee34b8256a6f3114c29b4d0f882610d2686cd0f0a0213f46864d0f9a1e140c6bc53778d0a21fa9bac19303f13bb6351807f1dd94dce1b48234a6e3035c0f2536f8dd61bc432a536d886a215c434536b8c0a4b3a9b4c46909bd4d9e0d281ab005108ee1b7823aa6cb1dec3b28796a6c7022c0a45361884a06b4287535f884a06a4100535d8c0a4d3a9adc605269e423c31053598c0a4d3c8478622a6af18940a287f98ff223229aac0f503e54d4e0fe82bb9036188215bc2bb07960ada9a8c1070a6d485690a8536a69f0ffc06881e4a69b3ff46f88499201d4d2e090848d0a694d269398530a68f156c2db8574a68b0fdc984534380f216ba11dc67b04754d062f684f10ae54cfe3d8933d8e2e4ce299dc4270f114ce621587aca66f03bc0f6533584e60bfa999c6a104a94cc62b18162a65f12348a4532d8d622f8a995c07704a54ca614b86e3264f035c15c5325a3ae14d2991c4ed017d4c8633b8236a14f19cc85386fca63f1d6c2b3531d8c1e4c623aec5c315bd056e3ae815aa637100422353198f6a18c298bc67704694c5611f82e2a627183c31848478c1a479a40bc847102e079a988c84905d14c3e8f98534a61b03bc845530b8b8615d2984c29705714c1e272851aa60b10cc1e88356a6071c640938532a603156c2da858ea5e713b497952ff84a244ca97ec6f30dda195297dc22706860dc297cc42725ef1c543d64fdb8d623f6a97ac22706e14bce08d80bea5e30d041ba52ef8cea474a976c24f07514bae3d88632a5d3215c40f52e784aa428438f8534a5cb1a7412a52e38c1e07ba96fc40b25bd2146454885106b14b8640c88a8920721bc48152df8c1e4af296ec5c316994b6e3588736a5b3089c1b952d78ed21e5a96ac23f07094ade31e92b6a5a71da43588fe490b3212c42c41238852048a968c5bb0c494b3e0b581e2a59b458c8b552cb8bd2142a964c60f25054b1e0ca8386a58b0cdc42d52c1a582141a961c3fb0c0e035c0b881e68247048c82552c1912a205295fc67b04694af607681f0a577204440252b98ce61dbc95bc64b0df14ad60278232a56719c411a52b18c1e4222957c60f03e14ab63fa8820a5570174251868f012a228c240526b899649aa8d9c66f2365413603a904c869b1a3c123415b82b60d32954c6d707e10bf603b82fca54f197c01887d70faa42d441888b904462ea41fd829725454a9604a8e67012d4a8e343805d1752092419b84150fc30ba442587e0a3f347e48b952a1899a474a2eec56f0bb94a7e09c887e94e701dc5394f87805e12bc7c3529d809608da92ec04f24b92f363348bcc9ddb19f40298eeca537145c94cc04d08e14a5e33e805308ed4a562ad85eea5270aa41f846d78dae0aa2948c03301294a3e0ae8566a40f00b402c9206a51b09fc1b48238a51700b43408141250f1cac46dc8db012549f633e805323a549ce2ca85fc85870b0c1f84ae18d022b82138c05304e149c602890509efb130c8e9427184e23df292fc5290bf94976143867124b70d9c11c52598cd2118292bc66924bd493e344802d028221fa925c4e70db1491634a86c8a4870d041d652398d16091a911c9710fa9488633784cd0d95487e03f8258a2171a2c02e813f05c2024c8858246a3ff1a548f6c4c70d9547861cb83c2a36b461412c8639047208dc1ad82bd05da0fc41ca8252a30b0b1c1b08232a1c71a8c12b50b1857a0fc2856c059236a228c048508580e202b27d0c461210a1ada7cfc89d10c13e7633d82389f3719c426586950d953e66144804500e23df27cbc671046d3e5633787589f2721f417982229f0f15ac23149d193a21ada7c1c69124f93dfe33490ef210e118a7bec6970ce23bb68d882570472418411b4eb58cfa08e271dc67d046d38e693b85349c6f011c2384e35859208da719c06f014d38c602282329c5f01c413a80a69c5742d41114e0b80e6132c0554e05808e13440554d2d8c2207ba694c03f0cbe1adc46b9093216a118487784ef055645a25e6c03f244a088a5d4c68704c6091a1a8c7d70faa42d4418822321de091c12483fb06a20a5c20a87df10aa0e1a292c05d04c6480a28fc51f0be6149222fc03d08bd2bee351812704ad0bf617e869d21592a260ac92391fa929ce17e907e949300a40d18136948f495c49448978aca1d740b146d580d247fa004c0091cc10b1616286d50171154601c84ff0aa118d6310885d117d15462a88899112e424c8798634920b056485d455586820dc227dc6a104ad04261538654801304240048eef0aaa3ba49118efb09f6134c778878d1df23bf4336919a89f7019424892231df61a3423f8881212609e40388ef309f63bc42678eeb1252334470848e78bf614c241ed18723691ef632186f88aff1b5c05cc0b9055115f6278885c8aab00242aa88e689f713ec7794555821201c413a909d0aaa) (ReplayFast.packedGroup 6 0x12745704a478952291a93cc49d24f11c0e0078702a4df139493751bb8c2a46ea6bdc6671af54dd602f93b4a5b318649ba52cf87fa4b3a952c02d2549495e20392d88a4b12e42924afb80fe2bea929c03724ad3dfe01f8f7e8723057c1c8517f809a45fa3a9c5cd24a5074e3ce8752816b074c05a47c383a61f0a9e1c3ff26e14f063069218a4b300fc92c510f84ee443a1a6c06b069946ce34a91b2a33b12bc8ce45dd807a17729dfc06f1fa94af620592bca30b09fc8c248c580922312438c1d510e14ece33c8d889c77014c71d490980fe242289fc053227d4ea62b08654a6e3182c9b853a18c0a0ff42e88621211e4daa899c24d22654e7e1fb8430a72b18249a750e58c1643929c9c429026a08029c7c52f0bfa4e2634f85a1091d49be937851ca61f10b409287af261e080a9c0c7b921454dce0c88626a59718543028620a4cb06b49324185830a07ea956c1fd255a051a95cc5330be618aa922c619032607ea840d04510ca207c42b9081086147f608381fca3e3049482551bb8b66419a8d2c42d0f55465638a8104a323150c0a25171828a1fbc3f8904511224b2c0fe512580ee4492843d0870a65444e02892eea1ff18440f850f18fa207f2872c0d303c9329e2e18ca6a10f44ac03c852e9f27180c31143d1881e10c21c5c04505024c821c4c38b07a20e226c5c25b0a1d2ea602e8ba89b13014423b4d85807e19a42314d838ce646926c0c04d020535ee1a982229aef01ac5704d7584fe0dd26b8c07d237535b687f82469ad70a343664d078cd2341a695c669007e34aa682c06b1a09341e01f8d069a5717741a98f929a2f00fc33490ee9a2300748894d0788c2421c8774d058d1e45c250ac6f901ee1bea508ca11142a05b45144a1182e205bc5084d039aaa340633a804d0a3211da67dc65d08c11fa6244808085a7012c169478d8cd64e3a0cfcd55033e0fa43f4878d0e0a1eba479cd3504be34da3f4c7470cd609748ca478d84ba045c47987e90cd635cc12e8d6d1b06362c1658d7726e61e346c448f384ba19ac3a3938690f7014c99047e98e8e1fa4335825d0d8e19143b647e9801235cc3a3866b04ba46544798d06833f35546b9800904ba33ec0cf867705964dcc3f493a91a0634043c88d048fd335540cf825d19f64c8400683e9235242743d7419f9aea002467c8d71033e003403b8d170fd204e409d887b1a211fa612e8d7319f6002467c90e51a5635c46c0819f00fe35ec2c184a31ad600c40e0805b23bd067e12e8d7319f6002467c90e51a5635c46b580311b02070402d85f9235236142d590f1033e1f540488491094624246bd419f8b0a070402d825d21e61fa43ff91911af6438c8eb82d905ea0df468b91f1033d43c60048cf91ae204e48788d17027e35f2872c1d90bf2075c03d83a7073647f42d381ba9ae3099469a4cfb801233ec6b88cfc99f7002412e932119f60974006909d248933ee67d8cfc9acf359c67e4d73801209742fd90e51ae619ac95c50e584ba17ec2fa93210596012c029851d270135ce12e85fb19f24e849d985fb21ca33e243dc1d503b621ea6b6cd7304be35b29c0d39f0dfd4ae68ff9388a48b17ec9d085329acb01449c04cf99aca33e46814d198f0e0eca68bcd1904ca345a695cd3104ca34aa6bac00919ed35be2228d609acf35bc12f8d669ae335d41328d669acb35946b8825f1ad5359613182651ac933ee6ba82631add33e667d826119f1474633a846ea21f1d1c34b9394a1e3076c0eb82f5026d21ee16880fa85a719dc1698236874b1a5c1d24009801234ea364c14f0a61002612e887b001207640eb8d2500de06cc0d8839f073634d49e087470d9121ee02293208d931b342fc84cb09a6169a004c25d001200ac02380450082010c878863b0c86443c15586ed0dde342469a8d3f0cd2351c27f91d1044a20b443d9259125212443648d4ea3a3346c1a7835325723562887d10f001143c600490f1221f4e7c2fd80470bea010428e86fea1f71d1c3359244a1e300240068043008a011c12e85f5221e43c487d831d088a0c0c318825704ba02bc69a939309a64f0287dc0af092200340208043008a011c9cf833105b2342487d93930992134c6a18d4f2762351c03486851a2a04f48e853939a3634fc6a5856b037e351c50e8af50a962bca87dd39f0bf60f8c1f6909521f543c69cf86390012010402390f10df1443e0048041008e17ec2fa831b063e14740048043008a09741f183ed21f71be4339910e8013061c12e85fb0bea4efc46893c3015a334405390fb278a4e7c004851d27161bf418286c704ba43ec12b93c11a694e2e0ec81db272500262fc84d1099e4e2c26285a904264f0400453c583b2076c326864f00514f0e03988d111cd4f0669b82611a9d4efe12e932185964c829ded10524054a3633d928ca77721cc16c8831048d4ee64a180d1132d293652680d714c14ede82790eea76b126423f53b3a13a14ca413c669007e209c87753b18bf6076c0eb813705f214ba9d0c2f500ee42749d053af84be024a9d6c68b0e5612a41308a46a7570e6c129483585c21a2c41a53a99a6e098c6a753a7a4ea11829d2c69f091d4e8e32c82630d6d4e862fd90e30a5d4e7e3a48d60a73b0504684539ba08e10d2871c07f21c54e6625b865f04ca4a2a9cbc84510d5493e24f924e89f313e442f53958cd6)))) (q (q (ReplayFast.packedGroup 6 0x3ece38282e884cf0c6413346e7830e143a133caff17ee022c21c886921ea201c35681d5080e0aac1338341084e0fc415186e711ef172c67646e7884e0d045048a05080e07340b287150f5e1de49f58797045e5092133caff17ee022c62d843910d620fc432904508221c943d283c327be09a413388f70cbe1aa47db87490e863ec43738fb2a95b109c3c3947aa95701ec90a54a981f250caa53d23d0b51370e6e182611bfd528e0c89080a90b23a40db46ad8d5a4e0418386aca8ff10b4a1d53df95fe316c5dc93df194123a61a1815906e11e96a3f8ca08d5b04e4155834f0d5a1ee46b0833104ba089c77e94a317123c94139828d076e0a2c21c8f111eca36f4432865f0d0e01744248853043e209441890f3048e0924a5394850f4a3de44748ecb036a15ec2418f410a5a39d409f8f4ea90b10e44328b891ac61e9c7b987792909529e20387ad0f561c143bc94a707e20b3414a8e2902760ba2a53c33506ba0e1c74681bd15fd528e35687b902720cc41138efd04ba0aac1a794a104e60a341db828b08723c447b28c391b7a219432f868700ba2124429821f104a20c41238249085a415608291a50a1e412c3828779030e041c82a54a18f723c92356c31908720aac3568b8929420f0c21387150f5e1e1ca5154a58f0e1ebaa51c865208a2bfc6789245177152863928f250e921d2c3a18f1d1e363c7c32c86810dcf1b4438588e511ba1b9a356c6ad0786527e212850f073e51ee38a87ae8d5b075c21c88671022219420382ab069e527c79286ad0e9210941f882cd057a1c947928ee91e3a38543a587430cc600dc78d8f1f044a1a04368947aa93f219c408886506821ab63568f24a93b219421c524b8dd6492a9e6c407279a0dc2a4dd39519d952663718f468e431c8486354978e0a1cc2153c2a7285513a627485a8a2e3150c3039170a92b1de43d746d989d61c6c36c5397a72e4d12a49c48509ad0dfe1bf85eb03f9524669e8d390fbd523e90590e4a91b0fdca45c6192091522610c8372a0731de48fd48f7885a4b9447b93f08e0f034c81c429d853a1c1c1745487821a4122a3dc8e31049426e3bc915a8d5b2d8c1fc90e5109230e43928139213632845018a0718b62fdc37a947b28fe2ee4086945705d61de438284e525ce421c29786ad235e147aa42c85316c6316c5dc83f905ba04341bf548398b62ee4a3f810d28bd52061fc90e4a8ff2fdc11f8c5aa8fb030430481e4a8f710b438a8bf716c6316c3d790e50ef2338ca2b8107238505de38a908682e7121429a400582ee00140b954778e2e511a38cc71928ed51e610c8376a8ef04d48e15475842e50a21d3c723074d51ce15183f086ff0744822884906fe216a3e7c7cf028d51c63b18376a8df0a5c15a546da26e412aa13c0f9284d4c4614b9310a8d710b49f05073a0e62082a34c18728cf080c89bc131226d515e4298849047e515a9c7d1c309ca04c49c75465866a216a16ec3d905ba0e12900c41903f90e360999200825f0b8c1ec838c825304bc09454638b3e176244bc409068605e41ba88970ed94d560bd9354a8c3043420c93e4a5cf4cac973545f9cca4cac77f545d847e3bfaa2dc845102951660838202a8af4b541ec82e2a8ab44ac0069128a8a740cc29a812b055151463b68372a89f01ec12b544d83b617ec2978533091204daa25c76d06e951260bc817b0051511e0ea84e50c22507c2975445a08e07daa21c41328834e6c922543fa08e07f25c4c41108262e22a1ec1790acd23de89188f700ee080aa1dc8f700ee412aa1cc4270f5d50de2648530a86b06540e454338c224862a18c2130ca950be1f583e106e504a60948028a6f311549bc49a586e60dd402782369347268c4d28654a85b0724405c80b10d94e4e0838146874f10ac9f8829f026a4e4c18083a705fd50ae27586d8a8530d0c0145311a622203a1bfc2e306fe07daa13c61103e550963b18378a7d71e149f5542382f200a23e7c7cf10d913a62fb852e89cf139c27482a8a8431a7c3c4541fa18e17f434f875b0b421e22a0ec42b0f0a1e04084541b9e8a3bbc1308f02a833398c73082611cd950460f7941103e1042683e810907e1505e19a83eb070a08f417f4b9b8826103c5cd4f9780963e5aa0ac39f0f5d504e025913c9873104461c5411809203faa07c1f103de012489448cfa0e210e2356cf0b1e0e3c3c78486d10d021ab43bd88cea81b08fc7314c39881e30e2a05c34507e1502631e86390f11501e9e683789053237c414540587e241f41518654a72311549c85403a736435aa00c0a709b1238e471870aa7ff1c543a650b1880e0d6c85853fd803e06da827d04f04454fee0368202a7f301c412953f787b20b929fac0bb05514fce1ad83f0a7e310b43d753ef8e4219529f6c35b05ad4fae3c08654a7d30a8c92553e7873e143a9f2c61903f94f8e20981fca7c3041c82553df821a4f760c881f6a7b710941f84e35809638d29ecc19b0c3207ea9ebc86f08714f562fb851aa7a738ec11b804509bd4f4638282e4a79f122429a53cd87d60b5a9e5c2d7053e0cc29e4c33506e94f1e174884910c91c4638887130ca94f1620481eea76b03549b153a3890a16b2945c4b7251515462498550a36b09bc8da4d77893a35da41ac06310694d0634393a28bcb17949a0530b8c024c2a90fc6a3243d473e03291ce95c3) (ReplayFast.packedGroup 6 0x42d446b9340aa6712442ef8e1c8daf02ec36b5275a4ea494aa87d50f15fd339e2e58ce6a72f4e5c9cf5459830e51629fdd3fb01514d56308840926a94e3e9c793f0a8db139465dc7150a652b6656c85bf19754b1e3be92c6a7a3158c2fe48b5a0d651b205acf25116a02d43dc5171847a4f4205ac267116a02d420481d5084241f45048c2719ea45c4a6994230dfe338c37185431e8d45c667688b519ea099c6138c5b17721064a998ce301aa45c2a99c0b519da316c13388b517722bfc2e58419141204e42108409065a075483e861110e21c0c27293c50bfa05940bc80292a660d0412783ab0f021e1c2b3553395fe2ee465093df032254c640f952f900e07228b8c6e322e1508e20481d50c2221c43819422916b3c941338c5b184e22d420883f715fe10dc43290452a5e10b42878ced0e86172c9f894631e3123de3bc876311ee1e5aa97cbb927be5184a96d4ad19e1508ea1193c4aa571d8c0b29346a53b54a494e8370aa530dc433d8374aa4f1c542729086aa4b0354671552380fa06da976c42525d94f6e1a093daa913210ca4487dea9b718642db94da934b0dcc33b89a4aa1f022c5fb44e789ce0fc2a84c04302f945c60869170a8f3516c15c40b596c6099c09c9509085e0cbc05a8267184e541ca848c5b052e51e44249045085e104409c86e105c608f4a878bb927be07dc2139522aa1333040e780b504ce1004a848c5aaa47061ca6a551980ea06c2a84cc272a0e0ffc14b9509066a51e4a8c8c27052e105469e885aa8f30ffc407884103be51e4159550987fe0dcc1ba821902ca5422a90c08b0399540e2109502aa3f0a5c1595489866a5224159551d8a1e04ac9b35509aa12077aa3cc16528f1545603680a6aa17013489e40b5816a2d8aa58c43720e253ca05ac0b504ce04e41978139016a099ca8580d12962543e216850f20ae465438a93f12246385489e83290e9608a40208292a96304e462d82670dc2542c0688e151cca526e895800d22794f862168a038a1e1c5427293f123e614ba370c107021a415c5dc45ed868252c22aec4fd24b102d65b18c5b2a2a543ca858aff19ea4f84a4d8a0714060a5c3b1834f19da03441ff860902da4e542e5881510261fd4422889d02860ae415985750062022c04286e1044617b42ae8825016a1eea9f0c41f27c1546e2a48148aa330d0465055178d5e1cdaa8ad50f2a27107ca815511a1c614d2a87cc5b08422ee4a858b63052e1064086949b208a21249ef81f705c6061c11e94d48f8f106442487c705d154363be855b0b6a066c2c750c9a1920252a4dc80f2935542e1338c26aa13516c1595293817a13ac9495507984e03445b1524b8e1e492aa82c4010f66111aa81c7b325ed54066d58eff04c63c6aa62c69129894d4644887f50a1605142709350a1ef43dc43454ff8efa156c0c2c619030910ee21d8148a5774aec0e654f38c1253caa7ed12b001a445aa7dd1d70a6d53e624285a8a9ef35dc78a54f58c120fe4a79c16d03c553c61308efea9df05b49a354ed802a009c0be54eb883e111aa74c13b1c29539e3d687ab0e364faaa2fc23f28bd539606981e0817f038405f54e3890e14d2a70d2fd28561952a6fc4e52985537611f8f10a81b0434a0654db8ab60612a6cc72305fd535e24b8de4a9ab0d041d453fb80de4feaa69c50f00ea412aa68c40702f603cc0f554cf814e532c02181ea85870b0c0f554cd83ae081410054cb8082029aa64d1370401531e88086c7298b1a4c3d754c3890a14baa60c041015137263b683789b87370c6e454bfa5ca4ccc3d754bd80da52dc05354bb8d8e440434987a8a97301b405594b7801e04daa4ac705292952d63578734a967064475c8dab22c638caa41c5670bf951a67a98f550e4e3d429b2c6930f1218f436351b1a26e466e1a183f0a0ab101c116817b06e120ee03b807b1cbd1f1e38287ac8d5b01bc0db426784ce330435683bb076a2fdc57f808b19421114181831d087a316c3d28cf5082a1ac4134883b208a2124429905527bd1d9e21084468d5b1f1c5dc826719820c0c62d831d19ea04348d8841b06821ab45fb840702721ac43b3936507520eb43c2825700ee345473683f123360af4336942ea6cb0d042038d3b26ca39923b3c267198246c420d8766a6cb0fc403a90dea3631f1c65086ad04ce33041819482a0c700440db47c78f8e099c66086ad26c233c41a0841f03ae2fdc5048a05080e0fc4287904b057a2bfc0d1913706e2176404585bf20c51f1e13386ad0f8d3a3e03891b08f8f330418187a528fe3bfa3b3c407088d1ab61338315198118de0468d0684cf3a3ca5983b7194210e42078865208a099c18093de84cf3a3c180842f15fe1ab4044808504ce3a3ca5987b9020a1c148d28779085a33d421c886921ea201c432885310920edc650840f044e281c501840718b633b42e593650f2e1e643b187670d4e18dc1c381c9066a05941bc4637830e062c1008107053a0ba431b829b0f8d1ab6217826719ea10e4434880710d61fd457f86ad080e51a4a138ce30a86051c083820319da061c2e581caa5db06a49765469941228140b2817b02f251a40e24e8f885e099c7478139085e0cc2747d4b3085e3a3aa59c42f04ce5282747c6ad03aa3a3a9c2c66b270a1be282ec42920b9099e1838266a0cf16dc83354b1835a0eb2a57c191070d)) (q (ReplayFast.packedGroup 6 0x1024095842d03aa41f438a93f12b764e449b39331a26e0d0c998545388120754216907d0e2a1214a299391236156de1a19136a1b710e443587f515de56dc86d55bb826210240ea907d2a664fd4a0583f10f120d0c1c88647299156e61fb8a54aa7710b4a9d850eab6f2afc06a8aee8f9f1f3c21c55b58a8e1504664553b802204c4095871527e24c24204953b28212f762dd85cd17b956ce10186e109da14caad8c40902f6512ea94944aa7fb005c9fe55a78ca2191c3c442db8832074416d55178a76545a838d3c320e24e7aacfc42523e14c2609290568727035c371930885cb31f4acf831b2146316c1c995a7214610843d590cf0e0a567c42d8779177210646508c270f4a0cdc14b82e510b20e12ad1c3c1088d0e4e85190cf0e36567c21087ab2b460754202844706360e4c1a383f10afe0aa40f5800f030156be20c9244ab47428cacf885b21b22ee4ad1841918b5568e5b195a315fd56b63b88f8eab570a5c17255a9a29a147aad3c3212b3d56960e48803100a214c4088387079253caad1ccf102d656862df81932a624912acfd5631519216e20f91f085b74114429885b03ee0b6c1c1559da29a4ad40f554af882e52baab1c0b52ac5566e210931aaac71dc47bb9519aac631f2688d5671a221952a5bc06d296e02a2954d58f2a310d1e00f8347255156661df8f24ab2f12448c95595873e0efa83ac40f20e9564e33894ba8d5b543c3565591808a029aac7c01f003204daac6c4e50a36147c2fa82ccab17045c28f4d119a22008c09b54e99cca53a46d5400980120b5a9fbc4030ecd41b620b906ca5ab08fc9fb92d49623073c0e88b10a6370eec98d54278816509aa92d52503ed56263668f64ab0f107c2874b5982d62d62ac2c3f506ad560e14c80c5057156060838532aaff0b44197557d8356123404045538d3e154aabdc53d029155e60b79346a95f207c42b94aeaaef0a5c1fd87dea95f0cdca5755759eda55ce6718c270dc633d2ab8c1d520fa184443884e520de22d2ab7c1b302c217f2ab6c1711d1155ae236851eaad31c549f855678042006c09b47098e121a9c39a546b81a651aaa16d42d087155963cf93e927d5553eaa783aea58b105496254358b7e50d2427c84f259d558e3b48cecaac319549f5871f0f5d557e1a483aa86970d2c1f8555d803e03f2aadc3f9086d55669ec8cecaaaf121426e548f87f2523a1aac33706a92d660b78b58aa9f041caa7555582fe554e0b68e7aaaa3010407e554f847a0b9aaa6c78723f5552e0c981c8aa931fdc21c54a5884e5292aa3c76906ad55162da92d6a8d7150ca358144a6134c24a2d9370a4c301ac930834caa871ecc851554188264e7aa97d52f102554b617c832e8daf103c9cf42fb85f61b5a175c67104710b9e17583d305cd4db633686c70c8a1dba83ad36d20e94f661fe860902e2078a974c41727b13ad60298eb4a0db066c30c838725d207ea1aac43120da0d52a87c0110032029a7cec04b1f3953c6a788f1aa967012c0248370a91347ec3bc8386a50b0fdc15a4d759aea0de2831c6b920c603fa8cfc3f705712696006817c91ef0dd402783728d73005c00680fe883b010494242678d72121c26c40b5816a081c05a8267184e2ee420e8cc107ee2bfc47b9381082610c44329045248a54b247bc41d19822bfc5dc841304ce309c1fb81d1016a32840c8843110ca219c434904510a6204487a90d703ee17842f5810723f61c8c9c0934f23861de45b18ce3070e102447b80d507b2522418683c2883b02d41338401083a52cc1a083b506220c2467a8d3b233e0fc44d282f11e2e3c743948f1ea96702d4aa080b5061232845dc813915fe543ca594ccb89224962571cae30ba6172c6654ae395e6171c5715541888a428aa23c723288d54fe0c88ec4a9f753ec17f550780e602aa4d2d507134954f61418376aa7304d4a9ac4e50e4614caa53c485294d4cc60bc9330aa67192c3218788aa4b201c40f55078ce61beaa66c2a526454fbe1b89529046d1c7638e93ee9cc719ac36386430df51b860d481a3005102d613380b502721b841da8e25876e0ca2370c267027254e419795390dc202d4133834f02721c94731840903d60dac1b3832904e60a34145825d299a389439e9536a99b398c20486e103e218441339525184d38967098e1f1b1a38447118e250d16197c0188223216a235c35b87912a65398ea9c86e11cc604e4133832904ba02d413f828b051a09cc392834f299a4652731c0b50272099ca9c832904ba09fc145828d04e61c94370834f1cc653363a495072a6d398ea9c8e629b5336d46d482611b4d4f7e7098e1f1b1a098ca9b46e184ce04e4a9c832f0dc2075420493df0e8654d4216905727e2534c9c8907d299a02dca1180ff28220044a9dd53b223954d620482670272548ea939087294717cc2769410a7bf04e4a9c8267065e4654a9c813904ce0cbc731d2f722b610343bc8ca115fe2ee49ef94a319811b8609c953904ce0cbc392832904ba02d413f828b051a09cc1a7810118b61b84a9e87490e86398c89e8011001a549c272842d27e214bca6685a52a45398e7318e6d1b2e398473495351cdd54f609c953904ce0cbc8ca8267027254e41979527020154ee2d281b6aa73099c05a81390776108422292f7065954de7098e1f1b1a384470d8e212a6b00c432f8223096e) (q (ReplayFast.packedGroup 6 0x4fc421693912496559452493cd08ee1904a8e9408a79b028c9e684dc94934a5c216878127ce1e1452483770cf252a2524c131025604d402884770c822924287556589aa4f362ec859f0a1d492e38a852f09ca40cc9f88329080e492c94b93cd2aca56de3aa958d8cf21db2ab2d297080e508407e82d7078650baa10c407009a0144a0353cd83ae10b483e834127ce1e1445d8372a4971c5429784e509aa1364aa88abb014e08b402183c327992aeea5685d894071c549f8842d0e961d2403395d92842280c18c8715085a4fc4aec869f0a52530cab284c508ce13042349097063244f438a94c304ba4fc4098812b026a10b40eb93910e4a0d3c9259411287654cc9fa940b2b1a4f7c9458b6b0ba22a5e55d85bb01a22a5aac6d1850d9d50c670e928b9ea23d0c7aa8f051ea636cc32c805d2515492e216878127ce5634a178293249650c2ac6c21104da2924a6a55658c36147c89e80a30bb24da2a10c135085a1ecc1948a0303ae10b4203907d0a521c549f8874927221ecca61958d08ce11a4ab29137282250841a18755057a0f0c1b9558d83ae101c83e851f2b1a03dcadb55d98a52075c30d861324be528c3ad906f0acd575e7a88f2b1c3a291c7a153ad9eaa4eb478255d58e2a52b4213848f0f0a1ebaae9c5bb0b8632d2ae8c48f0c8a159aae7c14116d5572620995c8ab8b4d54ada95c4a95319543b6821106ed528e2d0925ea1b7174486d53798a52154a52cd35326aa104cae74a5794ae14e452c4b2581a62c9294ec603176532ee1fb89a68587180c6594067997610243d987150c36019c9bc85330a6a17cc27694a3063e0c948b783c3058652a494e54a38e2a019c29991c30812574418c94a2aba31c5403385330a6a4de465d87b32ba150863d7940b284143de87b8438aba313b42f984090c3645bc1e193c5058652a6a248b7f1e3150a620481d5269741f4a1483f0a53b10240f9929d01ce0f941a183450f5e00a434f934b0f1151465b5848514fb170c2e68a7c972b191431c876c96ff122424687528587084410b945080cf019c1618b698dea52a2161c06719760b0c3d987150e960c7c18383191467041c51993532ba24d52519c10727c630c499583c3146628f45cf8b7f172a2da42a08fab847e3eaa519d32b0c3610e443688a70c4a28cc78c8eff1e3645bc131914300da36aaae8c6172b8f104c0fe9477a08a52729aac5c3176930c69be8e250832105c618406799761ecc38a806707ca4d54090811b272251daaddc0ef21fd51de204814d064a07ac1e1944904225146329864128a14d56033842b0586563ca3b93550c22549c47e547780ce1e84215840d020e32ec16184090f661c5430d93e3294651540f892a90be214bc8b785ab28ee3d0c520d37d2b8e2904add5477a6a651dc21c45cf982a173c55f55cf8ba251dc9cf8abaab8f28d42a08b7a94830fdcae390d30c2a2902ae6d37d0c4a56ecae5d3d7119157269f18dc92b8a07dc8228865086e4e7cadc85411835571e9cf886d114e18942a08bb2ab773224add8b7ea8ef219482294770c2e07f2a3bc5bb176d019e65d82c3081207543d9871520fa1ebcae387490e9651dc033940b05de4feaa3bc4e528ee1844a93852080cf102438a94a328221c54a51852f00f21a7c247859b23e6041c0339331a662329a033cf531ea23b0432c8067061a548e1e18f1880cf1c547aa8f4306524494a9194b704ba3c1470e8db300ce4a2aae3c409024e048408d939127f651249e281eb0be217cc07394110a5e00a48f9927eab8b185c20990f0a7f710240ea864b27ea502a998c43910ca41149988dc896f32de49be841714ce30249fd8c8096f32de451e93fb173d28ce5b685411465570e2078384ab831a2c52353538ba24d4aadfd39b03f956f620c937cab7710549be8ba6ab4f10449cf8b7ca93f151c2a08c42994f17346535411a986508429753fb8a8203549ab53e38c06180466f4dc98b9a2eb265dc715084e0754204834107e237248e18cbb0a6617cc27593e3059a07c29f1c2a90626504265dc4ed1975372638a84270f5e4f8c3c0840903aa41f41a083f101760bbc9c88dc902f200a403a807900ee40cc29783a927ea17cc1cc88fc9b930d0420481d5112e0edc6e4839903d53726154863b046e37229f1c17b27c632ec2f993c4a7c705ec213840903aa0d041f882c3001a003c177813701ce07aa9a9c5c315ad2aee2dd8abaa663185c9f14e258c2e104c9a942c38586415a44bc3750eaa512a161ce2527f6527cadd842d0e2a4fc420481d520fa225c1619391226d0b0e20481d5068605e416188e8912f225c9c89330912f502444b95a7226d56ee3d995b186320f0aa4fd3fb1c4a10240ea842d20fa1c549f883410f0256c41f88131293e512c0bc9391222956ce43688a715de180c2a086250c461854a9dc5c315e14feea688e25840e10240ea842d20fa1c549f887b327f60d041f88e252b624f9ca9d55b18e2a4de4ad9553b82564fd4326863b226e1b8444b4e2586821c549f8878126123894ad854538ba21e629fdc71527e210b40ea93fb26aa139430891c32b7a530c9c753fb885a412c216943b0e2a4fc420481d520fa4c243d9812b2a7656ecade945327f60ca43a58293272208ac9b38897226d56f620481d520fa54cc9fa940b07e21e241a18647226d436e86d8a22ab77) (ReplayFast.packedGroup 6 0x3f4aa882bf009a2c9c26f8d0c94671c5411885350f66019c3a4874b0b5223a418390e32386415c2eb945127c628cc2428ca72b9610e443290451b92185c20981fd0c460434a4f48e98c361c548e18535065204048b791fb0e2a14d447491d700fe46a4a568f191247174449148e98e2a14d48e18725069e175ca2888e9015e51442428a338ba2574cad9843891d34f7c3ab813d106b04ec6d845d79cd63d0c7aa8e1d1de23d44782813d0166098441a45a98f66019c118861b0e2a470c29a874b0e9216a4183810122de175a3c2c13d027e36322ebc71523864a5c29a87850bae51444748a0380e6011405548e996fe57541e194e88f0b122450145a98c361c54118853522de16a23adc81b03f51d5e7348e010282365a2d4c7b3065208b41648715046214d48e192970e961d242d485d728a2541c16494e90a6617ec20382bd164e0f0a2ebcf531cd63d0c70e8f2b1ea2140409e84a914f516a638a82310a6a470c94b874b09121e121b6d4ad12110aee30b82bb03f508c603387b30e2a1c941a781070e921d2c1b6823104ba0c64186949b0b52175c297914309ca01b403b93e32a6e0a4c3ab83b709ba16c46188b7d1b8e1d4e06a80d11615175e38a8319061a16a4ac795672936041c3928079026e003c0ed80bb28561d4caea90a10bae147c8e986790eae0a2c8ec83768eaf097430d85df266250c22ebd0a100f204dc0ed800f0a5216a4ac7949b0c36041c9f1861308e2175c93993ad194e5714a2847538a524e4430d94c30bae184c28f84c50982119c3a982932142109c9f587ae8ea709741a782732a6e50c42e88a9728a1175e294925f0ace0d143ab875b0f5e0f740be8d748b53526c12e861b04da09fc140822b11d214bc81991430bee139403a929709b216a42eb85af0f061dfc68845a9a86216a43a948e98456563ca4d861b00f204dc0ed80bb285623a493e851f0c26497cae8848b0ac23442474c079026e02eca158529045208acac7949b04ba530c474851f098250c40d9817d0eee248e2dd953a91d314a4a618079026e076cab381072722186c9f18613252e4de426f87af0b6210342138a412b9908c63d9806706da1d2c3a48231124628cc474830705ea02bc083834f1491371e51f80d714492aee6e0928a94931c5429784e50202186c39293df0bee177c55d8a49295a458c1e184711b8d23a649187150a5e139427685f70e4a0d3c09b94fd001a01d4036807708e223a49ef4bdd8ec643da524c5a914922f7494548e98c36177c2d48a4911d128ce3d980670e921d2c1b6823112461c5429784e50bf617dc083927d146610ac18382ef05ea2de46e3c1010c36177c6e3857b0b52061c7bd8ca72b924d527bdcf3b1ea23d0c7828f2b1c3a01ac93c4dc78c36177c3a98f1896f30d849f94a338a5e13942fd8329080e0af45198b27868245ea491c7150a5e1394276810712462c9c8fd830702661de45bc4dc5a812425a5bcc7150a5e13949f1861b1b8a029c023804309aa16c42ec94ad16f20f0ca3890f69b8b1c5429784e527c6186c26e85b10bb252b45bc83c31c4a45445ba4b27ab1e04dc19494fd001a01b420382d709b20fac23b86792219248e29784e5252e1364036959084631ecc033836d0c361d2c3a48079124657541188b2723f61a7c247859b1a1b02bc1e19151054f46c478c423180f2575429487152722084493e8d0d23f60c1c153869f091e1dfc32a8231271644f4a0f851f0c25343693e821100f214a49c8958f210e04dc194851f03b602ec11786132856497cae8848b27512c9e90d84070651248e38a8529298601e43d9806706da186c3a5874922de248c0da83c3164e101c183958f2436421c116959102fa1ddc0da8eb91e2e36ac70a814114252c9e1e18715065247eca0887550d9d248e03c8715069e0d042138923080e0c1c86f944d07e1248e38a84270f5e1e0430d916f0a52530c03c939106520bd41538a031246334426280a72a1e147c009802b0086159c30993eb24be195c6aa8d091a7e34d468d82b11a1a2c9a491c1070e4a137c55d936908ce44f49f593df14924a2c2e88922957704049ef8a4914b24a2a524cda92836573c6e04a039c761e16ac884de86db1d2c3a481070e2a019c3d98725069e186c21681350262280c29784e524961e1412e831902020db4524943b0202097455d828b0152011c78d8f171e3e3c4c70a95c11dfd2aee30d85df04ba54dc94590db194d292638a852f09ca40cc9f893910e4a52b452488e98c36175c3a98f3b1eaa1a24aeb436d89ca040412e85f7025604d421681d72722186c108826d050208a489b834325260db40b193670bbe1d4ca1847858c36492c38a852f09ca04d4216939106522aec3c2847108de19e4a1047858e2a4e44216813506522aec203861b249640cc098878525ce23a26dfcdc71b7e09841328dc49b7f36fc1318f7a9b8f3e2c7d7825f1ba137067d18dc104c209946e34dc19b82098c7c04fa39f4637dc12f8fbc91d3075c216907d27e2186c2ef83c3015e143c8a888e9036e1e0c3bf86550cae46c479d8f511e863d546bb8f04a36317442e68aac9577075c203907d057a08b48d8478583ae10b4194840720fa1c549f893910c3652b41a0878515764fac1668257045e1d4c9d6cef11c3a3cac7a893ad1e85492e38a852f09ca40cc098812b026a))))) (q (q (q (ReplayFast.packedGroup 6 0x191c31f874b0d8957d622984512bea3c9c24e8f2cabeb124c2548f3c978f2f1c22984512be9535e25894d6abeb57d46eb849b1bb157d625384951bc92f1e2578bc6a5eb0d0420392f4abe7351caf98f4ea43b114c22a921ca583034c96055f38c5241aaaf7c45308aa57baaf8c813113a15caaf7c1250a6157b62808f2ea43b1c542974bc788a6114425a84a31fe511962b78464963b0e5490e4b1782de05ac58e4aa7978e2c5c0b68aa6abd701c48f455e980b204fc25b8092834320c487981a10491579e3968be0ab67197c35b50fd8cc256ca2c2d0fd1d7a161479f50fd8b0616047644cd599aa39f42b48e8899ab15b42b58f3297eb055c87e4875892621d42ae4bdf99aa2fd43578bde99ab1ac435a8cd4abcb00fc23155e3899a49f2af0c26300ba35b2aefc065027a1542aeec065240956ce01c95b2abb7156c7cf9346abb31a149ba525b809e496aaebc8732bab43cc9ba424b9072092aae7c0331215237646e86e4a3b7476c04a51a78cba12c48d355cd83161efa901d2232405491e923882aab93012c16495c5829a44a22a9c4530aa557060168141012556ce2818460a74f124493e529189624a422abc4fd0cc24e9c2ab5565951e1b8c542447f880a07aa000c49309fa198423f800108c1557e3388283059608d2374c7290da20ac437451ef888a47ba6b6c6871ad954ee6d4826504c63b9aa9bc16d2a5e53caa91c4112a3b10dc1e582e8a1ab104c30b90d4aa1b0644a9890d6aa0f00ec33382249f3b0da47ce54fd80de47a2a78c0ef0a3d539603680a89f2f0a0c7cb53af80624ebaa70c2c91c753e5e1648f9690571a3c41554cd85120b4aa54cee91dfe097c6d54cc7807e0892541d20b206d29fe6638a7f0a722a0a663c5470a82331a53dc5450a9629ea4d2c019134951c63718bbca8af174431254518322105c15d544d8c1e07caa03c407044e501a9f6c379080e0fac9f651a1a59e4684922543b8e661f344615431ab964b42a15c3f50869508630a85bb0c41507e30c950ca823182ca72470383aa1c0a9d6c3f9275910760a8841c9af700ec6bd54058cda09ea9b5c3fd26d54fce09694cc86a300ec1a852a384c64a8a953c263254d2a2603a8a889203112448053e787f24ea21a5c1d906954f7e2ce930ea7b7376c2548df6a7a7007c0be53cd87fe07929d6c3ff18212c362e18b0ca753482c0f25379821a56f29b8c41324894da603d8fd4a40304349005331a76650ba987c07d091d4b7600b800d01f51d6e3ad8622a527371c2384fbd8caa0a8ca704faf9f5e376c7de8df6a51718e42475279ab961892925c01f002203fa90dc5031c3547660ae817ca353136422884670ca945ee04781caa2eb02340e5514b89623fea89ec1d727b5448e93e82c90a3d4436a2481eea1b70fe40f24faf9f5e400c24c90149f7b125c6f34faf894a12c47fa4c498c0618046244fa3a16e11bc865867906ed3e0633991750e013316336867106e52b762a08547198a171456e4f7b8c0232e2114c22900a20dda431c86310d938760b681c89b8f014ca104d978c0a18045174d8b881251d41ba8373042251226c0c419057535d635091231b152c160698b049a1b03ac0144ca58682109c1d44c3188322efa57dc26323612aee302860316a9292603b8a48947f180c5424a33a9e23ba23bbc00f001a04da2ebc54119490a9e9f8842d23e6143a118c4072809019e118832504621c5415391c30242139429785d72baa4c0c55d8125020e019c3d987490e960c7c0a6814f0a3e38ec1e18dbf2362173c6188b748baf08c4192871504620a9c272852f090a470c57d87490e9605340a7851f0982248c51f45cf8c0a18045ae42a784620c9438a82310bae4c3c519853500ce1ecc18f82a700e657546868ca723d20f0c38585b1015a4d548b184130eee10dc43388110b9e2bbc9b88a9c9a1b186c1e1836d8bbe3c62153c23114660c7c3a585d700ce1ecc38a853506da14cc276861b0bbe054c081800d009657541e18dbf054d2dfe2e692dc8baf08c419285d696f332249748cbe8f43170c67446cf87f219ee2dd8b5e8baf1c541188a330a6a121430d80670f6645bc3a58313063e248c2eb87af084e548a2ebc53309d613b41548535091229248b785fb0f422dfc0a885d727a62de433d86ce96ff137c6c08152957757548504a3384620c945194a97883230f2520d00d203a12946f74a338e2a08c40938121149228cc0a7814d0e961d2409281070c361ecc2ef8a4094b31044a2b4a49a5ce13eca1c4a41a66228fe7a88db32862098c7824a338462053c0a6831f0e961d240938125020e4f8c3d987150e4a0d3c51984d909ba4a5c52087af084e4b9c51f4a41846204840938125020e1ecc392834f09f628fe9ef85b10c361764a5683c318622df451acee905623c72519c231024e438c30d916f090a08c40a7814d063e1d2c3a48125020e1ecc38a8725069e137c94b93df14b22aea512c3e507ba0de2475c34306f120d621387812abd0db61b691d68e170fe41fb8b2a8b5323ac385423184621c5403391c30a6a415c2d4831902020c3441a8757051623a67328f17027a385241ac7b327c6514453c95b9229628dc51f8a25146a1e1620890708eaf1d5c3c288351c3516a6118861b0e2a14d48b7871504621ecc03387490e9616a44748407238614cc27685fb1466) (ReplayFast.packedGroup 6 0xfac1f0837081cf02cc8e740df800e037c68640db800e039c06d49799d7236ac0de8e7a92eb2c5c5534965aba62b62001d383000621fa4afc01122c125664ac895f1c9a13f4723495f8a02140c7fd4959a03e395c27f900492ab18141fc90d292a7035c70b494d87f20f4249fc8651a1d24ee2a592789267152c498d5cb28ad24b62a58624923f0fd46874919884e1eb2489c77912191b2620d86c892230ed485e490f8ba20052486c4210f5d209e7878f7105c239ca3e5c811117e515a3d4c3ff29e51b261da92428ca3370c12f82651f7d1936afe8efc8c8f0344714463f88421ea22f2c5d10c4115f602f8826800f001c9c84457893a12dc6eb445581e21472229c4250a1d001e38a800688a313fc72c40278ab605b42f2885e804715047a74015ac0e4daa003c0151412115c00389ed0a7e283a00ec4ff09fa3882003c93108ae005400e8a09000e114422a851d08a605348a44007941e151400389d8803b282448789110f96001cb01401588ae24c42298027003a115422895f7002a1b24011895f12a624fc29d81d1129a14c42ea8107123e2554b0281b312b24b643038d271d7618642ad857d1039008e00a84571262008c2ea95f729da1144326863f127639f427e8e868c7f009c00e81b312ea2774496865113c1008e4988457002a008cafb845308a2276429d89dd29da39f42498e7e8047191c31f802313a61b14afa402392f257dc013801d0baa53b449989f1036627ec0b68650802b57dc22b80150046580c21691f10c1a03f448694ed122624642a189ec9227279c4f889331226034c0b68e02921b24344a9464d8c9a18fc37c86c98c1a43a2291c77d2375115e3648995002a1154228802308ae57dc291896f0205115e4b28457132a24c42d88a090c4a232443789cb130255044d549b79fde3f9c3c58ff092cb26dc3648457132a24c42d889f914122594b128e531ed9259631288bf10222594b1789ca93f310b4b018995002a008cafb91f12bf6148a4dbc6c908ae265449889b70c521ee24dbd06b1aaa26dc72946c9932a193431f86fa88af115c7a745238c9a18fc37d85230c1a394c7a345238c9a18fc37d845508a241ac2918e531aa9115e4ca86c90f6a3fd450489310b62115c4fc8625117e204448c89ab272a25927fac64d0c7e1bec3098e532439115e42d87b514121b242e789950c9a18fc37d879f126216c4229845108ae176431289810b5e22fc0c3851f10220aec06083c703ca2592729ca0f13561b8c4f649b788aa114428d46c9ac4a57dc49885df136e191c31f845308a20c8436384d908a6115436449b7932a005401180ff0c9a18fc37e8451243627b24cac931132a57dc4db831b0bbe0c5480649b7932a57dc3dc89b708a240047fa864d0c7e1f2c07686f91ca6409c28189ec936f2654afb87b9126210b428794632349265649895f30e4624c44b28995141216c431288c910de272c1fc8437082226da4cac7051262283c50485b113294036323863f08a6007400a84512019265631288c30f9a1cd435883151329486e794921b1e8d50ee07890b2a80350ec312424b84962222806c6c728010e4e1ff83929feb1154228861101f214725e3d07303f924c6498900d1412191c31f845308a22f1c26b84d50d8e0294b0049118f962444af749319e8640345048f4f0f3e3fd4498555b8826556a488c53f122158be49d903694ff181453f55ef93ce1504af7891294ff0fe486a47cb88a6007422a80230f9614ba487c90f1226151c4e9490f8a9615144874a7b94fe14fc53d562d894a376295dd4f302da4aeab15c06725ed58a62ec8f5a91f3181447c562784be3bbaa86c16f2a19206e40d861eac4b0754308906aac470ed42235621832a54dab0fc16b0391587640d9456926317442dd8930ac371824b0cc76920d1585e3b48e88a5c34f649708574ac2b172404781ccac27116c794561182ca4a0ab07c61101de07cab06c9030f35582e200960aa66f184499b506d866e1df4836560b86820ed41ba560986820ed420d83a8ac0f423c31249118a9624424eec9dd02da24b249dc9f902da24eab02c91f12b2064c49f55fd9b7a097c78850e98c9a18fc22a84510a3643a428e500dac0a4034afe8632978f2f1c4ec5605a01a191c31f96050d8924364af85431219581631f845308a2135c8068647051e1b1ab01c45508ae376aafcc6e31c4157de0ea95f8a43b3554835500d978e2764229845109a9376e0eb85fc978f2f1c90e849b201a57dc6ed521d88a240342298f26a01b2f1c24a84ad094e114cafb8f3c9bb7114c2288ddb1fee12cc7f94ddb8942126c7fe4bc7978e1144806921d051e376a90ec4531e7540362298f3b0922191c31f86cb08a2376e6ed8ffb092e40726edc49d0926400a5e3cbc71bb53fd622984570b4d376e22984511fea376c6f384931bdd3fd62298451201a127c2558ff4a01b114c2288ffb093240323adc617082e1d6a328c1931ced001e4fc860d14124874328863f0eda283cb029603117e204400356058c1a1762003c61112ca13bc24885ff08a6009c00a84510af605f449d816d29e639fc73e8e8903c20ffc33280391d0211842a5887310ee43cc3f2800708f9580e2d885ff0c42189430b8981243a4c24b00ca0f0a962462affc3bb1e3957f639f9390abf7183407e55f98c1e41aaafbcf4f0922)) (q (ReplayFast.packedGroup 6 0x97409c86410426194c1be83b7077208743b78f0d048a0a341458f611b721a1c02e82491062235412e820704263c3434382111df2197c19787250d6e12dc7a542458212190432983b70ede08742af824505b2084c786864f0c820a34145830d05f23d846dc86fb1ede1a1c5d488ed1ed1157e09c9567048b39c41458db9027e3d2a10ec109076e5912084c0c50272084c009801b042200840848983043a03ec7088e1304be029c6c6421d8272031408482451306004c10a801b004208741948423242a592a122c245130504260848990850b1ec44c641098212031409c82458026008470a80fb03aa589c1998213042228cc3a58f248213031409c82130026006c10881091c22384c684899104c2097cb2783331c3e36347058e050e8e386470b8e1b10ea3882084c9910272004c01080fb043a006c1088333021209144698da6848b08441098ee704c63bcc3a58efc821304e4009802101f60424204821b1371042609c8013004203ec10e81d50c92190432982170652108c084421d83aa589a062c91b1322031410e8139048a0a14060828b0ead0a1682b84270426006c012821707560ea43c381b2848b109c32786410422091451a86fb0e924bda122c4270036008409b850f07720e7c9f88715065d08260c98e5e819b39841588e6e818b108c10e80d51236084c10a90a30e46553417f8107018a0c2422190fe818b47ec3bc80d101aa0304062820712420914a468926818b081c16c80cd01a2031406a80c10426082400d80250366091441992d90326207c75b908d0b7e064c30c8285089e157c93085929067081c49e964312e509164ab964313bd087648d8983043a0edc1dc8999124a26741fa8245040e25a449f904526e255344d042459236260c10e83b9133a109c1db899907ea24941be8997082210c44328869208a2124403824526c226842df90570a1e041c0c3839f22ea072c3d781410e0a42948c982e6848b265c09c8969021a4b644d094ad065d087609c8245132e087421289692ace0434732421d848a084c77f82111dd234ec48d89830272190410b837d07560ea483e821d104a42d441888d723323c548f98833065e110c792483389221c943618e591e35087601b821d21de0d3c333913b1e4109161088ee904263bfc48d89830c9e190410b837d05b2108c89983ab048a20cc85a82212c8e3c72122d199048a090c78a86871cce47cc78d84cb1b55591e18686faac87004c012861111f943fe060964321fe262ab22c9b90ed227d2b13c41b080a41f248dc9a70c9e1904109821112363ba451982b11e3a1d1c37d492bac4e3c0a48dc0d504ba04e4009801b014e5914b25841b0882246c0458cf720f9246e060891b211624aab22c0d12c8e0ed4b229649128d593e20d964d888241f2b25c25d07895916217964704ba04e4009801b014e5912b24c25d0272006c20494cf2c8b59146de56478182022c48d8925081207c406a86111255591610982111b521d2c1995643930603444a0491b9236034449250c1a0d64302b20c7170f5d58fe12690bcac7b01d403e9228aacb559452a4ed19da23a540de8dccac77005c00680fcac7312148a454ff8b6a53fab1bc34125fd58d60c985bd057558ce216905721d213948374f938a823e4ab18c5410c064352b17c42929cd58963369096ac0b170c9d456038ff2051ab00c5bd0c4157f638290d0abf7046400355f3880a183c95795f303dd57de30a93a8abeb1e0c3bf8654a59716f496555f3ab0e50a40ce55ef8c2e4802af2c41f2ae14c8e14f80e1025a4c8aae9c5cb2a6d55863da84210f5554c60e6880b086953b60609040a9cf412c003850ea9b7104ca64d53103f552c61fc94b0a5c318240b892e0a8eb064ca6d54678e3e1c6c32a546389562b629fcc39b27f14ede018825f00ba4edc12453b1a762239aa24c6f90df60b44854537f806612ac02e937ea85302dc0248006a847412c1ee81f0a83b233c9a7525582d6233c0ef4e2b80761adc92a88d702de38aa9f5c6690ad657929dec1bd1a194ebe369869b0ca94eae7a68e73027e36ea9d4c6010c414e46216906ea71f11a407a851ca6df030436d93c0a6cf183431844eb89d61c6c299534b8d3a0bdc58e8254a09b2c9c3c44007800e4132886c0072219362e0038d8a8463001c1184fbd800e3ef297ec00728e94876003934aa42b001ca1451cf800e5122370c0070dc145860039560a26f001ca33471d800e1c7288ac00728451c460038710a227001ca645105800e539a1c6c007071943a600391368253001c0944109800e0422835c00727d5409e003941ca01b001c97e5005800e4d9a7fac00726dd2a260038a889fe3001c88a4655800e1952014c00700513efe255855c9ddb0b44ae24ebb80ba4a9c5534e598d0e56ca72bc13f10fd394e1368eec9c8f4ef47c34e03abaa1f524fdd2ef13f5375e038827523d135b627d83ad04a53436018805b01292c5e63a8c070dc631fa13ec07104fa47a256cd253220a5702553c05d275d283e17a93aa80c70b840318d6c941305448c649fb8a4211c24fcc6852b6520de347806b106d27c60ae906f07ba07ba4f6c133091d279e30780ef13964cda4f0c1d70c1e48fc8be850e93bb080c2d2853493b3104c1fc8605275107860b681e093a71c549c749cb89ca26ae29091132151265624592149303) (q (ReplayFast.packedGroup 6 0x36ec79f8f0f037a00bc46a8efb19523d64ab684a31c0a228c4154ca985061334138d26d1ef107fe0ff8efb04e2578c7ac42719aba07fc77d8d011e7e09c47878e8b195236ec01781c30946488c702cf971c4e01746bbc09102823d32680c4c324f932a6268927c83ff3a2c0ff91bd1e1d29166808f6a83ff145c6dd825f148a3cfc261852d1ee23d340ff814d1c4e20a47b588c521f5291601d8f4d11bb1a3c28b8dbb04be07fc24f929e91ab145c6dd825f006219bc006807500f23b2479f92ab25423d620ffc3db1ec607fc462c28d1e45215e4b88f3e83ff0f6c7b185171b76097c018805d0cde215c46a84c3099a3cfc7ac92ab1d922374745805102b229142bd924710560df444490ab0fba07fcae08e27118a11dcab8817c948b0f6c7b185171b76097c01888d509863cfc2668f5925563b2442b88dd1d16056402e8d5d148a1f54ae080951c4e559c4628fd5036e109483e4a4587b63d8c28b8dbb11aa130c79f885712e123761ed8f630a2e36ec12f8f5900ba480a46ac3db1ec6145c6dd825f10ae19bc522814108ea389a42bc66f093e12d479f91ff1eb1145e036814f051e38121edcebb1c4e013405b814d22fe3dac39683db1b7601b428b849111b9145e036814d009a0984343865f0d6e23544b88f3f098a02a21edcebb1c4e053405b917f1ed61cb402682610d0e197c0838d5b1aba357c02e8031096e4d04af08f2311ae235446c82d9216a20c43ed88b90446092404a82ab055e0ab419b841522520f6c3ef92a30a26145c42b88671aee414c2188f3f030e07040ca8079040a3d6421e84c124e632a275dc1071ab6357c4718dbb00ba12dc0a093991d75238e02388d11e452376abe80aa800313f4368872b0d021974471800111ba2202471c6d111c621caaeec071008a46d21b2cf591aba1e447918f7501623bec1308f0f06ca1a9426a557d85163c8aab6c07500f21612ab3c1c303823a2ca148ec8a3f300cc25791f8aa77004400681b690531404331822110521ba2847d36b211e4b2aa83c3f910ca219c82288110c4e06fc0f1435587ea0d524e9c1d713a54e3e308938e927f105c49f54ff87ea510a0f0c60903c1536e0b8961aa0bb075c82e4465807a1192a6bc4a929ad52360218e32a90710acb2049118836244213ec4d304f909e613c95eaa8931274aee4cc78cd2331a1a9c3532a0d4fa637793e8a54f017495352d5882a4b5245ac1d71169505e1f29416825f1054097434783b20d1a1aac40f06a9418e9fe9062a72f10449cb5293a3a24a4a886c40922193ef63888fbca2470b2c891507587ea41d28b0c42722c10b7620a82dc826304c4abe5105884e44123b0d5f50f550d261a4876097c3151c2a58be0a88318045f7543f8a1e57ec82b4c31882630c29d1c215042e10841f8537f84263c441088efd05c239d418f8325029e05346de8e291e9e097c02e939913063d9415887471ed926c64d6896b003600940dd89b103363b2a99dc317132149861468f249e17084c78887a31e154956334937ea27714ecb094e6187f2104c30b8a7f086e04f4a1f4e238c2e57bc2a587d09c2304e4ab38215042e185c08694871a2a39d41f98e6107e1380621583f09507084c1088e111c26380470f8e2305c209844c2499b87f22a0a4a2c94501a2266a81fc605207d44ce1fe90e4a1ff17549d150738baa18b2383c70729013e861fc92549edf104ca474f0d887a3992730c43f0f713966af78db9821a41ca4c6c10d2b8d1e36324843f07ba1904109821504220c5c3c682d701da05440788e59085a250436382449283261c4c78967128226346dc898a9cb30eac4e34e19842608447858ef704c23d7a3c6c2d10f1a193c3d186410a6a48cc0a987592891382e1fc860b03c536e629f8a7e93eb080c00d802502a614d40db801300361214056478d862e0f740a7814d042a084416b89910c92084c108878d048924de1d58a048eeb1114788418393720094009818312c2591432086530eea55b44fa43ab926e0eaa6d4c7b1234924de4b089371b52249e209840f12fa249c4e04da9a96227d26d3c6490ca6456c99d92f6875727fc4b083ab13ea16d44dc964513ea156c97043ab8756101c48d897d082627fc4b083f9288224da1d5c9ff12c20fe449b944312fa34644b0893713fe0fe4a21897d12c2269c1d5842f2a724c241974d2d876e58fa1d5c3f913d24f0c06b90710f0a20541e989b5108a0ae499f83aa9a331ec48ca4cd5ab9650824efc213042209124d0c5d50c65266630b90d692e7185cb0249578b7e1df43cb491b83ae246a49fc19b29fd249e2128213042e06b468c49258b7e07a2490c5c52751246e216907c920720cc21a48ed8b3614d2419c9030f311db61d589a68b4709742afc6490c821b1a1d5ca0b0dc627a21d4c4a91f410916a9d8da91e0e097c779421d8b6e58820f4c6190326536a084c5590ae5031609c8013003600840628109043a1d8c0f48d8b01f638520f4c9b9043a0424062813900260094010834f1c2a03ec07f855f0eda3c640f483dd030209120f4c1d50426085c1d583a920fa168c0ea876303d246dc66a89f48edb084c0098025042e060412283dd0756167c1d4455f827203140848e150042004c07f84e501f618440ea80250ca6520a122c013004203ec69680fe843b087432086530ed9087679081098212) (ReplayFast.packedGroup 6 0x3d8c7808f2283ff3d34018802f02763d8c8cb8f5925561a3c76485ad1ce601d446e413b83fe3d3409d92971df507fe12d8f0f013200bc2338f4d02763bec1108f228277096c787813b1e7e1a1413280310b5a39cc03b81fe84b702641a884671e4600bc137825b1df509be7a6835104de1f544188ba905b21f6c46c87d7216a3c8c1318687013212440418031117256cc1ed82ab0e4a1cb47bc8f6b088a14640a9832e86a3098c04c802f27663dd43c88f5909824a5c79f8f4d09023bea137c0990922020c1378efb154e3d341ed93aa84df3c8c017867d04b709fc92d413b80fe04ea110c26f24b507fe01780511aba07fc1328f23236a3bea0ffc13b1e7e1a141098099092200bc6ae81ff1ee21a7417b909d04da3bec0188f4d0b5a39cc11081390282389ca14820504b644aa110c03126ed07fe09d8f3f00be3d34570924f0cb207fa09dc099092235747a6813b1ee21a043958e531df6099401895b311b21f6caf48e7305ea438c1398f2282772004791409981323c8c09d822104e63c3a110cf2302760a2c110802f00a24bbc2928f6a844304ec145822082770d446dd89f902762f8a2c1c7911eb114966dd805d0d0e00c409d802f24e23dd432d8f4d07b61cb49d588da89031a1c0188a1e86a3082c09d802f00a209e48b591e91e1e3b2402b806d00e602bc7398f3f089605447a68e27093a51240598037155a2204ae69192827700bc12e8f2302763bec13282611b7609e4787413b8cfa496a017c02f1e45026693e8efa80a73d343958f70805f02647b1802f00771a1441c8f3e805f0d4404c8f631d1635742408f0f04e614946dd803b005e3bec029867d230a394c8da8e35046e3cfc03b807b1c4e0af42528e731d924d2c09d81bd11a900ee1a884811e1e09cc2928dbb01323d8c32f82650b0642747b887ff0076130479f8f4d00be2b823ffc0991ec60d441398525044327e46dd403b89023c3c13983510a4a36ec2c1909d1ee202647b182650442389c8dc8f6b0da21c9c32f8e8b0076082c4c495b311ae42d44668d7b04461d3c7ba834f2271160e04c8f6304ca3a2c01d807700fe39cc79f85ad1e99149602384cf210908862408f0f04e60d4474585251eea45b46dd858304424ef49038ec91ce620ec507452589023c3c13980991ec63a2c6bd88250ffe20b44428dbb008e1492442c49104e6129479f920d23ae24248df8ec8905b3a2c6bd882d0fb6082c2408f0f111236ec9de8f791d921114904448181323d8c745820d09023bec1308885111236ec02e8a45009a389c6548d011ee932a6522804d1c4e08342408efb01323d8c1308885111236ec02e8ca9044302647b1865f1d1600ec3eb87db216a236445c82210d6e0aac7b5872522ed291610684811df602647b18261110a22246dd805d1d1600ec1a88d5b1abe29147138e331eea19e48e984c11e7e3d3492785ad254e5702719c05d01323d8c1308e8b1a0335ec41687db195357047a64a45841a120477d80991ec6098444288891b76017432f8e8b148a3dd46bd8825105a42d441887db11ae091c55386b705b204e43928f79088a55fc7b58bf58e5a3d32522c0991ec60984745803b06a219e48e984c11e9a3cfc50fc3db0b5a39ca444ce8b00760d4402384cf22da0a2c9169217015a28244c48f751ce63b2402b8e271af602cc5fa488581323d8c2c18dbb008e0a2c2924583813227e47b14481a74e1202292c491015a01cc7a6849d1e7d120633e835101323d8c24082630f8236ea240c0530cfa09fc11b8d5d047242c421e93211ed638d4713928d1eea0d4404c8f631d1612046dd84cf231a0c7caf38f4c8903196c7bc8481254a1f6c46c86b70e4e1e8c7b84481837a0f0c1cb8ec886a302647b18f591e46120404c8f6306a23cfc79188391eb2160c6dd8e8b005e197c13288851e1e017429287d70faa42d4418822304920d3c1be83bf088a3de2442c0991ec6160c6dd82650cbe0d4479f8f2310723a2c7ac84b9005e483403f82731d924274871805b1ee20bd47a693ab250d20e634386811e1e3dc403f880184e642721a8cf2301323d8c7458f590b0636ec1a884819df6014c9468a1e86a3017c3428479038612e40178d5b1abe197c13280950fae1f547bc90b521e6111411184810daa0d3c2c283511e1e09cc1cd83bc8b073d6404c8f631d1632a477d8d01148a3cfc7918f79051638cc22288851112200441c85831d9248241e18f0f06fa09848cc458380d2160c8c491f49c6702647b18685008e1b547648e33029e38167a694491ce529167ac8099148a3d8a680c0991ec612cc7a64ca981323d8c7ac8f230162287a522d231143f1e447ba49f9896e3d32463c4a513f107fe5228e26813307fc04c88c5118e49a491048d5a15a3dc2463c66f23fd16b624f8e56813307fc04c8dbb09a33e5433784d1118d02667ac81ff1d1600bc0e18099118a39cc0418f4d275612d402c8f3f23661d2c7bc405980b202443ea90f311f642b4787918f1ee102667458f59038600bc0ff8e7300b2020c2d68ec900fa01ec79f8f0f09464eac04c45ad9d163d640e1802f03fe061c46280831eb216b477d88a31e1e020412f84c3155a12d47a648a39ce60164041807f1e7e16149d584a323bd16b60418f591ce63e5c713813b1a0216b42c28153143d07fe74581ff00ea01b403c80771d92)))) (q (q (ReplayFast.packedGroup 6 0x39e1c58f6a8133024477d80051ec61a1c0178f350cba026435b88d7212643f471380e71e7e0a040a88a0281cf00bc79a80051ec61a1c32e89d1013300145fa8f62812300147b182612afa2f8a02cc02f1e6a00fc0028f6304c21a1c32e8881110e424c85a88d919f6361445c822324a213bc15586e3069e1da43928f6b214e3dd2002c02f1e6a016478780051b76231404880991df6039c745815523d202bc03981511e9a3cfc71388fb230e494a0aac0591e1e026477d80051b760244462802f1e6a132c7a68f3f11f6220443a90931ed6496492984ef1c4e05448a940e79e46016478780991df602440028dbb005e3cd40738f5927d621cc8798155099604ea0aac8c504e1039e02c8091118a00146dd802f1e6a134c1488a09245a1b347a6874106261d1c00e88270a3e310a04cc091118a00146dd802f1e6a19c40228f9b1e7e02647ac84d303fe3a2c79180b1015a1b2c7ba806d0d22177473980d9907a3dc204cc09903fe3a2a04ccf4d000a36ec4628f9b1e7e024402c8f0f005e3cd447d88812126117c27e84ff1ed653347134091918a12441384005805e3cd404c8f2300b23c3c0178f3502aa00140488e8b01b23bec33882872499036602e866904be391a048c00502aa3c8c02c8f0f24ba3bec14680d90122045c7b540d9851a19b4926409184be00bc79a866900ba00cc7ba8569233a47e47bf887d03820ac41798ec91c4e088c0ac8049244900160aa8f2300b23c3c02e802f1e6a00147b5809101b24974320866d1df63dd412f8569233a47e47bf887303820ac44188ec91c4e50a407340d99ee200147b586d1005e3cd433080591e1e1a2c0aa8f2300ba00cc10684491ab6357c048925d1df6097c06c8f750ad246748fc8f7f10e621f40e0883111960bcc12382490ea2088c16f957710aa414a06cc0591e1e3c8c048925d1df63dc40028f6b0da200bc79a86610d16083422487730e9e232c4398fbf1e99024602c8f0f02aa00bc79a80051ed619847458f8700ba391c12f8efb1f2e389c01981c310fa1f746bb400582aa3c8c02c8f0f00ba00bc79a803301b2097412f8efb24ba0b4caaf82cb1d16389c1a783690ad6070c7ba85dd10f221f43fe87dd000a02440688ab881b3055479180591e1e01740178f3501b23bec92e8e8b1c8e19947ba83692abd03667b88f4d02aa0164787805d005e3cd43348e471d161d1c791828d0d1600cc56c910b1c4e39cc168814d01b24eec19641559e460164787805d005e3cd40198f5902aa3bec12f828d1e9a2b6471382211ee2442c739814d04b647fc79f8d0510ea0b647b5874705a20cb212dc02f1e6a19a43358f6b1f7e13f439486d1047721dc46f86e484433d6479180591e1e055477d8f4d051a00bc79a81170e823dac3668fbf098e215c43941559e463d64338828723fe3cfc791925d1d160a1c33880591e1e01740178f351f2e389c7a68141249a3dc447d855111021c9439490930d8e3dac2ee864521c23dd209dc8fb1e7d039e7878f71104e48e206cc02f1e6a496427780591e1e01740198ad91f7e389c7b5804923ba3bb47b8910b1ce502662558f4c80b309dc06c8f4d013201647914099a37a4eaa02cc0d91b763c04764805b005e3cd425580e701323a2c01e80910fae424c2ee8f750276389c7ce8efb1f7e016209dc02f1e6a494c77d83690ee1039e06c8dbb01323a2c0de8f231e023b2206cc02f1e6a0264745803d1aba3e640388efb26f60b6409d8e27237a39cc0598f4d09fe04f493b8f7102aa03641588f6b221e124426580e71e7d055627f86690fce1f9447088770dd2494c7b58491221d04ee0388cd0822749dc7b840998d2e084c04c857b022636ec13e80711d1e010c9358f5926f6108c2c2948d277e2a248254113844200bc79a8f4d0956020c34b8d5d1e4646f473993ab027609541ca838f074a3dac0898f711ef247bc8f28e90813300bc79a8f2324ba3bec7a6809926f6438c02b80711e7e36ec24c847d1102424c7df8f6b0cd61d1c13d4099805e3cd4791925d1df600fc7808ec9013236ec13e82791eb212442658f3f00d211f4440909322e63dd4a02836b06220f1204ccf2324ba3bec04c8f4d027704fc0178f3509560bdc7b88059022713f42ae872902a902668de8e7280b30e947b5402f805e3d8c02c8dbb0a2e1342017c13b1e7e01646dd802f0132124411d8efb04b609bc44187ed06a239cc032836f00de523466881391c4e02cc08981f5277e42ac2bd837d07b63c3c130924687b704ec79f8685013212441a88e7300b236ec12d802f06de523409c806f19a2389c059938305b24fe4791436f80b236ec09d835106de38e4787436f827601646dd8099099e3d642c2825b04763bec2488f3f005e098492387911e460df47ba836b07810d4602c88e31b7509be12d80591b7602647a684cf1eb2124409d8f3f0d0a00bc36a94491d9239cc0a7948c84b70164abe8dba847700bc12d8f75276608ec1b7904302fd096e04c80591b76133c2c1413b80b236ec7ca84c501323d8a02cc02f02763d8c02c82219df607fe92e8f2280b300bc09d8f630cde014402c8f7d1e7d0166018802f02763d8c8cb8f590106128c0ff825f1e1e3c8c8de8f011ce63b249d581c1114601620ffc02f02763d8c8cb8f590946017c23c803103fe3b242c281c123b507fe0ff8f0f0276) (ReplayFast.packedGroup 6 0x2ce2038b26816328144e38641004a194c05889ff286215044f484e500ce1dbcb2285670306356430885fc81631d243a1874b0426084449380991e063d1c7778f49283626441868319136a269c17082b10fee4e7a04cc5410a8e27a4a6f89d480c700e43d889c70c364c4c49b405b8f624c4a02ccfc51fca12a47eb40399416245401c89c700c6016c4b0893707f218142a590d500b1016e01c80630856075483e840b07e60854010801b0026485448a89c70c82194c3b789a70c9e1bec062843910ce016c4dc89c1066e271c2078099055a0efca4840999382271c4dc964506a9018e01c832f122a19243208653042e018c04c81d7085a246c118840b0305026650289b5138e38444be406380720cbc4da89c7122a193c32486410ca60eac2059043123627a44be8d110a8604347344059840e25f201cc9150c9e19243208653084200e42018303123626d4688805912f900e621080991322245401c8a050a96084c10889a7065a018c4be8617018a270420b80b1020e4ab48518083088a52a2058c213042a536204cc915007228142a5864f0c921904329821106120c544da86fb134e018c688897d1cb20434066406383ae4e8c82b8405020e23e44b040398072018a048d64d1c29018e48a87b51ac2018c20193a280c725840098021134e03ec323406187561ee202dd6451ed1016608680539a2a41f2025c7b91ed900f66aa907c807735549d14039880a07549d1402f8426084477a8f091cde09841708f5d0e823d9a005c2450e961932002d2e526661e9a000c02f1e6a00147b1800109523d32000cf23000a002c017803d09b23d3479a8dbb006600047b1803b00b600e446b88d921261f6c67d95cf1252024c2778f6b1c4e150c02993aa807300f46dd8005001600bc26c805b00763d3479a803300023d8c92887250e561cb47b88f6b1ef2111402587d70faa424c85a8831234e02cc0308039065609fc77d404b800a002c017803d09b23cd46dd80330002024c29693aa807b00040178f35000a3d8c32e804b1ed63d3439684fd00b20ea4523803d007e389c7458efb05920a0471883671e4501660028f630d0e1a040898f0e80970e2c77d804b1ee249dc7878059000a3d8c00580631eea1e447ac84c90275018e39e86d3005e3cd4000867321061be415584ef1a0d012e0178f3507163bec00080051ec61974340804b1e9a291c713804102a234a473980631c5e3c3a025c00501323d8a000c0051ec600047b5804b1ee202446dd809901b102460588f0f04ba00147b18d5d04ca3c8c0488efa81b300047b580b11e1e002c12e80051ec600bc79a807101b23bec791836509923cfc7a688d31c4e494caef88731ce643cc17a920527f201a476440d98002039a058c00501623d8a025c0051ec6012c78780b184c609846dd838b1df5012e12e80051ec63574791809124ee3bec1328dba80030974005802f1e6a00147b1865d00023c3c13182611b763bec7918365008a02c426488d11eea3cfc7a68e730e5a13f4a2495df1102389c84982c9229a11941b38e8a8003002c0178f35000a3d8c0258efb04ca36ec1b2927709923dc479f80011e99012e791825d005e3cd40028f630cba357406c909d1ee21c9c36891b50096389c87e85030475036612e802f1e6a357400b800d00ee01fc7398f3f1e4646140aa82c9057a389c9a580d921f905568c28233046e0d6c31c863b05da09541548b1c812319dc1659321046a003c006836106b60964176864305522c741294053805e3cd40028f630cba016cae48eed25223bec0248e2b1d15002e7bc800b1b7600bc79a80051ec600cc029909319f63d3427f8e2712163dac048815509de469c32e81ff1ee21a0435b88d90fb657a473980392b923bea01cd0b5005e3cd40028f630cba088c3b480391ee902460028f6304ba02420ffc02f1e6a002c6dd803300a6424c0028f631e9a242c7b581550e7633620aac0051ec600bc79a800b1b7600cc029909319f613bc8d390b50cba1c943588f4d09fe1cac4858e271ee23dac7bc82d10da6144437e8f750cee1da41118efa816700147b1802f1e6a0aac1658efb04ca345a048c26505a63bea029c00b1b7600147b1802f1e6a2204472805304ba098c13286b10d523c8c7878efb01223574871921f05b20bdc16383611ee24c5c38686d11ed5016e02e805b1e1e48347644091a6ea3cfa030c0051ec60b6417b8ba91e1d00ee002803b1ec5014e46b87d7005e3cd40028f630cba014c35b86850d023cfc0488f7080a71f5c0028f630d4e018479f809100a502663958f4c812300bc79a800b1b7600cc0028f630a5a39ccaf48f4c80c322040178f3500164dd46dd4039a12642d492c8d1709de0aac7c0400b80163cfc0488f0f000a3d8c0178f351e4649dc20e8f711c4e48b47398f4d0e56577a005c0911e1e24242bd86a300e2084c0178f35000a3d8c32e8275083a48d48eb90e31ce60df49f9800b1eb200e47458f23246e3b2403089008073010ca7e802902ba16aa005c27521c60b6435192351ce624246eb859d1d163b240ab80611e46107471380b3005e3cd401c84491aba57748c68efb0272082c005409181223bec022809904ba055479f8073015905560178f3501223bec0028f6307163dac0aa8e2721fa21cc8798f23245a38120aaca091e4502660488efb0132)) (q (ReplayFast.packedGroup 6 0x24e42c8816d115a22842b9455f9156227a261c449089a520430592c08757130c4fb83ab0b6a28021d5c3ab0c6618b42f985f10abb530c3cf915c8aa3158413c44c3898628041d5844b0aa1154e08390488aa3121479d45258f6a2522261c6190a4a0eac0e889f70892113c225844d1a9a3cec795885d10c2130c456889d1ea2162c3c585708a4b17fc31683ab875624e228bc16d0ae50eae2ea8517140216c430c85111162208c9b883ab0bfe4c644e443ab8c321444458882303a20eac1eb92448a2f175428b86191401145e45685b114021446227844b03261632268c4012221132e2bb85e30af1120605a8a8c88cb18943fc936288bf034c6dc9200883b424485d43db882a4c521d5c44d089e21721d4c47922910e967898f1b092e3c52066c079120d004e0668012871f0124aae817c871b08c4287436f8d1e380c68643658f9a20fc3fa86b101164d8c96d826b856209aa1b0c1d513e217f21aac4052bc90d466e7825f1f110c3620581f0849701ac12588fa85ef152c9ac42df85be0bdc54a817115bd0bde0b5816f16990b7e59a8acb02da31b2156c14b299500260048760850f0024a1f4285801250a213ec009218109ee00493ae84f30024a334271801257d2137c0092c650986004962e84b70024a734259801257ca06dc00901b5037e00480de800f0024003424980124432123c0091f7908ee00491a8846f00248e742358012154a118c0090dc108860049160842f002489b421580121c72109c009222908460048710841b002488941ff801222d20c1c00922090556004838c827700248744129801204a2089c00920d5039e004900c81b3002480240c580123fd2058c0091511018e00488ba80c3002432a4029801200a201ec067232900ee2e890d280731024add401da1ae411c81a401b87d21eb2009c01d1c2d002e7228fd90a023faa004c0130036002c327864100120c5c37d8f4f1eda282c39692611ec900260048990805f03bc30881252845008e2e1937c8027002400d933b005e008c00d80130c82193c00586fb004a0182017c023138d0096077943280270024005801b0162004c190831b088600bc01d40138016006c01e80130f1a00e2009c01b00c6271c00587b9007a006c9848221197610cc433860f00161db40098025018a030447e40c59086269c9a289b4807b006c98480090016006c06283170079031600d80c5138e0eac03180d8818b002c28a4063824e018a058c64f0c821be201ec98707562502017c98f13161b8c4c140238036002419089908013002c00d864f0c8200bc062815100120c6c221843f0df6008c90c876d0079002600d80c502a202c400480e68163002c01780b10189033690d801d2bd902c600d814f04ba02c406640e7803603140a7825d00160336031832a8163006c3c68217029e097432486410ca602c411881828013085410883e3001102c603180b100720caa058c01b087e02c2062c00b042608442d1824481631e3419540919f6e3e4412f8dd4805f097400582130422157c010cefd1eca0984788400b8036084c10880cd001600840a8864c8043024400d815300160334010802f0122006c18f8325042202c43a080e7018a27a2073c11304c2409472d80e7205d044e109811282073f9c7db82611f2102c632486410a6a4e343a6402f80360c7c32786410e01008601080cd0122006c32084e501de184490c851d0e7a02c43ac853480430244a36802100360c7c009810302aa0c4c09d802f128505560058e288277006c18f8313005e265c06b89ae805f002c066801b042608447888efd26fe09847b987411ec9002e00580cd0122006c193831f064a0c4c10982110e861d243a592330276054490c8a831c32506ca0c815503fe08341108235005e0b842808ee70562267a11ac99720e226ba110c411082625aa106c01b0626253c4a18501005d07fe4ce894701ae270a0aac013004a23f209dc74b13be033206cc64f0c92190432989c51346278c4d9878512b5002e00d959f23e2033404883250422002c0a889f50e0a1d0c3a08f0b1dfa09847b240cd80360c944c8409180360c7c19283130422053406680911306036477e8e290e7a0ac47b641139f823eec71f80e7856214044cf40d9930a4dfc7b940cd819a006c0928107064e0c7c19283130122260c4b38c31273e219482281fd0c2e0a12066c01b064e0c940488986818b3bbc71e85011f5102c610982110e921d1c3288dc31f0a098c7d340918036053c005c2130422002a031c213042a10aca6c4053a06a0644a22403983aa102c83e40238bea41f200dc0630036110c21f802303aa41f2011c063003610fc221802303ae41f2011c9150072018c18e8013004203ec00d84450622193c32486410ca63444474401b8072018c18e8311122a193c32486410426004c3298021019a344406c80c5003603ec0118053128a50349dc40539a12024421e8e1480470314109896912d624f4058896c8037245401c8063063a031406686530c82193c18886491a2203641918213080a014c989801b021a53744b6401b8ca6190432786491a22084c009801b042226b44d989b10c9a008cb1c80aa80a73c3402940d986462642066c0392a26018a058c0d1047e384a011c2131e2208fc01189ae81334114af74063922a018c50280390162369c7a787150131) (q (ReplayFast.packedGroup 6 0x1d6438640bf89da02fa3acccbf15fa1744216947b0ef258ac63d90f70ed233a23a8c411052e4f1c9cf474f88224e7a329c65319e11cae3b88f568e3b502c82646539516187c57e950319e6152c20f85d128ae22fc46188110fea415ca698107028a051c0458bf30ca60c54611935d01aa2d7c1098ce08dab081c62c46738c0233a2329cc7b0ee233a42ec86528c3f33c436a8a8b0c3e2edc65f93810ce60c1c61146738826185c1fb939f2c6221943398ce08e23041ca36470d926633ca30fca8b176e32fc62c8617082657bc8228865117a4e7c611948707f22d7c8218ce112464f8c2a0861e8dfb39844ec46e98b8a314236ac6d519e11b962228ee88dab1b545db950306062a2c3728afd19e6308c2a5830917e61ba43fa88c328ad1b9618186170dc91ba69b193b50182422c67046e596be33cc17b8c228dc317449ad46d59516540c57e8bb718b233cc369d5ef0a965872365c5d128a11ade995825300f64a02354c6c926d22442351c60f255e07bc024838d884a0e3405b904a8d0f52bc86b4681a0e21b8c06b93c307a6516c8cf467d8a8a52d233bc403164e0ed4089822f285d19ce82291fd28d919b63da90a28cbb109c3c3844e8cab1e1c36446518e360022323c0c10db64862321c4270f021eba2c8c78729050eae208948e823b0eac08e8a0689971ee4ab1444d8c2207542729639271e17f408d81210ac600a2225c1d509ca58e42fe938f0ac604ea224c0d904010f5e6df831f1c7504761eb811c81c7038c07a802887af17441eb4287885a0a1a1ebc5c3125d04761d5811d140d0f361fa8769099610d2153c7870c86529208ec11d0c0227da08ec3d70892272408e897f0c2e0f3208ec44913920eac225842d231604743dc83cd0bd60a9c2cf947a8893112c224844d12fe462c08e8591054f11344bf844b1e7612141534591889616742228f14889311242258d631a9a35046a287b3098228342c886af13ad190e29385ae87af0f5c500463580ce1ee22f6c42d0f0e17b2227c7ab0f5e1c543dc444d889e11340e886170c6915de2b181a502f249fa25dc1652c1d04768d2859f0b4a405a08cc11d023200a21ebc4bb12710f5608e935e879b113c226862107aa22f41e783cd10bd0f56227844d21a60f541eb8634897712ec4fb45258a96515a25dc4bb0756113c2258a0712fe18549d488bd11561634288c1872315141611f8388898705bc26144bb8756113c22681d10c32064c28888b1211a208c0fd83d710c2180450343ab89760eac2ed8576897b176c31944bb8ca212ec42d84bc897712ec282866d0a491416282852592ee15dc4978651089655843da90d90b3e166c4de81911d79141625d85050c1615dc2d88449089e15cc45488191272194425e84bb0f520c6c4d444bd897a245a282c50526ce27aa282c7b50ca112ee25d85050c86254429293668c874c7432845078c1a4c62282c5070ca215dc2d883ab0c86183c941863102ca1edc28289cf0a7627ba282c449089e181c2b988a5112a141450646438ca2141c1d5894b0a761972283c50712c619441d584ef080a19542248f288a0f258c32884bd13d64c3448b44bd8c8e27ac4fb86510aee16c4224844f0c0e12f4452857302ca4b243398962897b190c33b86510aee16c4224844d111a225425e85070182034c958891c8cef191c321853d13d5191e4fb86470ce622a440c880d114a22342bb85b10756275c49c84bd02da15243d49521141a26a418c89928ce718242bb85b10892113c2b9866d82da24e2323c64712c51976a81895c8c8f183432883ab0c8e18c43db89d70a922832323c651256203042bb85b10756275c32389388aef15dc328c4bb139115de22483ab0aee13bc32187b51eb63cdc86184711eca011c25c8dbc8c8b1ed431945778c661edc32891210f6e0eac4e686af0c8a0eac2bb89cc8c8b112422586448b23112422585908997218c26544c38ed2132a25dc4c3097627aa2bbc5c713b512ee25d85b1224112ee25d93d7111d12ee2bb86430cba1abc1d58449089612ec2a489e7122d1986a6286c4854f415c29682a68cbb211c506465b809a4142328d12113c9130e2618a0d0ca24baa32ad0cb25325132130c40b208203840f780f304c1194e3b48f56897b1124225808d097919462d8857700b6130c506464f88e211bc006928a8c933e7c2b94647811a11242258149097a222c3f946459e563d448d58f3a8b47011c03980a88987190c2d184c313ee1abc224844b0c0e171c28284bb1116224a321c3ab13ad130e1d584c313ad1906307840b208203840f780f30c7710b412d45058756275c29d8449089a141428386e3018241044d445a3875614ec4eb45919a8235148d58d508b0b14ec2e38f42898727dc49c85c90aed0eae1d584c312fd15de2bb896289874c24261457793ee15dc49c456b832a41d22b4c60f0816410414281ee898715ac261923f12c5130e48b856b0c6615a42b584c3224227aa2bcc28d0516137a261c4c30a861ec4506456b8b6215ac2bc89388b071da497045798ad227dc2bbc449089e18240b695f129e915ae2d88569075615ac4bf457187924b1a2b5c9630c1e462c4fb8939030e10e44348807039205940b793c5137515a64e485692632183c4b14569aac21de43da83ab0892113c225897f2b0e4c6431981870bfe27dc2d885d51402) (ReplayFast.packedGroup 6 0x42ac48bc067113d242e821890a8b4f04c446f81870c36509c4848a3f0b4e121448687b91226167c22791a5122b103415d8a429227186c09888df118b1ee47ad45a78c362424098942711be177c2d385a5118a243638a911c918b186c3dc8a7b2041169e30d85df121217c40989427147e237c0c391fb089e169c462840d085a109c38a82bb255242847aa8a371cd60b84782490b94f63d0a462c909284e102c53e8a7b2c7a3d0c2ce81eb245223148954909881607ba483c61721e1240630880f913952396865929903d522ce1df8f16841b2b7478b40bf817e0832098c1310b8620f62e88af68e7723244378b8d082222cc21b41af917a4114af78ba6834f06bc0d380288d171ee47a744498002167c7654131826211243458b692b964f8c31286210a82185c5d9468ba0861a2a379d0d92b31112622487710c3623a47bb87b91e4252b418c83bc8893410c2cb84490d1724ec93c854119c9165e0338577a95a56c479244498c361ee439d8f4e826304c4345842d0c3624ec227844916d21c543c38779074e0c6421c89dd10ca21b408388a70c4a15045f58c4f14b2325a224c42d0c36113c3c383bf03aa1ee40828fe10b2e167c101852b1fb217f42a0861119c904c6216861b089e1dfcb1587b9020a09e4117857708921a2c41e893b0ef20e9ca3f81310dee339458085410de504c65ee8130907b10b420594a50f0e499441e81ad0ddb29cc46e468b8c36239447483a7085a113c3c3947f077e1dc42bd89011fbe3ed43dc879f0bbe45bc39286ed1fda12447e68fe90da21a2c2d4882a920343641df8fee91d3451463548e5885a15dc472844981c203cc09d844891cb410c216962b0e76186c3dc844f0de62b6a39dc54b0a8232c2379c77f020a09e411783a70f0e51fc3bc842d2c56186c31288c1100e43d43cb8763026219d4198857704ba1bcc0c3859f22ea07248038d2b1f491bce106817b00aa408405185de8263102c9e582d7280e0a84a17828b026208da376c42d0dda1bcc13880090e764fc2471c5d1143523867ad88df8b86174450e48dd86820eca46dc6f70dde0182465c8cb005123663008a8691ab580c31248cda69a535cb168ff2918b038446248cb9fe2498a462c0f301b1175e2a385d691770fd41e8487781c221da45cc40b0be2158c18681ef01e6060245ac91f185d22ce1fa8b92870708fc1c148b1a5ca4ccc48648a98e0a244a0d5c57729a2085c05fc13b035603647f880be8047106408680229147152c72c489f803200340c048939246339c57c488faa164c1a444c8cf29e9221e00c848e910b549c90c43cd8b9605bc1e64879924658a243bc0f3005121d6300860319b5218e1268ca490c305bc0e447cb8f964d7242fc76902de4c2a42bc0d50dc60ae242ac08b039520f60eb83b7044e0d04593898125da41541508179005120ee3b4816f2b091b7e35586df0e6d20e6af79045117a185c7c948318f42434a416c63d24811f462fe875f0acd1f1e071908a8f1713948fd931f0bf91db6215962a8c7f1ac43cd412f847e0b9c09787050ef218fa096d4a9025a5402163c2bd058e0fc2321c6170fa257ba096c671298d03f630f864301fa4cfc67940fd95fa1db465f80fd0c861e2c5db841309ca47ec391852f0ef2470c03c869f020e04b42478053193e20b4272843910d243d49c78ce90b964b5c3cc90f718f61ac43b18d8b076e2fca3c5c2070c8731643e3841115fa20b44188bb70f8e3164545810d087221944248afd00a6327c07e84e50c3e18340ea85fd18b22a2c4188bb7021a1f1c20886430e0a1d441748c23052a03e4a1380b32166057485d4643a386190c3c548318f8e316407e861f08222bf43ff882d96be209e1fc843710ce2044a7a8ce88f8f32fc3b6c61f0a0e03f236ac6d503ee1de441090450f4e212c43287052a391b562098191210207da07ec0fd197e1b545db8afd1516338430f876d08263384a478b5f267e10ac67985430f8e308c37f80d52a821b8c433886b10861fd43e68723233e4ed40a28737052a2fcc08386a5266a3f4a3e3c42b03aa104c205829f07e20cd43e38c9f20c231eca15886b0fea1c8c8fd830107422fcc17f808b27251f1e20990350322219442994888edb2edc62c810d00a6327c2098427087221ac3fa876f19e646443b680d518451db6a478b5f087221ac3fa860f0eda4642029c41300a51b56545861f19c203f465f86d507562d7c82b918b0ad2308c06a93970dc6346467940fd99c203f43e3480d82021bfcafc47c7976e187c54584210f6a4c745af87c7214631623e3c0d3021a1f1c8c892f719e51f1e08683998fde1fc43e388110796439207ecce10c3e2a2c0eb8259083e0674ac38b5f01a61ed4ab08e29020202dc07e84032a760e642234801815e36fa1c0c3810001098630782608fff10b4272860d06c21e449c781fe8ffb1eec412411d823a43223ddc11d0f751fe608e88b28fef047446547c5823a1f123dfc11d0f7d1fb62098411170d1a8e20586a28fcf48ac0d947e5a7824bbc85940138026486a3c6d3c10f1a42ca084c4e5260e17f422c81088fbb0234abd47db811a546a3c8c5db22411e363bb92ee8f17563c2b34773884e1dbe3d892f68edb03041864761a532432c8bc47598ee23d2a30fc61f19e11c362e08af08ca71054829461f8c3e2a2c57e8653197e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24f64b08023063a10fc222896312d252e44b58023063a1b3449e496b888a3c5a49ec93d14f525a636694d326c202bc129950117c23c5a4b1c961004602bc4b14967a4ee54424b1c31d0d9a11143ab82c922a22f8430d91b10bad258618a8022854f14c491e82a692bb14d491e894892b7121491449518a6a14c43cf91c8929f05bc744494b8c9628524a4c79f0b5d069628781a50275251e2a58ce4928b3f9c6ea82631f6d238646d88e0928736f471481411e9d250605787751eca3d6c57d8dbc927b2f848919150837306e46d547bd8c721ef249cc0af0a96151c5f08ae5011636cc2e28ccc8f9307643e449378c062bba494d0a126564b9412993332955206e5e08b750c2e206caf74917a5de42a248ad58f0eee06022d3c06f299d11262a5854118990d5e2a5854117d108361fe8b4a835f0efc7324177866e05ac1ab40bf897212b46ec40238a2a29e40d785a7267a06bc10680230892139437a831902ee24a2011c515017e2aec22489150a8232b461e8023173d24562d38f4e8893245c0d7c1af0b4e428a0d7c1af0a2a29e210fc105234a1dfc13c41af8b4e1454224821f035e152c661421f922a087a224cf4f0a96170c65b421f8b4e08344898491090a3d0449b8f5b0892220485a821f066124de28a9352925b1c14ac0490189aa011c26e48e1880e419233fc8cb02a918d62f893d48b4f083430d86348aef456c38a859b242114562d385770a29169e10680670a2b19fc2d380bf1b2e145430d89010b62186c2ef8a432c72041c7124515841a19fc30d8515122612448b78f410892220485a821f21b224b210fc34f055609741138efd043e345c32f8f37099a3d92108c2110916484233fc67f041a169c03388e08cff169c33f492fa2c64372496c3c31e4924762378679252515b63cf856c8b4f169c18385a7116b186c9c045a78b4e10e237ec5e72c09169e48e88b50b4e181437e820d10ce2044a4090db01822ecc37a831912531c5403392110a3e46bc3a6491d8b4e1bf445a83f9123a43e45c288891541247645a85a710da229c37e8bbb26aa24b245ac8b5122f00f410648b5840e22d448ac61b1203415c095890101ee03648c54901a0ae462c09580d9085a1ee422781050f061dfc13c88db2ad522d62d383f926c222d445f88c9102221bca4083d121f230d245ad3610b4e0fe445a89010c4a24b42a083d11929240621b840f0822170c61b48b5a0ae041c2d38867102240dca40886b0fea22d42a58cdd11122bb245ac625028e070c2e18ae88e77170c5ae45a7ab96169a309c61b0baf177c7a145a7817e173c2d380bf0c26175c39d854b116a13a44b98b12916b1cec2a588b48baf083405f85d70a9610b4b158b64916b13a45ad4613817e184c39d8541161625cc5a8473b8c46189430b8b0c8c27083405f85d70a96150401e8b528baf18942e180bf16b9169e05f85a70a8e2d3a2d3cb7f0c4915b69f4827088d71e1c1d743518c0a18045a342fd8b3e462a106c351041a13a417e8351041a02fc37a84e50e2a52b4a36852f091a437c18381770eee147c48083dd28f6166c23542fd86a2083417e84e98e2a537a17ec35127c208361a8820d05fa169c2d884e914f90bf605f820d06a252b438a877115760bf42428535020e13a42d883bf1e423c5c2a08bb31c4a23a2274c715298613b4242853509d201d4183813685fb52b418382fd194e175c0d7c625035e310217ec2fd0b9a151c31288bd11921cec822886f0c2e480445a446b8ee205fc1df80e71cf63c842e882478ada2bda106c3510c3652b438a80bf0c262aec0eb9057085a4fc409587790efe1e0c12394a308d6083453e891d1502245c43386250c42245429c85e7220e28b49708a6088d71af4287859f01b211ac26a420d86a252b410642fda0be30cc21a886710220bf2106c61b0bbe0efc10680e688fb05fc4858e8c85fb33245a7913318dd019623e88fb08f6019478886891cea0bf47b94927882250aa48ec81114622a1c9ec8a649237149c9394917917e2304464881121ea21bc48a891714564f6452f4917922e4f644a68a5c922f4b5c514491594e228bc4a68a6a922729ec7a740e582760392465c1d927a11a362b088da8bbb1394297926f04f111262bd847b08fa1a34034844886a7424c85a85dd06a63cdc94b8efc81cb232c072802886a3186c1a8490b942228bc50e816b14c5240693e92ef05ad1bce14f8e008b4f236452186170c4223244378a79082650ac53245979202509a098d0b70cde36fa05fc131017e52b42cb857d8ee20efc8838f20817f02fc30d857d1226177c248916f0262237c8218a3f0af61ee45218ecb0de63d04034847d110242d42d3877f118a09c413c9032918b0d3c1558657045e3bf41128cc700623cdc2678dbc8b4f186c0ea844f0b5e10342f885f726fa041c9a4457d817e462a225c6110895039e1df8f18817f02fc2cf813111be061c0739043147e186c48a844e86a31ee437940e7817e167c30d842d089d02fe2d381590262237c0738491090a244c38a94ad017e14d403a90aa817f0aac21683a7017e51fc0bd8043009e01441df8fad1f123f0c7e48dcf06a215f233fc8df0c362312073c5a70262237c48594ad16d2432c48d877f0f06091c073867f2156245c7ad467f82b210b405f91952c56013c3b8874b0cfd246e38a93f122b6) (ReplayFast.packedGroup 6 0x2b1c5988015185d1d7638f944e887b1c1421e45cd8ba217343ae48df8a7e150451048d38b862b0a06cc3f71835008e06c802311a6186c32e93e30ba2196664b8515a8a22eca011c65926121454011832e91a7036457748d184be49520d0c6052a0d01a603481a081b313bc06c417787fa05da463c40725f523162d995f68987172c261424b8d1e092a268c41b09a122ce13288c6841b0fd410645a3801203f21b1c4c50b450ab603682ac85c7108c696428985123e6a0d0c68f034109c62088413170503661b1853904e2036445982e30ba2180ca568bad28a23232171c8b301b209c41b186590a821744301871502e6041c7128a4305c622e62088b8c85c71c54a5681730ba2180c0838e25063e2df41fb843510ca21245c68297173a0b8c11f832516e922ce1b180d904e214fc30d865d0ba2180c65194511775087e20884131715036601183630a7e150429c861b0f722a3c66c821f234a10b424281250a62080c276859f01b2240405086c112d909c61b1853915ce0d8c32c85410a7e180c4598b011446121438a8173298640cc0838aa51c4a16c48e482710d7a053c26e48b380460d8c29f854126122882458c3f7007520a61fc8b548cb332cc56d82c30cb2186c32e9353174e5144644465986c620a4011c61b0cba19640119194905314fc661469d85764df40c3810712f90a9e24282a686c74f8c34e83630c2e572c31143638d3a0d8c4988aa48d3b186c32e869d10370b0c30b8623117a411456d8775a1ae322234ec363174d196621681250e2a2774a3d4363a612186c32e83628ca3035c52845af82da318a2bec6e30e65120e06c850e88fb10240bd81ea887b22fc9a888c286c7008c7a7431d881e104461d41afa2ae434a011c009065e019c004832904ba0cbc3a587430e920efc0d78023020222cc78d8f1d1e3e385432c8829063a09b4774402380120cbc3a181af223a40cc1df8023065209743a5940f07ba51ec89282710cae0c7678d8f171e3e53dc77f41af890a0024197874b0c3645bc2be8771077e56d4897402380120cbc0338009065e1d0c29a90a102e60efc0d78eff1e2e3c7c170949f14ad002601183030011089604792ba834b1dc48838f568013008c18e80088043106cb114009834a2584004802308060084494841b088e0d8c1da88b908f900860d28961001215ec30d88df14963c447ad85df22de12447a0882b110242d40d28d6112c2008c21090d90f5a008411288c507810d8e49490e324260e6c2d74021801206944b08023080643643d587ad00420894a87843d12ee0d8a21ec2bd045e449a1b1c8df1fc106964b0836321c6002401188b1294a1e1c34e944f12921b243b888b903490d8e01189610012237c5258421088a04b405784851e32134c519959100da01bc4ae434d830e19520d2c90b02fe441c744400980460c0c00440a7a3020d32022cdf51dba06f47544021a1b222c44a29593012100264b083630012537cb1c8a73020e1214011831d014e0694041951501ee11a4022851f022e13542d888d50a9600845fc41a592c20d8c00494df2c7229cc2428023063a029c49e85b11e4a0c74155843d0eea410c6de89431e9e3d042e782c905a203dc2a5868f1dfa19347b681a515662dcc3319451276d0d8e011831d12c2029c30d83630906173c2ef8f5b12722542241c023083e029c201819d088e186c2ef8023063a258436680a712824d849954363a08600221afc46909b100260118009014e433a1abcdbd04c63c421a9c92b1b61019634784828013002401180a727ed0026011843d00120c54539831d014e100c86c87ab044a0f0432b822f00ca045c8e6835300da2344469804327d90d4e326835280cb029c0118315063a0d4c1e0834f048a01b4469806486a70d5c7a7422588421942004c023062a029c201842121b21eac458871b04e20024ad1822f044a008c18a963b29960c74053819d0c9a206a112c0a70e36008c21087ab04e2100c18a90d92b4608bc32b834f00460c740324009814e008c21090d9062a22c4004831d08060aac2bd81d507e2260407980e1044a487402b848d088e07543ba836306be3d044898f770d1e3a34241849106a62202112c023062a029c86c84210806568a004c97f069e0af415f82a307ce008c18e80a721b2002432b8065855615ec7148efd122600dc2488485044a3d0441290f300c92606011831d014e42244ad891292ff0f9c0118315014e100c86c95a292ef02441bd810290370d5c40d40a780460c0c053497397261da45da49518ba225424b4c787122125462e193550c862b0a40dd4411035058e1f581631fe124f626e84d70cde4402053c0230f6625444b98961127a008c22280a712ed11262b085dc814f01b44b482ad014e56443bb804714664d8478b84492b16537a224c5410a961124a2e8c9492ef008c222895112e6258403680230806533c05380431e2e152c5598b212aa62fb24b9c96112a225a40118445087e04b44b94969a6564d844b44973804611144b08f170a962fe24a8c0230f66008c49e84850a6a58e44b0895112ee134c4be806f2b22111493b8a3312e525f6242895c92ef121491e85352c721d5c22282c90f3e1c7c2d7944f295225ce1ab8f1692db121426e9493298a47024b5d297266125a68718a7300ee450a4b1ca731491206e5f785c31035)) (q (ReplayFast.packedGroup 6 0x290a33bc427080e0d040ea83f1054251cc1da90550cee362c364807b2179251e4a0831b1462180c2de86150c4222fc4508811117a13e454349458c06047452d494180462352496c023197d22c630185bd0c2a188445f88111161241e118918a8fbb008c3ee8cbf0b7a186c47485d90e55240630188e3974e047462047dd8046235418d86030b7a185431084272a061f7418a8a4b11222a3a46ac31b151522c64588c6a89f3073c2ad94f303c205b427c48b1a6d62d2a448c8c121ea230c3e686b120f25254a29481b8d321c721b8c341076e089c1b8952b24ad0fae076840b29a207ac1ea81791fe244f21f0c3eb07c20dd23f8c1650a71093612682fe8fd7065442a44f98ae60f3c27c47dd8a7e2a3a3adc6c91222257c03d8fd527dd14e62de954a886b42e428743d38a7e33ca08ec4192c69008e08e802315dd03662a2862480470f4c08e85391282142c011861b27021d6c18380d908691d6e2078413173110d621a8865208a325c9b98bb28c87104ca0145918116235229cc11d0a1632ca0d0c3f90c0a185c20981a121a5142e08e8aef0046081c08e8bb30c86142c08e8ce50b22152c30b811d28ae22f482290d70a71164608e8023147e238ca28954d14d114e6011954d192d0ad610d82b48a17550c01145098dc6330a232c3fb066e05bcaa343d3840e008a08ec023040e04720ccc3f720e20f4c2eb411d823a1194552411d88ca164429c860311be185c31188c30f9a1fd445f8891108600240118b01125655343ee92db144624d456a80d50eb606640cb82b70a1614240a4951709c600fc08e47dd80122afa29cc4650b22190c29c87dd0c06185c31188c910de1dd656d9541157d14e601185390a7e251c57246cb8ed23da22c8c0230c2e1194aa18591128a0024365854114451b2e301862315b623244378abf07ee0f4456a469d8f7e1faa2f2cabd27862a6a232c69d0d9611942a08931174d119636585410d3a008c2f280d526aa119438bc30916e917962f280090d3a2df2365c69d0bca290a34ec5e50012180c01186170d3a150431188bd1192411443790d70e2e1fc4365881b0c06185c2a0862311861f343fa88bf11221dd240dc5412a9a24c460447f18c2e435c011842b0b22206c209942b2a8258ac5fe47178c2e180c34e85410c46230c3e687f5117e224401187170eea008c2f280090d3a553430b86030a82188c45e904521ae302a38bd5430d97180c30b85410c4655343f8469d8bca00243018023116214fc48087170012180c2c886cb0d39240629f9543151d22c630b86030c4622f482290d70bca002401188b12a9a1a7238bc61714a61c5c53b469d8c2e299c209869c9163185c301862311861f340119543151e240437192db0612292a3bac0d50dc6142c0a2873309c224b238bc41311611a7652788b114cd179601185e50e2e0c4c34e89488e2f1c5c464886f0eea250449890350a7e328a38bc775128217943218023119221bc21594830e2e0c1c9aa81272c56241c29a83bf22ae166c1e88fcf0a722e5a3bac643174e179630186170bca25144a08617117a411486b8ca30a7e24c432189410c2e22f4822877483430fe40d08d0e9293049c391862502e637224a3c723120d2516189802292870f147924941aa9a008a49cc705120f049c0b945c58c2e17123f8c8bd208a435c65147dd860a008a3cbc61727411a7629c853f024e1c8c0b98baa8c870c3c0114613882a08fcad545e98dc62d922ebd3c301ae51e22e2c5c52a1910f666793d918dd07ee0c88a6e804707ec62793e300450a9e2a585e1253a5874900402383f62bbc15381fb00461f7421e85d1150a4de42108ce50a961894460880717660674083850f12724d5a21ec5d103f60a9c00487dd150a306c5aa934f102222fc4a38624854f07ec62793e30046216c0fd8bb303f62bbc2e881fb0fba3394a2895bd1b02041c0c3843d0a8a325c1538cc8887b07ec64b81870c360a9c2eb41fb83f614fc2a0843d0fba2a3a21ec1fb0a7e10f43ee8c5c887b1f740fd853f0a72180c011885b19b22c045dd85d108321a74a2890d9194507ee3ee843d0bd207ec06a8ac718ba1b8c62e86030ba2515c9ab88bf2802041c44887050a16138429941fb887a07ec52d45e9887a07ec0048bfa887b180c01181fb0fba1e5c3218009120e035421e9355033a041c0a287f10fea224446186230bd2142c371857d96021714677443d81aa180c321862526ae041c0ce88c30f9a1fd406a8bbb0c26244c2be84850879241e30187970c86002455f8b7d18521084a2b85d1118623043fa8807120e415c083850f028a24e60c380c11281241ea358b2a8f2f002437f9565151e288ca2b85d10842500446188c10e0a1f3487a87af0e6e1de43588a4b0f2e57fc883490180122952469d12d03d51f76a8180228c27035455287dd1759092e06a8b0483f707ec4a1802306361bfc42d831b1776244c7a341fb83f6092c2e888d2849707ec301893900460c840fd861309220df424294a50e3e2404a278f3904963c0a480d0d90f0e52943648949120217c42b1840503e24a0c44f80da83f7184c4a286030c2e188c45e90450832241c08381fb030e16c4a5349458c061064309869d1e9d250e01187b31e9d250682d847e92732b1ca288c3a8c2717343094015802a2c52495c6e3157d244e3718b7c9203) (q (ReplayFast.packedGroup 6 0x240496740b18586000c011861b0162187c2de82a702322a14659893b007a3392153c2c30842008c05882a70232075c17d90572316534c9fe953b000e4bf423f82cd20c50bee30d80230162187c2de82a700062aec0d788bf118220444038c97150a2d543f58649062a2faa08cc61b004602c430f82a70006325c1e985bd08fa16f428a40b185860a9c00180230ae204646708c970cb210b4058918b20ae048ca6993fd2a764854154c2fb055119660ca85bd129211f62f18941253904662b882a70006008c30d831b27c617442ec87dd192e065476081b527fa54ec82b8123050e04640af847c8ae3000c011865919c221d455d81af119221bc45e88530ae232ca43ac003054e2aec32c802319c218544588c808cb3216c55d802300060a9c3ee85bd0cb11f7664885d128a224c23e9c9410bc6514223ec42d03ae101423f83f1055215fc3ee43d3832a064c5cc42a7854e11f44a282c327c6008c1ea83d288fb1f4c0018cb287ab462c1ea90570346036c23e81188fa70a9c4a281d520ae10141618341076a134405d8907296611f2161c0230c36176400185d10ee23d5c66f876918e90a9e4b082a7128a0754001802305862ec45cf929d19a90b0e2e8861710ea1f4c83089650c020b0c60b896d87ee510a4b2c1930c2e1884b1a88bd082622ac656903920cd1f4e3e9904510ca22f40d78439058521d665788751161258615389610b7a0ed4011861b0bb23c624b0c003004633824aec4270f5e45c41d947d3a6e22a5c92246b9a4961ae40d942a7928a000c0118961054e33844ae8023000625144b08ce112920a9e670896519ca4a740c985e30b7a18544b68a3f054e152c624862523f622f43bc87d292db17fc9418165061e532420c8c4892cb06bc46088070b7a2ecc0c9811d12ca313c542885506122faa4b2c30f189d258600180232a0633844a4895da53a0b0ca7f8c7492a3254459b816f16a125460b5816d18e1251655d8023000625146708615116232ca4a4c1af117a41145d99371196522c62e888b0928b2aec001802319c206bc45f8949128a2d54450881112a2216c324495191a6238c3b1816520d2337a4a4cabb0046000c6708b55035e22fc4088003176604746278303061e19224a2cabb0046000c67081af117e20444a292cf18e925160018b549283105c3be81849263216c5d8464998364d3c54244f589fe13d43244027901e009c409492da1463102480c16b2a5d009e44e81cf004d1fb627895da87d7086ca3741af8c2a5802001c003035e180c011930907a7335407e41af8006180c66a800300460f4c0118003125a180c2e8890101fa109cb1583130c061fb41f581ae925b24b41e9c3d3126124b618f80fc92032edca288c9e8163102c07680b09163572c3104879a1460c4c3dc4571881e15c41e8400380061504011861b116216f443c48b1827222c2329c1950efa194a471c403046223561da855491a7100c11883b5249122c601180fc90f317647a142fb85f61f72131c195032628ea0d2c61b10f1000e0d2800304c64c2453c42639162098c0d280030c364e0448048b18c06098c0d2800314f21c5430a85bd0c4222f445588e3174e049c8fd819310c314d43bc84f988f2164a131c1a5125a000e011861b0006540c37f89230bb23d4c98495648007008c1318a8b0c0618542de8621118243d440388c30f9a22f445590451486064c08e92d92a062a3cab289450a7e47ec3bc92db28a6164c0e586a70d5e000a131c3270dfe098c18783270c0613e429f8f470dc6244c08e8bfa89f3180c5dd811d18b9098e011826307d7185c5db42638ba2180c3108327084233cc29f889106422fca0d2c60300460fac0d2826309f2218407e8a670c2a16f431088bd115606543be906714e12186203802301da2184058d18b20ae54ec05881ea870710541c145238c42065445e88ab0a4513e61f581a504c6180c01188b101fa28ac30a85bd259622f445f8811114213e2458c8b110c210b4203860300461744182831728fe0f0c4a086150c4222f446088d310a6201c87a819512922efc20a895711aa07224a4c3170396020c0964941997a2f4c29f889128ad235696381650ec64f22469cc8712922f2a458c03d10c3008c182860311c622c2376c3c31d71098e011831b0dda0e9c011831b2a061bb43018a8b0b7a185431088c121ea201c45e885314de06544308315234a292c3bc838904c6072a430d47f08420c542228a4b23161ab409647ddaa664fc2131c26328a51bb63768a8a834b0fac3018023034a1f7446a86150b7a1884460880711a6299c52f819510c229c2469c8d3060a240246ac7dd151622c4469c0ed0816462ca9d88d29163320c301861b17422594a2847dd916232fa376ca430b7a180ca288a6e834b008c46a831b0b7a186c2ec81a487d7180c01187dd06820fac181906120ba075418280fd145628f49659635117e0f1c40894f314e10fae3ee802312821bb44a88a790c060fac4714951884e2a2c18b83eb17a62e8465a8617124258ac4a48cbc8ddb250401186ed197d13e627c8a70929314fc44846ed8c0616f430a8621117e22f45a588a1102213e465c4231844e101c89e82a1084e0d040eb9473045e08b4089823127e21bb41014947823a2e9a4a0c7dd0682101c21383b51282251c0ea831b20aa0fc41508907128a) (ReplayFast.packedGroup 6 0x164192827d10b2309c62d874f10d243d41f58743077a109ca5287af19e21de4aa28cec87d709f418f8c2704364be41f543bd8e960c4c02c8325077a24c40a7946c87d70164192831f10b20ef47c8427d863e455c18980590db61cf43a486f10dd609f461c843310ce210c61383eb18b5155e05f85568377004400681ba820b053c82b40918e7a1d24082405980b20c6c04883270dfe55cc78e40918ef6016602c87b90de60c5c480957480b301640a8831f064a0c4c8a6890717ee24c43a58741126a0242498cdbf0e2a24d2483c325077a109c4988325077a109c18f831317ee01648a68151048a484ca3d40bf920e02fc0974907894e12cc25a8ddc82070a341e2405980b2040c18b86f38f72250a0e0ce831cee07046cc44a19be229042508de48aaf4f6c6f742339e8e3d742548f2e82070164ab9810300950166081831f064a241c02c874b25662fdc63e8f910016086c60c4059920e0c9418f8725020604e45fb8c7d0de644fc95f8233005654647f48fd700b2155c7e246f399c61bcc6134935a1c6258c29a46f384361bcc71649318e964bda483c3250789040e08183c512030c5c19286fe82072404182831f062e0b2c3de87b917ee48bc7c88fe70206099412b80711ba9240e0a783b10a69240637f87490ee254647f748ed82b243aa467d297002522be0008e830f1e3a122c0c5810b12072243ac55b115e507a2dac55b0b6a162a42cd13f2b51175e14b83ff0bad21461ff87648ff3177c07347eb8d623f8a3eec3b50682331436393870d2624423e2c1710ed22144a6d479587fe4ca23bdc44505c91d960c895d28ebb0644153472f8b7e224a20ec4e5083a1472323d2850c8e0aca384c1272a69113607784e5089a26aa379ceef0a023e3236fc12100511b6630593e68d97053491946a385461b6232cc3352849192621390bd24861d743d7437fa08a0dfa2f3c2a125e5091e35882468ae3156c2da85828aa714ec83c4515aac21ed42cf863285fb36a417e92ea89ab175426a450d8a564fc2278d0730baa17c42f9855d0c650e8629d86af0e5d056e060850c818f031ca818aff018e4cfc5778aff018e0e840ad8515063e0c643b7842715a22864560810d09e22aaa28acd19154513c61e1945e82b72bfc06383a109e20c6428a8ac70826288c55a810d0f62154c900815b0c65154e41090451096219421883cb07b60ba456a87051231056e511861901fa43640ad85d50a7a2b9a28acd19154913c6063831f07410eae089915487432bfc063933f074105e620493c502f2036c0f843a195fe031c1d08adb157e2b1c57784110f62016c0829057153a1c14083931127850e8657f80c715de016c56d8abf154a2a741ccc41320e10cfe3bc92d684c349940d6954e823f047c39193ce849b182c86d42478e62140483c41998baa524a097cffd203a12bc6f840cf95262b5c0b88ac8818f2bfc0638b0115de033c511931d153a034c09781010dfe24ac710412f95de033c511931d153a034c3da95610842100c1818ac703322a940ce9587020e061c2239191062a0e7c3f78ab515aa2124429812e8333043406983992321033e3da931d153a0c6c55f839321462b1a063caef16022b6c57f80c7084e033c511854303322a941238abf01aa412c0839548848f091c56383ab0d462a72123c261153a233ca4041999602033c5118aef0a86109c0cc8abf12560fdc06a9541272e219c4358ac710861fd43e6872310ae051496d8295020e093455a4199819e288c5778b010826523c54e81d50a86102c0cc8ac7021a091c07e861929da2f1a123c10d082652943c387050872219443590450f9a07dc39a81870d5e43fc5734199884e0a7c830872323f6553456783a101fa0fd417f86190aa5033e5808aef019e1bfc55f892b03322a741238aa507aa2b3c3b886cb15ed091e0cc8a9d1aae354c30784132a822194435886f208a1f34a8b8ae720e618b47a38af715fa181c2ad861903fa17bc08384e109e214c42608f2e819f033cacf8aa4819f4b7c54e83f915de182c2138b01082610dc433886b10d220443e690f503ca078c1238501062e2ad435880cf0e61091e57792df153a182c1fc8413160210dc433881103c621a487a886b0f9a109c18b8ab50d6241e4067c7050f5e1de43ca82471205031e56d8b01018e033c0e9d3091549033e5808adb15aa103c57780cf157e24ac0cc939f153a2194435860f208a1f349748afd2a2e41cc57340cf96022b6c0638ad5081e4b7c54e83f9019e10dc432904525d2074c57e429da7b22bda0e9cad5158e0c5c55a8929032f0f0ca2e415b95aa2b1c55a892907863eaa067cadb060a031e56a840f15de288c2a1948f153a031c552842d2096143c08385692a92035455f40c794462bbc2a18ad5081e031c55f892b07ee03549cf939710ca219c4358ac710a6210c3fa872323f610ac42b81450ef20a541ec810705fe08f4ae140c795aa103c5778a23291e2a742a1893502b62b1c08684392a921f3cae3886510ce21ac06780c71cce179c82288490f9a07dc14e86df0e12065c3e287f90ef60cfc0e9876515ed056e205860f15aa103c282949d10a61c8c8fd93230ef210e4a0b886b020e04cc3fa8145018207cc11b815a8a0b075420586f288fb1c8c8fd862d024e23b217dc3a3204d04660c98118854f141442c86128233)))) (q (q (ReplayFast.packedGroup 6 0x13a40838f7b194e4df213ec31f0b4505d6016803d176e4d54033827c82af180467740358c022ed2016c287079e00f4226802d05d232fc20c861709ee1b3c21b886510ce411440881fd0c4e043c088867b0c0a06844cd90db02ae00d42e181750ff627f43dd44f78c2e25545af42e9850e00b401e83cf089a0ba427b857d0832185c4aa8b6489ef106430b84f70b621cec1fc8a7f086e1514432904503fa189c0838187294e170c66745c19042411442588652a4513de20c85cf0c2e25544588a9c85d3330c9a982e88237046c29842e98c361ee41438419169618149be8107004658e465585451e9d00b601e8bb7007a0a1c1e78ba717764d54011861b0f7213bc20881390c3610e47ad886510da212445386250a8a13948b785df298645247a08705020e05340a782e722820ba47148dbd10560a6c01687e31101113627b844d197e248c30b8ce92b964ea227bcbb7089b00e4011444989ca58e424285fd293611221e7c0fd00120cba16ec8110a0613dc0f283cf10b90a1e617803d050e2b1c16e80b1171a4c342e886171282188445f881128a22cc462a8c3b29e60f1cb1a82bb069a316216ed503089a2b1c5c6861f05ba00242e085a303260c5433b868b14b519de460880714b621545e042dd85ba2b1a30fc61f0012168ca1385c10c2a25040b28621117a22fc82288a1171a4ba461d89410dd21d8c33b46e9a0d2315230fc61f158d1b9e0c985d10fa5187e2e88421171a185c30881d508022504a288621187622f446083411156201c27386370c36187c0c985d114b621541da842118aa2f048dd87790bfa24449218161049e06ca31bc1d509a252942bf908a8aef35b4b044287807a0a1a226c0b1158d0a1e6208ac7171a185c42c8c5484fb15dc7ad403d850e09f401e885b188100f613e8c2f089a00f413e86368d1718942a58b2f2596315a31bcac70162100430d86370c3e0d5416e8b310c0a4b2c45f88c11142201c62a86e929de50d43b188d3187518de00495e505bb296c62e8bfb05ba2cc2226c27d050e310201ed50304fa0a1c01e8c2a84fb4c2413e42c381a60344600427d84fa299413e8acf089a09f416185a3085a18dc34586e718fe152c448831517911b9ea8186368d174b2c59d4637889a09f414382c30b4616f430d8b332596462c4608187100e21545e1831918d2152c34542c3959e410c161444d84fa299413e8acf089a09f431b8c0718fe0b7459d4637889a0a1c13e842d2a062ffc59985d10dce318a226c27d159e09f4161835504fa0a1c63542dd8a961f2a13ed309089a09f431b89610012168c16e88e311a605943b188f885bb168c31b82dc92c3415c095842d29a6534411b9215057e11fa31bc637080225842169571016118de2d185bd20ae04ac216831529a6462c00482ab007a100430d80b109de084c4b283b50462238c0d186490fba1764a4690eb1aea54046d98ef10c6e3caa4b2d18b20ae186ca9d86ad000e17640dc8445034925866cb85a3035e22fc450896111c6234c0b28763268e2a1a4b0c5a31b2e06bc45e88ab0b7a18545378a870ab6163a47cc6151246173c31088bf114241a457b42dd87d62b54a1088bd11561df457b91bb030e080c08382dd0b230c5455a437587760dd22c7c1950efa163a13ec44d0b22288c8c5827d030e295451885d107fe54dc5434591889a00f482b827d020e164455f8a9d12922c022c8c44d007a415c13e81070b22462c0c39057020e10b42e889610a96515c47c88c11842201c70e49618ba230a43738cee9293152c47c459196ca152c2e8859116461dee1dd8f1684fb415c095842d29a610042859571046e25241da827c8bcb1794576444d8ef611321edc59f089d0b76429884925aa0b741ed4949883e10040ce850f29a604ac11b847f2b921554a42450babca142a4a2d31b06591b9e1ff86e72a6d250e2a5960726b90aa623c9210850f4c241544091a66e0a1c028809129e1000e63a8003159d1bae092946c8dd32b1c0b68c548b8317042de86e88b832b0c2d98ac484fb10b4a69918b2a764bf482b840927f609f4a2540d98b8203622f6c42d24ca52942f68787035a23741db8a7285530aa43758c2e8ef7186c3bd49418c023152154c6eb05522992498c60516750aa637589310b46572c15449318dd624c4217915921f221b445382a901fa0cbc01184e90c22274a498c6eb085e186c197842d0e2a462c2279595126202c42e8921122de3c62498ca91207e2ada483c79f29bd15062a5854115d9240646c88b090b3180445846eb885e186c375877b801200f43a0c7b903491bae217844d807a0cba1f5c60115ed0b961fb8abe8553231463c427d83ae0e4415483f0825b411c9b8405998fa09f442d827d08420c9c190830f00b2053c1728963088a04b45fb405984fa0c845fb827d05ca0164272853306420c3c29890e3088a110c1f5930d1622108418d8c2717720fec14b821b083211340608151229a15fca8f8d671ad20fc4a328840889b09f4172844506420c6c0a98e312a3256b21f5c27d061e316a13eccc118fa4c241fa80591772104c2198867102209f467693d907d62d8a13ec05904fa1bac30881d509ca009441685fd266e113494746f3a5e61b7c0a946eb87ea2ee4209843310ce2044aac8b6287d7184495e43bd8c22113213ecc7d064a2fdc660831f0626) (ReplayFast.packedGroup 6 0x230487a8321156a18fc367c76915ed1b26a8186a981621aa456d46bb80962b3a354c02301622bf402580b1159e02c42f3868b08260fd42a0468ba61202c455243498692088233fc7a30912487233ecbb5118a2eda33dc4110a8119de30b90488cab037436f46378242054a02ec03100b9163e2df858e8c4f0ff43e2462188021f7222fc54308bd06160c280c68a17101428540bf8b6202fa30fc5cd15c5180e090932e8bcf24dc06345e5850e30b200dc34f0035037606e85e686df12641b743d784ba0f5a2e7c07b217d16e636384de8b67086c37245a186220a1a2c1c8c311821f3487a873511521e4a2bec21b0d623e3c9598fe48abf2ed41a68b148abb04842a2c4890a61150630a85bb21a5148e5c9821b16e9140e1a68cb889f7408c7fe85031c9d13de961945b0f29139e39a94950f31136e21383b2889b1c6401e434da7b2204445f85c30dfa160a152c55f29b5066e65f819b1911092e125875316f509f6537834d26b2302a121c0011d7e162479c404b869e006c3b6834f0036186c9c0804b069e0c0c00d404b80960d3c3b6801a83e7108c12888dc81b3152c2a28a8080fb185438480fc8097036412180b1126e139ca1088c910de2a943ba8243016224dc06c84e7284222f48228aa525d22b541da804b081207541a088ab00460d3c00d861b164e0c2415287dd089a176444b877912d608dc97f8187277e01f48dd84db04fa2b7a025c243016224dc2739421117e204437f861b0bca2bbc495804b048602c449b84e7284222fc1a7801b061e07ca273c0b100462bf21b6c3ff28f24f32121c34f00361c241b6405d80ba097c827824288bb4374978444d868210043ad4449a952134c519426384c6284a1b6c34f0036428c1a7801b06da1124491436d8c360d3c00d836d06121ee21b6c34f003647ec391861b08560ccc200844506da13941b885d90a6614bc6a582ef0d3e1c721b6c61b06d911262e68371ac720be4a6f435189ca19fa15dd29705750ba624f9014857701441bc427d9f5e16e438641f394462a74408935d157d069635d86c100c1061646f8541143503661a78207003500d60cd8aa88037036401a827d003500b63028a9c80370a1c00d80d9005a00d401e8185154a10641da8341080215ec49185cf05764df40c381072c121b2444b8165134a23e427d876306e608ac2758112830b0614200857b0c364c34190831b126e2a942ec8923034a1f7437f84190576061c364879f28d22c020c2c2e90af607cc0c292d083e707cc31242e9917a41145529461144507ce580854b1445061622e854b16d500d601a802d00360a1c01e81f3154a106449b857b124606120f9c02d01b2006c143803d261a2a9420c857b1246173c0c2c2bb03362b5201ac02d00360a1c01e8aa5006a411445e88c515ed00d697495ef142d00862008020805b006c06c8287007a02c42de84010af600d420c8193023a178c0c2877905d2106c01686c91222257c03d81b3003e076490e83b5068210042ff85cf284e07ca174c2e900690d36651854b14dd0ba608e86010dce326a13ec3b50836541211dcecb088a3ae201ad5030af6186c2ec85bd080208ec1da803517762ed40d788bf114209f41b887dd1fb62dd213ec035035e22fc4088bb5076a0d0421080b1080215ec5be87a9162a07543088b2709ce07cc13e86a883e707cca25864b017109f60ea83410f02225ca1e85fc847716f430a8035176a148c5ce41fb974e3dec08e40d980360a1c01e80d903f607f656d8af72b9623120fdc1fd03f608ec2e7811c847716f430a841112aa2c520fec1fb06a2251a0fdd0430161036600d8287007a03640fd80d908322b6c57b86150c0216cc17290d283f710649229045117a219408e88c51ef61d3c61040d9954a00d40d788c910de569c5d3402d82ca106430a81932991006e00d9503003600b418d85a2805b00b406c84ef0dfe33cc611853f2931036601e801b005a2edc13e80d918461e8430286170c4222fc4088afd0f5233a206cc0fd261a2d7a016c02d01b2006c19382870046106430b81fb0b9a58e408381fd208a22f4b02883c83f7008c98685cf08324df415d8107030e470cb1c86550e0a0c6c30b85cf0c42230c3e681fb160219f457341fb8c2e173c31088bf1022514464d8c0b0f522d0a06cc01b050e00f4a8184210012251411d80230832173c06c85cd03f60d3415d40d989ca0024b1c80d9020e15742d8937c84770024196802309ca0754308908b0e0618dc2fe80c10492158411d85cd03f6055c45188d884771234a6f809d0e3e1c6c13c86c1047507ee20c9379057607ec51142e79776290c5be8943162903662f885f9089100b600d8287007a540c01680d906362df206ccbbb00464c3458a8aa500462ed43d4880f1022212445f80d9175a58e4a6f81070e0a45041738415047a25a45ce41758a8a3a8a016d35508422eec5528a430a961894448877b16e9006e0ba80fd005a0a1c01e801b05d22edc18f86171846104430183f710610ba60ba8cbe803705d400d8ce084fb02c457541758046006e00d8175005a0a1c20c861b112619cc388937c80cf184401280ef122d006e0ba802d050e0ba420c861700ce51b438a915b020e006c90885a104fa07f492f85ff1c4a4114432874f0b863082174c28702ea00b420c82e8879f02dc01442e9a8da)) (q (ReplayFast.packedGroup 6 0x2992091c0150012297caf78b8e823b0a7c20382ff06021a84a7d85fb0e39039e5678b9303422cea00dc01b001222d200dc015007a006c5c9801501ce047400d8acf0012186c3dc86170a7e005400e812301de1844937818318c1048e49888b0823b039c00a803d023a012c0918a3912662e42091c61701ce0054143898d023a039c30b8900823b005435d40e7802a0a1c01e80090c36006c5c78ac90ba2039c08e945118ca197462f40e7802a00243008c6281b30ef499b40b182ba0602048c77912b901f607380b08077104c45c4015807607ec00a403b802a0364058803b012254e403e40918012186c048874080fb00ec216815707ea00542e880b101b218440ea80090c3603f430a812323d6113c2ac877918aa2a1c87c893b10ca33bc45587150552162a01dc157002a02c40ba807d007619dc5db403b87ea53fc2098673007505d60ab80150162036430881d502ea1044a15886710da228445391eb0cfa1564a7f885f19d105d662c94ff1719055e00480150ba2055c0ba8ba701b202c41a7861b0ee223a432e844b077e177c7ef41758012186c32e84ba82af00540048cbf024632e206cc01502ae03640ba81af03f71744058834f01cf002430d865d077e039c2ef8f2509d21ee20d7cb5f03424c245db4157802a002430d834f0ba205d407e8157085a462c9b083db01cd055e004817501fa168c00a85d102ae186c058834f0b7624ec17b865d09d21fe20bac50b0029055e00a80b1001229e45a5890f0a8e423c2a58cab01fa13a466140d98012140c5a5402fa0ae049451140158cf60054017801500122b6c21c886d114e036456395390046179ca108afc81b3002456d801507ea19ec20880d90046179c2a08afc81b3002456d843910d243d4216861b01b203f4225844f15ee173419f40d9801207f200acaa500122b6c48f861710da229cb028af6801300240fd82e7002a1aec06c804b0012540c63f8c070a96515c461836506122f2206cc04b14c9026683b8000802b00541038008802b0b9c00a80fd02ae02642a58175001203645be9457117e2134aa68b9d08ca2ed206cc54b00121744a2b88bd1182411487a899901b247ec3bc92d719350366aa68008802b055c04c854b02ea16f431288c1100e230c00a800901b22df41b2871681b305d405886112c2214e204cc15702ea02c400481af013203f41b880d8835f055c0ba800908421744a2b88c311821f3487a830914961ac4273415782ea0024a818a8f02ae03f45dd861723f655343bc86871945055ea81827d02ae06ba13ed5031776064c2de80091182201c184885517f100560ba9503002a0bdc2a585ba802b05d405880092a060d3407e91fb0e4655343bc94df04fa372400a427d8c2e1a1c13e8b42869b05d405880090c2a423c2de8625117a41144558b1503264b6408391fb0e4613943bc84f90a6d0b9e1818008830b5534a234175aa062c040048aa51446185c2a58309156a1ac41f58af70c46170c3b4858280130614058801b00124c34173803d050e2cec058930d2a0624c430d8c7f1726047420c85d118f64df4083817f18f258e40b68c6f0bbe05d2173c1850012006c17380b1261a05fc3b88b5d02de585a173c0b1261a216c3cb855e80130614058800906aa0b9c01e801b2a060d340bf877116ba05bc3b48e99088a3aca1a6d36b102222fc292834d19dd142e847812316b90b9e004803d030a02c41aa850b146102660918a868013002414381850036540c63f8a650da62e4a004c099030a540c00480fd211e16f4058859105ce152c31288bd118241144038677211e57bc59887f1284d0b9e5b28c5d05ce2eea2c8c00901fa423c5218a5b14620b9e20c942702ca568204cc099030a540c17385910a960614058861103aa515c45f88a10c0a47ac2ac885f18a918162a5818528ae22fc45088bd208a02c430881d52bde47ac2ac885f176916460c280b1013218440ea8a430c2e47ac2ac859112422a1a2c8c8bf1142217c54342e798ba2eec5478419021a17440ab937c81330614a8185910b76152c2e89457121e0b9c45e8099166116ee5218797146116460c2950305ef30a45b28bbb151e185c37041858c0a216c302803d05ee540c00480fd0c2a16ec82181850bce248c30e88c121ea2c0457b87690c7e16422ddc6050b7600f2285c34d150d0bde302803d0096186c17b850b0bb21dc449186cf1ead0bde302803d2a062c0455f8ac7153a0bdc42d8a2285ef073c14b83fb12920bdc9ae81070bd61854407820315fa4b140d68ad48c0b540c33d8aa5158e18145808a2307d6388a33dc04b0b762b3a302d30d0a7d17165928c0c8b5f4b74a6045a180de06ca0f6d14d256a07b225dcc891972171456d444d819e16bc106c16b02de2d1a0fdc7090a7d00b601681fb041a012c29f8b93089a2cec1938c6b288624941f984ba889b012c30281a1023a1684635420d8a7e11340fdc53f0e1200b410683270a7e024433d81fb188119ee016820d0a7e0244a7f867782462ed2106c02d041a423c58a94ff2a062d2a106c6eb0a7d048e30a89210c021da49079578805b540c35d8adb005a0fd429f8aa50e2219da016c02f024608345638adb005a19ea017c02f0a7f02c40118afd01622bbc02580b1159e1b2429f45bb953a0d3457b453f8162179c354868b0c2e2c042dd853f0c3a) (q (ReplayFast.packedGroup 6 0x254c60840db9972003c655913b19850296a528c888137432c02887e4804f000c66086330006003c6558cc1224232cc65c862d004e171c15787490e861b2c4ac4027800633040078cab224232cc65c85851985007e3c1872080371754890400f814a2b6c65f8cb926122e9c0c9809b1966003c00d8b4b134a3f5469380271d7d006e001800f02ca2b6c65f80db198232e49848ba7013632cc30381930ab616c400d81390c1e4b7c00f81af0dfe11649d98573114a22540bd840902f207c407a815a82f723a44828ee4801f000c56d8cbf198232e49848ba7013632cc00d813901de2d2c00792df003e0b9c0d786ff223231ac474816f1d6103be0b68e811a3a009a04dccbf26122e9c56d80db197205ec0b28cbf26122e9c56d819301b632e42d880ef01362d2a077c003198218340ea80ef007210720bdc1930b624cdc5a5812582da026a06dc0db00cd026e04d83c72a6d009e0b686090b6e156c30c81d1004e13d40f040db800632fc56d819303ea330417b860f19722d2c2db816d1d063b044d28fd48143161c2f74067a6122e9a00dc0031982006c68c8ba68037019c0528cbf0be64c0c6208cb900362d2c20c8adb02da0282052c00309e23302050ccb9013718640c985b72991019e00191e71981013e0018cb919824b7c608800f0c1e12440338cb308e2116c02791e71985019e248800f00cd013e392853b0dc61bfc7ff401f8006330430782f70006330453c860f20e632fc00f8ba715b6064c050804f014a026c9df817911d21dc41e28ed28143000c65c801f174e186466081d105ce4cdc63588e90ee232cc0b78ea71a46028474e404f8006330453c860f20e6013c44f803901b6000c66092df00b606bc37f8d5681b7000c660860f007232cc07a8cb90c0e1024007801911fa41cc65f855b003e2e9c56d81930b62186496f81d103aa217443a88ad19124c042c680db0ef211e403d805b084e2c9c26c90bd0f5e0a34178832a81eb13842ae40db8ab64c042c78779191207cc2138b270afe1eba027c00302ca007c5d38cbf15b6064c65c8619198229e400781d10c1e05e47ea88e90ee23b6c76b8d331da60f1402780ef1966028630387ec809f369476d92af1c1e461413984ff1d9a2344767400f8006007c5d38cc10c1e003c008800d024a32fc0bd8cab01ea29e406d80a1049245e4028804f15b6257c0c988e90ee23b6c7078ed71da6369476684ff078a23441398ece81eb007c5d38125197e04e456d895f01ea31043bb810d041103d60018cc1024a32fc00f8ba719722b6c49f8c89084e257c3b780f50326004430781d50f16410410b40f58006049465f801f174e330465c8adb127e3224213819312be03cc07a876f042f32cc66181af0dfe150c76c417b82f6124409285da82f7000c91f8cc0824b000c660860f0c5a000c660812502f60b9a092c003198232e42ea8adb18d623a43b8816f000633043078e89195601440218049024a378422d90a9196504967a584ab1e65007e0018cc10c1e0cfc3ff812506c2007c0f783dd081647c492581fe803f000c6608361071a0cfc31d8017003e42e410b43618c1e508c8bc92af02560f7412d4125800632e466082070c1e003c006824911d21dc41b09423208204948f3832e86c3000c660860f001e00341248c6b0092253c56d434d86c24d241ee887102750cfe0018cc10c1e18b482b842d231627842cf852b0f5d0c1e2b4918a85ef000c3168cc0855f000c660860d252e11643078b4b1966124423784712532430c31c800d008e0bdc60880d71caa364c25b82ae85ef0c1418b82571b822f62157cffb2532393204ac3f9288501f6294927280bf36ac774803104ba3bfc347805f1e2601a473285ad1e2d01a67748dab1e2e000c083868f006234f469c849f11f621fc68291931102220c09c8141082a42d444d8e15009a02dc8bf8f1d0cc643bc11182ab052e0abc19b91290fc213bc394854c80bf1a3c24c805f2bae496202fc25d00fa399434795d5093219a402f80310faa20944398aa7012a345c111846301aa0aac0b78e1500d239ea03ec4990cd2017c018807d08c6118427782f70faa20945538095240e345c11181391c2a0aac0b7924b1cf601245e642f7893225c203ec68f2bad01a602484992b8a0a142778eb924b201f4034887285cf183c9e242a980062d8a14ec0f1278101660018058850f183422a427d8dfe32cc65c81af1956116c797425f8006309a101cf571ec207f63c78000825f000c66b40bf8aae02fc0fe812f0956400a0fec4b7229507ee5f78769179106be6618c110dc632ca0d0d3670dfd060e0018c7c80471ee40114175800633b205ac0030169055e0018c76825b000c240412380063302073c2030a1e0f74a07407d84be0dba025c003099500f60018a8c805b10449cd94608047000cab18a748037000c02d8cc0802b0a7454e400983b604da001c04b0012005401e95390005002600d8009005a00545678c7b0ba201f2004c0151726060c073801b002a002430b8413024603f42d1802322b21c44adf4123802a06842098c07159e04b49cf40e7802a0024143812301ce45640ab90f910ca4114af78b9281cf0054143812314ca05d40734123802a00245c78ac90246185c82288bd1242318a0d0c3070035060e00a800918d505d600a9043172620e463a4157802a) (ReplayFast.packedGroup 6 0x18c02a452981d214a229bd121060a0c6c98484f1018e4b7c29b4539927a447229bc165001e00ec21c8867102214dca588b15124a2d7a29bccdf1c162d72294c5f5080e037415f814d0d9619fc9144527a2320de2292d297045e16e223ecdb51e8a12ac7964365919a0d9425584931bd10d966ee849f1fed049e23e812708320d9228dc5f30c61142e28084fd1c9107be1fc876483d307bc09c850b03d22a6a285c50b07f2146c292944315e914960b68b008a372494580450ba6122eea0f7c13903ba2c040f4c3eb0a162d9430781e903de05944928bba83d3102463f8bbb03d233ba28bcc7f02de2d6a285d309151d140e2b1818089f31ed486c43618ba645ea142c409255e0b9c82b828523150d561fc95d283d316dc0f443118e16510a0f4c16f03d109661db886281df0964225830306220d5412f80b5099603bc2d9818286ab09640fc431186aa112a139c3ff102e0ae2077c30f01de092622280f5899600f2077c311060613e48a692b506aa132c221959d049209cc07a8c7f01a2381c0b880ee84934afc0fc92b30a060d8496982488a074ad48a68183055203440ba81711c0d04a60eb82ef233604a227cc0b506ab0c3c01e4323a9524dec8a842eb85d6173ca5442598612112c184832109f20d5418a83230f6a4c749b38259101a313a27cc31506122fea241c60d111e4f02004c1d7001110d6306930686ab0c8c1848c5c84b3296c59880d117f506ae74b81bd1ba506a64898bb283472ca42f48b528257347c0de8d2e81f3346c67b81bd1a4903ce6b78d3a81c3038412c885b00790386070825901e6132c0d584bb0ee2111479040f384b2132c1aa82592a06120437f84451e39038642d812b2b0e4ff407081a3080a0d5483180f303d50386202841f025603e442d825901c200f20d1c12b083e54ec28740f9a9a603e2095c41f0a1e068c0d4903b034606a43e380c704b204ac23f887722d217640dc83b5041104ae0d481a30f8e031c12c812b046e082207cc43503d503ce20f819d000e143a070c0f901c2107c0798483018e02d4104c5d90e5e12ec39542038822482c0f1419b840608240bd819b08261b6227ac6cd09c23d92274c1dd2aa9000e0018b8889cf000c5ac40c78006031a270c00317bd132e00195628977000ca8c4481800655ca23ec0031735119600187a488c7000c61c4459800623fa22ac00314d9112e0018c5a883b000c2a743eb800633d21edc00319c50e860018b40871b000c6494383800632121bfc00319410dc60018af286df000c64c436d800633c21b2c00317450d860018c04867f000c63942fd80062b3217bc00318cd0b760018ad2855f000c54c427d80062bfa139c003184909260018c1c842f000c558420980062dc2101c00317a907e60018bf6835f000c59c419b80062c7a0bdc00317cd056e0018c4a8297000c5964127800630fa07ac00316c103be0018cea81d7000c5dc40db8322104c08686d48133026410140cd9696034c65940a5878a02864ba8e7a80cf36f40de8e8c809f02dc0a59550801f000c660802700ce32fc56d8cb90b62003c17e805b0f624cfc5d38b4b21b231040b68c890322574c0e483c9275a200c429831907062f62007c0031982009c0338cbf001e3104027809f8c5211f2027c92d001f003c0668845198603bc409889d013e02840278c1101e232cc23880da809f000c0608cc1004e019c65f8cb9001e32ac0278b4b0c122b6c0b685b10f2a0a5c1b68cb30db6183430180df03b2042204fc00f195632e456d804f169605b40778813100e58545ec880f019a212c04f80e901d6013413e409f813e019c65f800f1956013c5a59309174e106418b815318224eb4083829722820dfc38280a481df2b6c0078cab009e2d2c65c816d19861abc0f087a901823044050831717b21b340478e85008636d2066c809102a32e40078cab009e2d2c56d816d0f525854608831717b102860018cc1001e32ac0278b4b0fca03d2033c067000603340778c89082e15ec0cd80a1198618640138cc10f622b6c922881f211a056c23c8715242103360778c89082e32cc56d9245103a228406640ef8006028466187731981033601385b1001e32ac65c804f0ab6116c3038517169502860078cab0d5e2b6c0c98619014256bc0fc8c41020e1c8c0d740a180062b6c2bd80ef02f62d2c0078cc1004e18a40c986190b6232ac40f8823211a03343cf871f0002049c05084790a4e4c3c2c68d2520b1028630c81d10a6245242708cb30a76182c6a480a11e71049e00180cd0e3e20843e6881d001e32ac0778cc10d5e2b6c2bd80270c52064c0fa81210a5a14ac0938ec31a9e55ba093c00301de05ec5a5879f00021c1466080270c521c9430c81d1001e32ac7c188b70cd6146c659853b0c160e8479c8f290b0e0b72066c003103e423440e8811001e32ac0778cc10d5e2b6c2bd817b1696009c31481930e4a18640fa85b1024e310420c81af024203349088cb30a76182c9e18ebf1e8a468460881b51faa06cc3668c6b076e231a066c57b08f203342c68d4f0ab2497a0d7c027001e32ac29a91c3196614ec75f91651e89049e0938861218d05ee007804f195503be0018adb001e32ac6609367262632e46598b4b01de14ec22d90cb1e51056e2d885930ef21df48aa8c8881eb32cc007847101b632ac65c845b063e))))) (q (q (q (ReplayFast.packedGroup 6 0x49d420e40e9801603740cb80ed02260a740638003080e4b7c16b815101d205340b1836b01f22c9a117cec5048e36da112c48d0912176a07cc8e71ae203e20b1c341080e0de421387c902f9044e15e822f06d21a8c05981130bf20d22093c0dd01da0a7494b80dd01da0a740058341080e049c07482bf0a4e35945934127837e08943cf82250006240c001822502a60484093814b8b3613049d2412781ba054c090800b032e08941ce8317000606fc09382452612471c076840705ae0a7406392df063614bc2fb825302c6026c2ea814a84a756dc6e3422581da101c16b83ef07ce0c5c00181bf01ba18a4005834126120c141124247837a3a1a11bcec3037a3a12116c72d0e4e3d22112c7af020a054c4b3921709b5041609089630a56136c2fe917d02c206ca076c00301ba06fc314800b06fa0c5c15582d105820b2c07684e5050e49bc3778105024e02cc089822102a633dc69a8d4f0002457c341865f276e34da076c0c705820b4418f80030636002c1a0840701ba4b7c18b8d8301da08941f88d731a7e351c68484ff03810896213800a83df07bc77c86651dd507be33486671e6506fe005840701ba18c42fa81bf05822c9a0dfc0dd26ce031c31885f5032e002c96f8003063e0c5c18d81bf19ca109c8aa90d921620e742ed8f6d1e9e1cb47b281c109a619320dfc0dd26ce18c40018f6d1e9e13f42808f371c522474260814d2451065e00580dd25be4c2418b8305032e06fc79241c197a22c6c4448be4837f0d0420384270c921a8c3c381130f3e54a449a89a51faa53520cbc19700160d04203831f0596360c1b9419781ba002c18b830501e24f04306926f0dde044c32440eda52e0de433a8d8881bb002c18f8317060a0c6c3dc8f2501ba03b41ca9213089d03b618d831f062e1ee40768059000604e427a864d1e220d5c24882c9059608bc7b28f4f1c523db48ff850108b23d02076c003063e0c5c182831b027205440a789670f7213d47a78f111c52124426484cf1e823cdc013c4ff08b1002e005831706360c7c1e194a0801703b401380c72612000c18f831706364b7c00583c30296175478b8be30a762fe20a5c00f16460fe45ba944317e5002e18d8317063e000c0768027060a4b9c0a5800b0786176c224817b85920b2c467400b8baa1b341e18a3305920b2c005414b862e000c0a5815b06360f0c18292e71466052c001831b062e03b4013830525ce0f0c0a8815b02f6133c1c5801282f728cc1c590b70025056e269926c82970c6c18b83c3060a4b9ca548317000603b418292e706360f0c0a5802705920b2c009414b824e4a5c6df40ed829609f407680dd02970c5c18d84e501e2000c9b390b32782183416082cf020a052c23484c10de6177429787a30695052e0a98121278242cc33a83c30c1a13943f280111a7617f40a5852f0aa2176a0a5d2732ba10416272814f099e011c87380ac81db0c5c18292e701e2000c18d810501d9049e266926c81db056c18b830525ce410c984831b01da065c0a540ed824e03b4091415b862e0c14973904301e24c24001831b020a049c1c183a129620dba082d36721664f041e182cb295228cc267926c804f4c2400185b10636031c013810502b60e3464092df0baa2cf46478c8b07f208920add309004e041418b830512520c6c0bd819702b505ee0019309004e041418b830512520c6c063831f25be17541e186cd02f62e7c5858baf04e252c20bdc0c703223ae49669500820b031c18b831b17a22db40bd8bcf25be2c6c0f78be4804f031c98481b5004e0f6c96f810519222cf404a8b98820b4c2418b831b018e018c0da86ec80c70f4c0c88bb0804f031c9848317060a0c6c5e88c3d19022e7c0c8823f25ce3ada001c31b004e018c0a78003218a1c14316912125be0c7c18b8305020a06fc4148271086e219c4089099018e53d466f41bfa242031c0df843910ce2044a7a843910ce2044126886b0f9a2fbc1238cee837f10e4432886b208a1f3458a8b2316ca4dc45af84f10aa62d3a082c10500c5000e03181050005037618b81f880070c6c091806302a2053c02c80dd04fa0c1400182a901db52c40ba40dd880e037495e81eb046e01cc914406380c6031c890827c80c7018c18f8317060a06fc0e080ed045a4484316891d134a094c36680bf17c654041b3824484a7438c84e911c845b0c5c18f80630d9a0c6c1828317063e07040fc81bf00c608b41b382cd048a094c909909d072a1eba166c1c101da2692116c6cd0f7213847f340ed81da070406e81bf0c6e08da0e0c19b037206fc20383170636070416482bd045a0d6c0a9865503b247841f841c180c60c7c18b81c10c6613d20e0c40700c60c7c18b831b0d9a0f0c90487b9048a0d041cb91210c5a0de448e85f51b0602fc166801317b506fe18b831b00b24b7c0df4063862e0c6c031805925be448406381bf82fe0f140dc419b8382066c0de81c31d81066e6d981bf1b45018e18d8063063e1ee42038317060a4c2424380c101e203b415f82c9033619346b08f25163a4b9a243c7b902a63c941e189190a5a24f2031c31f062e18b48908633018e13c49848539091214a40a9852d00c606d47ea8427282a06e2031c62d0c660c7c18d8529062e448429c84870a4a0c148718489018e17d42f884070a6e06e41e18341164e136c1bc82a302c6) (ReplayFast.packedGroup 6 0x61460a8cd900b62d3c42390711991061600f812f0822104c6198c4517021ec49b084bc803f091c5408247057a0adc00f83f705862b9ca21818501f90b0e12382bd003e0adc20983f7169e1c8c8e1903d020e178482442bd825e4cfc66c82b70573332415e8a80848f091c3848cc8848f13bc097933f003e0aac37f82b9169e183c3188cd90dc60c2c93682471eb90ae615b841320e2007a15bc2071759007e60a82b7040e04bc99f801f169e2eb466c8597057a332200fc207175a0adc09c8413003e03f4aad886510ce411440893e52902041ca9a8cc8803f556c09782b910ce2044a40801f053e3324306872323f6470c3bf88e106a10ae6aad8867102210f215bca81060a305214cc2b7057200c414c869c858348fc30781d5058213941a687fe858313944f087fe855f059496482de84a728a41198b36835f0b0c5264171835e0abc17e817106e106be2738253035d0af639280d519b2104ca478b4f0272031c21c886510ce41144298843248a03f4aa691fb191a1de40c8838707b20cd41e488570a0a305206accd91ede2d3c217804b0a86183c623810d2a92030406a830d182904a609482ef227a54ea153d0d901b6323214ed04504c32194aad417b8682106c2bb417392ae196496341238802235207cc26118fd03a68c5807520ad008e13e817301f20dfc09180eb02f604b40c180e9004505ee07c82108047008c1b64177909e05da0b9d50307d503e61f5950301f20fac0bd90a3001e0dfc225817310ca1d3c110c00304bd05ce0c8840f208a214c9b881f706da041c8ad87150ef205cc29a8389025e16942cd82e10ba63b7a0bdc17b01f2115405a959881f3088407c837f02f7064420b8123025a060c19b83f52856190c43285eb10a60b6c1c39039089503e61bf81910442003c1f583130896000c12f817b07ee21a4a218053100e0db4083871502e604bc1b0832503f103a63be856a81bb108486787ab0e0a1de415340a5814a03a406e80f91bcd0a1e5b381711605018e03183d3192109963b48b5c84c31da467742478d5e4cb211cc17f0ee2139c74442218f660faa10bcbf928e22faa108d30901d5058e2168162841b08cc2e280d11689080e226820d166506fe66486e31829065e63f816b0a2d058e0b1850e80bf017c78a416380464fc42cf911e82af4474318413584ba2002011c02301c206fc0cb857b0cba012c25d8771077e1c948ca87151fda04d424884851f9a1d247f486d10d1216a423d41358bbe187c7ef40c58de208440624023855204d401181bf032e0c0c18a80ef099611149b086b702fe058c17e84e902ad058e0b182dd28ba085a0b1c16b1cf504d61038197026a0bf42f282f70822080a09ac3fd040e09f40ba8123089605ac0b14023837e008c068825e8047097c11081bf0272065c11c84cb026a031c19f81011f42008c2228e14826b06fc11c872504fa05d49ca8247101e205442487f50fb604bcb1c94df020e04d4382814308964504045841503f20dfc3c383b904c1094e0b68156848f06fc09c8207065d08e613e83eb032e060c1ff816b03be2044433950326c20dfc45d81228467034c06a8b2a844306fc110823326c20dfc15483eb07fa44cc069881510221fd443383d10246067408391908467065c0c142218442540c0914221837e081c9b08463291e0aa2101d4b102ad06fe984803c832f4c24096417b8e9e097a0b1c6090405008e39293090045056e1db92f4824f1ac4b06843882273f8c7e885011c8104167718dff037a3aba078c6f701e103e6074849d1bed001648c800481e3119c8a340e9814a0374259849b1bd1037625b84b505d102962508a410972128c8074069878a25e2013d07323a5002e26686cc800703740348003018e03c4306926e800703a418d8317078a0374005930900060c1407c80a502a2053c4b38105245214d401386310f3e485c1d740a581f203a406e92df06360c5c052817f00d218e41e2830512f2513ca8040f981d2037496f831b062e02940bf80690c720f14001831f060a1b34269867112f2513ca54406981d20c6c18b83c501ba4b7c005930900060c7c18280690d9a133426986c7270e1754a1d8693018e0ebc052895f05d501a6074831b062e037496f800b2612000c1828139022601a409384d901f1049e18d831701d20374034943b018e0c14001930900164b7c08990e3078a05fc05289791b7e16744af8238814b05fc052406986360c1418b80032612002c06e92df01d2044c1e28127053a01a437790e3106a0882093c3c5018e11bc2ea817f08ee257c4bc4069a42245245398eb5078a36fc77f80691e29044e1e28151029e259c0829149004e011c2678472820b13241d88073075e02b42ce895e804f0f1409c8f131dfe3c541d28e15004e3c5a07cc17f01da0b7c73e8e851b3239fc01995d90d0a21fc4408265212639e467d912302f503b61b288cd29ae115a074c0dd25be002c9848003063e0c5c182831b055604e40cb81bf01da0a74093811301d20fbc15f8013020a38847a38ef51e5e03e424886cd046504160638013038233943148341069e04e40b186cd02b612440a991bd06a61ca420e8899216a091c3cf8104848f3cc46638ef682c7004c0e0834119ca04e43588f451de6387c79687291ebe03e423e84930f3e1c7c248814f12ce3cf49ef84da81f3)) (q (ReplayFast.packedGroup 6 0x79c42d86e30c8a30848e3859f088e308c200861926020a9458b4037842e046c166812103ce046400e86b105b623bc478884910a622ac421956121a21de438292d5061e0a5c01b8203192e008463a430f803a55843bc8055030e000c60584f91842308c30c930085b7079c00e949721a10b3610b805503ce216c08c801d00062df45d9811b2ac2108432291c7176a111c27b84011725085e001801d042e4c745954217803a046c090805503ce216c190800326265584210863316ba471c22384010ee22cec3b482cc824304641938321003a000c5de8beb042e175c98e8b2280ab00743da805482371ed400e4055803a57f4190801d00aa04640f38003177a4c4c591839326ce2faa02ac1e7003a3dcc16d86330a361ac402a814f286d015600e863313423d9426384cd2ac200747b28321249a19c4318860f0be2146c298811b281204840a6802102fe49ec02a802885b7079c1a98327064256220f3c327000630a400e811906420c9c15787b519ca434498e931917f21c145b285ff01ae0ffc16d81e7101e205442488450c26547c651821b004231fa16dccef263a2d940b680c6855f141c00e42a98436189a0d0d2330c61046600e87b504be16c41938321003a0c3c00181a118ba2fec42d8b8d0a0e558498e8c4f16621b8c30583ff05522b1c62c8c5d17821ac408c8f1d1eba30bc1da93648553436462a8c3b0eca2b1a0d0c327003a000c0d0425f8c66007211cc60d09064c1c2609148844337c42808d948423257c96e87e68403526c3c641f1a97a14d426492b882eb0abc04792ba8223121426a4059866e0e72016c02d03e1014e5dd839916c900de1ff9326803b00dc217887904020f6c01b842f003a0164001805307aa0e5a029c03708960884100842f003a03ac3a78865208a031c9b8865d06d900de0018201006e120437f8059003a003c19081f9076a0fac31087ea806f04e419382d6803b084411c820102ea000c09c82210552106414b836509021bfc12f825d001e0fdc9cf939710ca219c4348843100e4a14105803707b60dfc06580c7003a064402985eb02220b6c19e87b90f7e172c3eb902d0396024c2ef43a98d364c3a154c36504be0c2c225425f847204e416b8239056e000c100848107d608840ba841307b60dfc0fc939f10ca21ac45587cd283e1ac496d836d0e6224e41534239800608041878321064e120437f842108ca52fc7e084451f61080602c827d040200e4007827d02ea222415442018006097c0ba805906420c9c98681f907d60aa498483ff01d608e422286b10eca080478d43a58c964fd21d0c2a7073b0b7439b4397801e112c12f878505510e5616f8f1a871b1cf4898438b8c32064c82288ab25b2163408383a887130b74547438790361eb21c1c38306560d2c7a143839e560b8479443719ea23cb415c8f4486df256c316436985be0b745b943658e4a008a049c49101250d86248841c86b7124423040978922025a00fc4bf003d0d5e257801e86a71acc00f434d8962007a1a5c4ad003d0d2629e801e867f174c00f43378a92007a198c4ab003d0cae254801e810f021c00f431f896a007a18dc4a5003d0c5e251801e861b127c00f4307893a007a182c499003d0bf624b801e85ef125400f42ef8926007a175c4b9003d0ba625b801e85c312cc00f42df8d6a007a16ec6af003d0ad607080ea82f70ed40bd420387f60ad2066c0cd05ad033e10180ce800b4ce400242d7801e29e2166c34f0af908161fb86468013002410242c38f621e9a15ec60f22f2010c47e42b9894e007a15bc32b00060cc2157c5c9003d04fe6da8f45027e39b2129c07526850236046801e837306a45dd4027a236009a03ec07d091d06be0d78252815b06e406340198022006405640bf817e137c00f42a78a76007a123c6750f8108e6265803d0006097c07781f9084209f498480eb219e1c143d5877900421d741bf42018c420dfa0f0c4bb0471060e05a8182830b05ac0b68c02825f104ca9840ed8d5a5454100408f811e007a052c4dd014a007a06ec4d901da007a06dc45b003d00b60609396803f007c655812f030a036c0168b4f01ba4f6466740dd98de04bc06e81bf8a0e031a06ec1e1025e1ed419381e1004232345d68191063604bc0f083210042323418793670dfe3db40df8217188a037460941e1975a036c097802d169e2b9c5408ccf29e605b43d481e1078e504460a80c11992558486887790d3251d4669877f11b64f0206dc12f0f6a091c57380db1026201c6378ccf0042172c646802d169e2eb466781911c39091e0978185ab0e14543da84bc81b704bc3da834f005a05fc09782af1d1900b6016931d025d0356272872323f648442998133271100b6655801f830a04bc01680d50e4a007c6238cc901b64b7c60a86ff0dc64e5c06091792196004a0c2c0db025e279c06ac0d501b72d3c5738889199d0356573812f01b60b0406a843910ca41148218bad26e2305407e8a81021a1d440298705294a323206dc42f025e00b400f872501b62eb482b8307065d036e15c802c81ab007c623402d825e00b44238cd8805b3364097802d1a322eb2016c247025e0614063801f01aa0a9c07e87b1188e4dc4410884b0826043406d802d191a0f2c7d98918854f031c00f812f0f620a9c62340d5848e007c06a8ce4848f2a040c2c003025e) (q (ReplayFast.packedGroup 6 0x363c2808dd284ef005467283250626095c1eb8be5178a05bc3b48e9883d3017c00e85d5000607a4672827702a23c5c7898e1506560bbc78d8f1518361d1c1448a3484ef00742ea827683d300742ea81e904ef36ac1c98f1683d3054478b8f1309fe385204fc59d1f8d017e00e85d5006e1c9404f82b706220a341418277051e0b7402f91ab03d236ac1c9c3311e250c461c9801d0baa0c4416e801503a608dc8758d650136158c8db90ca8137026c00e42379e8a08dc186859d1e790e4e00e85d506220b740e980d90ec10c4600e85d505ba3c6c01b8725013e0adc145801d0baa0b746da42db81ba08a62468178803300740a880190579027e00e85d505ba1c9418586cd006e027c7f3821987860f1404c8630813f027c00e41e797da2c840f38b72840b303c5eb8cb716920ffc0ba41e99e2e0a347a241e7882652c20f1c01d00061834272860303c6175446580df216648643f291770451078e890801c83a73cb419881e682f3183c0bc402580060d740e9870b002a510c00e8003006e4c2400a8025064a0d741d581d30af61ec43b9876f036a0f0c2068ed5032a018c584907116ed074e012803b80b60072012c03702720b5c0e98025261200ec58a41d3804a0054001831106b9047e04781ca8077005400180250e16510c98488891769009600a8025007625b41ae403b804a047c00a8037000600ec5ff8091a8ee4dc201dc015004a53fc01b800318210096984800316fa047c9848b9306ba07a4001930900761b6c01281a8807700741ae81e9023e000c984860f006e00ec18583c516ea07b429186b11f1a398c7c5403b803a000c8ab80150b7e15ec9848b8d007643e414b939710ca21a4060884910a643d495791790ca60f7c5ce8bb5113e4b5c7ea8090823f4c2400e81d303c6472c060860f02f215ec001862d0bb60d745be9397023e2e320f1c0392612000c0dc81d3803a0b9c0b28015124a0d720a5c60d0725005601b800f002a031c00e936700020e74063801d0f3e48448e18079029a052c859401580062afc3bc80c7075600741d783f703a618340018a9d1a1e219c40888430e122b1c14b82050432078c54e8af7002a182456790db01824f04859838d22ee28943d741e382ca0b6c0f143af818e000c00e81d5266e0eac1de802523ee20b494743ab89ca00749b387490e864f040a68532873b007489080c6873349b4318405380a630a2132c26516750e5e05f864f01490e4e316801c815b02b486580be870f48fc00e4383a962307a1b8c2df10664e7a1b6c31b1b6100b6371802c8347068c59586e316a90d7601b800e8173007400181d50812183c17392af02f24c4c91f835d029a0894275853501721e8c1f8436583ce36c20e1c16d02de2c1a0c2cb5d02d605c663c816d167504c64a891d102620234047890b12ea000c0b88185064a52640cb4171811e25d4046890b054e0c940cb4131838611bc31c8471001a38dc4a8817106960d24153890b032e1edc192831312ea0f1412b8130830b0614595434b9c6e36c20e1ce3712a2070c485808d069237d20e1c17f12a2474471b846f0c720d2c0e181972a06430c3a68471001a0c94189897520fe0f1409841c3854e37d40e181bd06363b7481093df20250d8680f901127be3b621a5ce3725324744861895104420234047890b12ea0c940cb82a71e8908861108dfc85fb40ac17490208387070c1ab82eb063e3a6c8618ea485730ae48039021066237ea15cc2b920020c7c6f142b985720d5c6fa42179b6a085c6d941a1867e3d6a0cdc2f90eed02660d082fd0c1a031c319834b06c211bc8658e371f4619e40cd839f01310d860d082fd0c660c841a5c74b0d9a109c3c383b704ee42f20d0c2fd0c520d2c7a783530656053c7b291a303410d4e7a783311b790d2e17e86290c1a3cdc7a790c31c6e3d941748dbc867b3cdc7b2832b1e9d0c9e71b832187060dc217ec01d0259016602c82fd1e5a0bbc79e42fd86560c1c79342f7811a072a166c0eb03220dfa02ccf391e520bf47a2402f818e09f4306802f159e0b04a9c9319158e2b6c493886710220052017c2cd005e2afc13e8285153a031c2f68ad52612288c2838adb0dae219c408939515ed00be017827d059a17b456a80c70a0e2b6c1428a9d07f2075c1e88867102201649f880c704fa18348f582f70e3e1a3202cc321059a031c4838321059a17b456a80c704fa141c56d8285153a0fe41e8886b0f9a1fd43d88b01066e0b7439a870500b10c8616685ed15aa031c13e850715b60a1454e91a5061e1de4580894d10d243d431985b10baa0b743cc430f818e211c13e42cd84fa10b43b782cc85ef031c272827d0c1a1484a3e8af6859b09f4063879120ae031c13e860d085a075c272906f0bfa0b3409d42db8c122bda0dfc1bf04f90b3630684690ace42cc983863d12950166272853329be041c19b805926de05120c0c18108fd02860bf80a0855f05548fb92110aca0852154c0db1b590a9678a8f17061a36aa10bc34b1b59080e6d782f71b59079e7a2834d1e5104861d5870f1231046e16f8db482330e1c3d540979b4616246d74055812e1f6444d8360806f0abc08c800318360c9c01b8421003a558410b811b0242015442d864519be471c2cf844719c210041548b16823300741938037000655843bc8421042e046c1668055030e) (ReplayFast.packedGroup 6 0x17e1fa8805100e2134434930480bb15bc00f405b80f20372011c003004604b4104827c80471c94a56802280af440c0078f8280a70aec23b40258f6a1d9a006c00d004900ee30780e6807340242289022806f0cdc1a48ce4801f003c1468f16806704340754015802a3ca2018c20306ae0c5c793402d80d60192012cfff20220c146f940159b620c1479c400f8d7e1b04007801519ca0d240018a8e803b36b41868f2680330cc46db40158cde1afc00783eb0cd610d2007c6c1054e0cdc337866b000600f421a8a84801b0034177830d1bbd00367fc83311bd5000e01b800f00064c24012800d176d000e029803b005a00740298031239605440a680c1081205e430793c5007200540ea8019001a00949848037000604e42ed8c23056e05942d883f71a1e219c4348843100e07240e68187031206440198bf1193a0944b1b808106ce131c1224033830e0fdc16c8057069e00cc128963703e602041b3836b226a131c26081ef052a0bc4159919f045a017478340338786018c4df8e650dc60a62016c019001a009400185db18460074029860f00624f140b291cb02a205340bc8015003216c4006802507ee343c43488070392061c0c8802d193a093c3f4402d8616102400e80390c1e00340128c59005a3382018c00d004a31ec043805f0826005400e80530c1e00642d8800d006e000c09c816f2856219c4348843109a228440381c9039a063c01981ed0bb60f1478b8ee90062086c04987d7098620ec849946307b23efc8cf40338616097400a805f02de00642d88413285621a440381c9031e06240e6886711422134421886b010e0fdc02d800d004a04e42ed8769098620ec1ac80330cd20f6410780930fae424c3df835b09c6032c8cf87c30dc6043c62b4087801a00940018c2280b7007402d805280bf00340128ce880a7014c1ae4019803a48fc1ae8019001a009400a930900be2224587405f803200540068025082652c45af4019801a009400a8037070e2d5c00c8cb480a70054012800d16be00664448ce8801b00740069121010e017c00680192aae12143a5890d00a5021e02f800d003a053c1b7405f801a006402f825f0e960c9a02fc00d003a18cc00c8325003a003401b874b0c5a02b41e2809907850066006801d0c5a00742ff8003011e1bfc006923f0032005498484f1010e017c1ae4087810e0052047c01d001a4482043c33f05ba3f746b5902880bf1c2c0d481a31a1e219c40894f503ca308406b8cde80a70034317801c8033014c00c8015032e05fc01b800d1cf60efc0818787115d014e00683868033003400e923f006e04e416b8053003a006c006801d029600540068019067e4c2401b800319ca014c65b80d901b60edc7d18fc280a73394984800300a5006600a9309006e000c366820503ce0cfc16f8f50801b0064006805f003a175400a9309006e000c04f80390172026c15b82050786079c38583410846023c0ba8b130826021a047c01d0baa0b7c00a808f00be16c49848003176a307c687841310d621a441f880704d2047c11e818707661de41b8409b81720074006809f0072175401b80190c1a017c00a930900060c2c1db828d0516036410f870b08662194424860309ca232c06f81b12166054c04d8107019249cc9088705022652c41c1914118a5044e5959141165d03665d28c0f196e2d244288c86819333dc09582e91a4206f469840b98032017c00e800d013e00e42ea81e3002a4c2401b80030d9a08141ca81e6813f003406c801900be00742ea8015006e05fc0cb809f1cf6040c1458130813f00dc1e28e7a80330eac006c003001a006437f402b86ca03246d6832b1b690066006809f003a175401b83250e920862006c00d013e007401b802b0032183c31880b9064a1d2c16d83c48173027c00c81d5006e044c204811b07860c2c05c411b876e529459382f1056d044e00e80190c1e0754015800d013e00dc1df8103294a246c06e40c985d2074a043d4b116c90066006801900be4c2400180130182021c192830b06ba1c2c10f843110ce20441268b64810f0064006802b0026030400e85d5002a0d7421c8867102209345918b5d011e0aa2015c019001a05440094019813e017c00e85d5002a4c2401b800319ca0c9418983c3078a0264015808302a200643188cb30e9609c460d870b0862070443582df107e387c1358f5c8057007402f8ce5013e00dc19283c30baa0f1404c8399003a017c6728015013e00dc19283c5001a037411485d50382023c08d400d80be00742ea8015006e430c71b927d08e211bc00686390ec200ac67283250626095c12281c0805700742ea846f23a2027c089927d21960d3c3b086390cae11c401592991c6e430c02f8015000609dc1108eef0696023c04381bd0446209485a88d7041622cc72780c92045082e2d88361019238342ce8e4a8193082c1588b2b0192059c3dd4221803a175400a822105d20c1c11b859d1b1a140411742379b2214046f54221803a175400a8237044109de00e85d5026107a66cf83071b3504c67408e8505d23662089c01d0baa1d842378679219649f471b90c300be005401b83c5064a31fc09881131d0a0ba48a741138262432c740409f80be00742ea801503d2430c71b8fa3219611c423791d12532003431c867904ee044c1418dcd1da20c6c04f428385d2)))) (q (q (ReplayFast.packedGroup 6 0xd4769414982f205220a5d4090295078606f82348293000c0d88149022a086ca99822f0242078418c814a846b139411a92108297052c38041e18292045410d822f02264bdc1ee83e503621c54a81812102ea0f0c0f08533212e1ddc9908372806b2abc01a8a9e8243000c0bc8113047a1af4090824f036a1b0c12695030dd9093e08981e2849b044c0f180fd047a044c35e8121061e09260ca8193173908f608993fe8477194451542378e96040a117c1b12811086e089915a842f085c10d401d845a452490882171e8a0db48524015803a00520abc71502ad08b60a880572421085e10b830d05d23cf210dcf3906da3d12107c331065637fa0f4cde305d2402a0ddc90901fe04c20d6c1c31769069e001828f015d02e60b280b8830b0134028813082e305c41a7816f0309036606c81a71f8e0ba47e541a786360c347e8419b83d2066c750830d1d49066e0f4821b05d23a7a09ac135084e066c2ce91f307521eba0cdc135000608b490b85db0b3206b4a5294ad0336069c1078470833701340cd83891e8a3cf41868db48337066c3ab4135845a485c09a859d037a04d42ce822d242e0a9422283c2826b04d411681bb08e24bbc05e41bb845a08dc11781bb09ca11bca0482398a1a415a11bc22d01be03ac238846f037618f431c8789234908be09a822d2a7627ea09ac003045a4a6c02692990cb6144c8e9863d221204d48db81d7036904d68e9927d22fa0fb41f18d6527160de403d83c1026a07ec6ac422d8006433406e859d22ce44248f98d7103ca0ea40f6808f06c908ae15b82d10e99085e6da83071b5d06f61158217037a0c346ff422ba04a404c18d8df4837b0c1c10b40d99b9a372c1838dd0803b007417780d881f30374296811e81b30cc46d740198ee203e46d0400d81b20064116800c81b3006406c8deb1be60c1c6fe40d981b20ba4186901881b3408c18d9010803303640de80191be506f606c83311e8d03666aa822b045e06f405e8205009a088493380d88443081427280df24e608820decf2f0c9e08bc115848b046e4f7c86580c721863ab40de8ee0846f430c06cc0d9204508be1158ddf1bfa08b6337846f0cde11d405e422b8456377c1168df905c237ca116c22d0b3a08dc865822f018d08de11685951aaa0792116c64f1aaa0882115c2e91e8d08a62ca81e4844302f40f2804d23a618f431c88870acd07a60f48d9c84370c6c1838d9c843349f433880dc842f406c1748dec820b1a54018407d8d2200c203cc21704360d341758f2a808b020c02282e90209016608991d100f21ef4018805880f31ef4001808f006208640758d4700f213ac37c867506ca02bc1458f1680f301e403e4219a3a20864190421f92be43b210dc2171ea20d5c79642198e8a4e12023c04700e61314055400f8456003c149402389ae008a013c66f004d083e06f81db20f5027e00183328013027c004420b85820022104c6410011081621a8008804b0094004403b80760022088c111001107c60f88008840308040044203855e00220fcc2390011006e00d800883e70af400441ef92de00220f6c2c30011079e283800883cb47dc004415782ae0022013c0270011078e4d0800883c3146c00440f181e200220e9c28500110706173800883631dcc00441ab897a00220d4c645001106668398008831f0664004418989e200220c1c66d001106063f2800882f334640044175a67e00220a9d561001105469b38008829f4b24004414da63200220a5c847001105269758008827343140044131a2f20022096d183001104ae88d8008823f4344004411ba166002208ac5d50011044e3d88008821f1ed400441038c66002207ac62d001103be315800881d718a400440e78c1e002206fc60d0011036618f902881af448400440cb8aca09e2064d14905f2484205ed3c1001102c605885fc81734b8c00440b78ee206d488382631da502d631880088133002420592e2811f00dc04c8a8480974104004403da63a0022018c6cd001e1b12011c0311b663cec1828f2a80130024001803c8013008c00481bf009501dea2c87ce8067023419b81488013012c00480b503c2060a004d31d01c201dc18a803301de0b640568139016a002441087f502860304845847f122a023a004c077056a03bc20c80e1006604e407a81f7030e002203bc13901ea01dc09c8249015a10142d38daa815b04e498e812d0ee24c7425d80ad01de0ad40868e70815b02b498e81f9011609f2056d31d02720c2418a812d01c21ddcac7818128aa245408a408faa06120437f8e6f006700cc0774077a316111407782d92a06000c01e832d2086031c11d82cd01d604340c98e6501fa11ac53994a48013110c18a82b5001209f4001803d016a0754a818077022a184443891eb0a06082203bc6ff090254fc1bf4009800600f407782b5021a0c548c5844505b2110c21f950306fa06fc05a8009032603f4047846b294a093c1a387c70dfe12040d589151cdd0026001803d016a03bc15a810d0832097416c950307d6397c0fb958f0eee20840c087f5018200240a2807700f20cdc75b95971d79027e05e80b72129026e23780dc81330a9c01b8a8e8127076c0ec8028811f023c13a846a811f000c07795032475021e366800f11e90206330800f0d9901ae20b93dc80cb2a1451880d714a9018e0c8833f0395) (q (ReplayFast.packedGroup 6 0x2a1454782ab0dc601b401d86ff03a6415c3b891071fd254b4aca9439077d01b60028003151e002454286811461018603088db08ce18d202dc1d700b6032c0f093f080b71394072813b0a89002606b8003150e139406f80090bb6016c0eb917d2315016e00280030012176c547805503b60fa4040807f1a9e351c2cd848d05d20cac39691fb026e016c6818d3e80ab000c2ed84e501be0794939934901aa52dc0624009800a000c2728133085e05e48fd80090a62130408d957f04090026001800502aa05e48fd80df016a045454584e52b1e07fc90887a300aa4ec409b912b0fa2002405d81eb07e20b3c8984055800648443828107001604cc277807500da090c04b8055022617049b88a4283ff000c3bb8489225606020bcc00301be055405a8115151604cc3cf817923861304083811b040a0b44adc948b14850556017851109ca037c0aa842d272207fa0aac003040e082c09984690236081406080f70db629540018355272e289a099c1e705ad03ce06080bc80d3000c09984e501be232c0aa80f303ca49cc2b09211042a49bc23680f70b5e01a2099c4e501be232c0ea87c702664d220fdc0030d7102fe06e80bf03f635f493941fba4e633fc1a68d7883b3037c3c54121800a0482011c0232975032e0ec80ca83e7008c9b6403582c200d20f8c02306d107be011936483d7037c29041e9804648ba0e2c11529f106f6087959a8363008c5fc409f8046027a0d5c0230d99069601182b6830b000c0119226825310a4094415784ba0c8a089c00314b5033e0018073298102e60bf80cf0ee223a47444027924a0fcc05c4015842e009c00a40058226426c0898005020606ac000859b02ad05de0b695a482eb000c106823b150904d692280c6814f029c1a781710ee205fcb0b40a7869e05c43b8817f19be33bc5ae860b014e2fbc09a81771d320ee464d4135869e07aa053c08b029502961248eca80ef01dc0e24097812e05e40004097800604d40538cf701fa029427280df012e17f409cc1390136442207dc40106e9029e0a892110d22139409a813901ae13340f7866b19ee079439c922f215e06943af80fb0236037c3c587a3014e420a09cc5db01ad04d606b80c5822a0072034c1152422037434880688137192c31e816109ca14c4908807502a200d409d835f08d21cfc0f78a15023501a627281ef01ba0314018405b8006470c8a484e501be148428e926f04f60d8c67b856123d50116001950f0b41009e0c280268057000c1bd402382ea008c0018005022655a4057805b0192167c2ed40238006008c0de86f501be2212011c715000a008c11b802a804700ac0d8802322ca1d2c0224023804600ac8d681b1002900ae0de81b1013600ac09a9503018e432c48e8068813706c405f847100061ddc09c4023836218e438981e90046026c24585db072d07a600187130c7206c4a7182670eee11da011c0030d261a542978535228617dc3bb82532512008a0ded50300060ca20d8c003000a02ba0cfc0e711f9049602683ce80bb10e44358869111a201c87a85cb011a0cdc16e81cd00ba1e6a08bc1930b7e049204ac413012a209a07dc56503c9032e06f80cb23d5029e16282d4805b029c01640ef841e07a201cc4fb0a1600e2064c003008a0324081833d05223c92064c04502a238da033c0671d95011602d80c90d4a06f46de86a5069a0ba48008d7f008a08a42ed40c9819237fc0a890c306a6378a064cf4f019203bc1988f3681df054486140c9866207a40648045818e432c02240c980b6176c6c382290379016e15c805b019203bc812831f1bfd03be17582e11be9032615c805b05fa37ea02dc0ef01be430a024c04927a603ea020c06d00b50046008804103e502ae14b80d104e501fe6a18d4f060e351a023c7550259008e2ed8022805305940e0400b84ba002c01491af01be011c26080f4808f002c014807f09ca037c07a825d008e176c93e8cf924e500a600580df04ba42a40148073008202ac26480f48157000c0554029805201fc12e81b1048900a612e80df040a002c34a866b23da03d2005c25d2422002c102811703e1002e908914902a201fc12e80d7033e002c0148003019221ec7488dbe805309740a8921101ae002c001802880171cfc005402981be486412e914901ae067c03f802929c236fa014d21102a200a406f9219009a07ec8a4820304ba3a420fdc25d2292035c0cf921102a201fc06f84670432176c6df83511d21067e06f82ad048e4862014c0df2292067c36d921903b2076c102804d005201b403f825d19ee007447984671c6907c68a480df21520ab406e4181823613040c0407f84ba01fa023c003008d01fe0f890e300fe427417a91c283e34524539921081b3029408a80d883db0cfc17b41e3807a05fc567817103c507ae01e817f04ca05ac0f1c10f1d1906ce0fd89751d1106c610282d3023505e60a8879f2421052e2a180d3087650420a4c08700fa1e9a090c015020a00aa05bc00301f902860ae91d921d6012408d406580ca028411980d116a902860328233183500d62cc81b2800b0524a81811303c600140d883be800b048439e81ed0226246400283192a66052a002c7150292540c00181790242044c0ba87ad123200141ee874706520b2c115824f01fa02dc0f88dbf29d200d448a81ea806b06d43b880a103f6) (ReplayFast.packedGroup 6 0x62400b8011001209440298027011a0cfc16e80950076068c180801d00fa5294598810d02861fbc3f99045111601ac00f8b3d01b62cfa013c0bf0039005e0048a9c8023095c004808f007a039c0088199016e025c01394428023039c03a81d503ea02340088db300aa04d2008c08d01ce01d400880a904aa005c0399149012e00dc05d81bb02ca04bc1f9806d0225007616e82511e89002600481dd0092016400e85db01ae016200ec0d709ca037c465804d02420074082848d24e6038c67b8d47024a051a026c0df04a64864123811a8083037c03491c3009a033c1c6804080d301a4100405980b20774080810f012a0b7405d80d31c5102560a48f6480b302e40ee8175006e04047148059196601fc72840498012077402480a70202006c05b80bd15ee025465c40bd8c12045c56d8abf0826086a053c189016e029c02480bd0c324eb40ee81d101ba02e40ba8cb30282386a06ec0bb0c16034c0e98e1b1a16388440c84f3252a044a05cc4130466306c66f86090435029e11f813101be046c2ee84c101ad012602480df03ba07d408790cf0312040c38d80b7037e07e4099819324de08447654049818e03dc0c180b88013002402480a701ba03de0c180c7189e10640a981890ef202dca3a8cde81bb031c18180b98296186408b8113047a3152053c049001203740538cb3012e310411e86190295029e024800901ba03dc65980dd03ba034c0a080b91a8e41840c4842b0e4647ec05b80dd16f23224410906d0fea31ac053811c81ef002406e80968093002406380f701ba0234024413f85ba0b7c0d840f7818e03dc09ac08d006e36c207bc315015d037614e841301ba04d405b40dd827e037414f954d0e4610ac07b810706024c9417f40f7806e556c43587f50286023406340dd827e00dc14e817901ba061c07b810d04be02ec16e80c91cda015c04389950061037620981f7021a03720bcc1f5041a11c40ff8120827f04fc0a5c189016d04fe14e82611156104c30c93e5020e04fc8fd87230ef214d423c82330b6a337a09fc29d03b603de20980dd8466313a004c15103ce03740fa80d701ee052c02b817922920024071d14901ae04840f7813f0a320b74071822082f307fc29682168297035c2729211238605e4106818081ef1c8c8fd921123861a7c2cd89ec81cb03dc234811a81bb002c0c480b701ba2b6c08b8cb881bb18641fc822928862ad41808ac6817f0414116404189ca037c08a811b0082094c06e80bf24e60944071ccf7011a095a020c11b09ca037c46581d501c601049a440cf820a01f429a404d89ca081490c914926920134112809280ff01fc05d824b01c9002611b8008814f041c09b4049812e32e4659816d009100960ea801b00490026067811a800b0014053800880ef01dc004405d80ba0022055c0ab001101260a580088007000c02441ed83da00220a4c0050291087e001821e820b00140824019800a00620ddc003037501f6002807c815b02b4004425f8e0e0022018c005006100ce0198008806f001401b800884af00145804081800a0202100c003040107e600181f88423000c10840ed800603b212ac00329c9094e00185ae84a30cdc004413f827e0022046c08d001106be00181ae832f00140cb41a3800a068a0dcc0050371093e00191d4849b2634004424b800a1422124c24b0011090e00287bc847f0014416423d88be002211dc003071d08de0018362810f00140434235800a000c9e54233a91e0022117d521001108aea0e80088453521c004421ba07a002210cc005162d08560019412841f5204004420d80061dda105c0032a1d080e001959083ff000ca5b41ef8eae00220f5c0030d590786ac1800883b7518400441d3a1ca00220bcc003210d05560028d82828f4e7400441458006445a061c0c3001102a600180a8815f000c0574143828e0022068c0d10011042e0858008821b043400440d381a6002209ec13d001105062a180088203000c080413b8286002209bc145001104ce00286fa8263001437f4085810a0022044c0890011022e0458008825b050400440ff800603fa089c00519dd03f60028bba81cb001460740d5800a000c19640cb800a2c4a062c00500060cba05dc00519c9025e0028cc2811f00145b2406d91ca01b203fc6e3182101960fd813080a70024001808d015e36c201dc0591e8d00e60ea820b004b015406b40098006002401d80c702a600e43c38a8b007a014c2018a31150e045c5219587073e0092029c03b007a043c00180050012040437f956500ca397201cc003000a00ec01e8421021e00245428a8f00722954ab286ff0202060c5188a5b14de01940e783ff0f2a0a5c6898841258a0cb498d81e280730014001803b0306100c08790cf02a61a640048a85151e29bc18a80250072095416e83c1029224745438a5b1496036c11f8fb88073001400180090076100c08790cf02a61a642108a85151e0c540128189029a0f0441781ef025a50242fa871d256e0d1415f805300721ac4525403b80760b5a03ac5b101e901b606d8f288077000c5438003000a2a3c0048a85018e00ec209843910d61f34036808f01b60e841e6956514ca2474794406d80060024063803b087221948229371031203f201dc0031486000c00480c700762224518403b800600ec1048a54807700140018009085e))) (q (ReplayFast.packedGroup 6 0x3e003841f2b0e0674070810f02a6002c2cf80b501be013c002801103d600841cf909f001d004618a81bd001f043c07081e7026208640d78e5c801706a4003c001000e00445da800f002a004c07e80010b962c5401480011766050421c8869100e005c11781c9039a2dd40418f17076e0a345ce8195001602da00ac00100222ed44b98ba70002172c00a860701fa2e4c21c816f002e43dc433805f03921de445081872c3215d405b8559022a16aa007c0010022003c4b984ef176a004c00ac00101fa00042e58439024e005c433886910862134450880721ea1e6c4bd8b930d4e1aac0b784c310760fd41ac81cd06720cec665803f010a21cc43e87bb0fee0bcc87786dd03c1004e0008011174d003e0008011000e2c5482180010022001c58a821303820594007806f00e2004c0008011002a007c05b801b04a200747818ebf010e0e045ce4015800203f2007c00103820594008800f01fa007c05b801b002a041400e401f800200445d38b9d0872202ca1a400f8812084c0ea801300f6031404f82e305f60edc0074013818a096404f40118026004200bc251011a00740d38db08027005c009801f0a2207b200fc8071d25004e00980df01ca09ba009c0070412005c0478b5d0026062402e4017800e08245a54013816e075c00b842508a6007c3b881550682004c0ad81848027061c2df820902ca08ec476942d000e004c5a2401f88a6061c21294d30b7e082400f8407068200941db839b0462478c203800702ca08ec1278367039208d4403824303d221a41228439163100961a088f708b9007e104817f000e09945aa8e89032e05043ac40178412462c07481b702be009400f905d0ee2005a012c209231654ec86e80e9036e10b407680250ee20a2c4634025802e101c11388ea802f001c00b401fa31654ec216801f0102176c2388078803f08248c580e9036e057c0b0953b21ba10b40eb81a5058e007c3b88dc52232231c8d282390af203ac6ed401f800e478c00bc265077e3c82008c2070189002e08a955680130a041014007802210e44338811041e222466f8001000e00444448bb503ae007c21c886921ea219c408886510a600240ee83a7003607940058c55016e02845f784110b7e005c0b8840702b6089c0b98c9a802f0fe4a98812d03bd001e0008007002222245da843910d243d440388671022219442983f900120aac0ee80250ef2005c87b87990d621aac4f98bef005a01dc0e481df010a022406180331dde43bc41287bb0316063464d8787016d00ce113817f04fe3a52016cbef13e61d8c1fc82ab03ba073c0b2816b02d2059c0b8815b044e0c0464d8eef23c6315418e82230ed60cd41c288250f3a1f7c120829b0f75005e008843910ce2044107888919be16fc05b85b1003e004421c886b0fea0024081856d01e2030400b40258002001c0088889176a10e443587cd27e21c1439a81fd0002001c008843910d61f344448bb527e21c1439a86ab0d621ccc36d8869100e1fd400481dd004a061cb0f81cb039202140448167005a03cc09b89f302e22fbc11383011dde3154111810b0ff900b6008843910ce2044107888919bd009600080111112462c5da401f8002001c0088889003a01f404393f117690046008818900022e9c216801103ae002400381dd003e0a8c65c816d004a050465981e501ca016c31e863900c1009600082a1174e3a0412d82bf01ca033470d401f816e32e400085bf174e075c004857118d602cc644821d032a1df41e38176802300045d38007085a020400e40098012004400f813103ba04040688cb300fe388200fc01100124eb465c85cb02da53cc409889d000218245d381d701be54e40848c410db602aa008cc1100134eb421c888910ce21ac40887f503a600240688cdf0022005e00380330b7e006c05b40118002001c4448bb503ae4eb421c88671022074c66f80090456178c2f0886b0fea034401988651156004408a80b720ae462c083818702761634041847902720792008c889275a10e4433881103a6035c66f400991123082003c0971112044a000c1f50022002407381d5002e007c0128193012200b407a8001006e079401a9109091201bc04d40018e06039c272938f032616fc2bd81d503ea059400381e5016215640ae931f04260e2c00084891006160475e40079faa001c2449148805b00942bd81f5005a00e404c8064807302440c98037829e07043b888e91d8d00b601281930b7e15ec07381f502ca00dc01c802d0106010c0e38803208a4b6408380f51d7e132409e85311c1213b407f402d83ea00942bd80370072064c6d180ad005900e64af81fb02b2067a01bc025007a102c2bd81d503ea00b40da895f225a2c9c15f804a805b02440c98ebf028232ca012c0e70049009e0738198803f005c00480e7003e00960cc80b6803f1864004801f018e00940138107021a470c3918ac6804f0b948244025801200f456d401f83aa031c01e81e503ea509c012815d016e076430c8adb049a2b1a00bc009002e00e40634017802209440fa808d002e15ec0c98db1043e3afa00bc011003a06ac12e8251003e005c0468837005a064420b8063021a549200fc1051e71005e01886971e0500260088009002e007c0fa80b7032602440138b4b021e00147a78ecb028206d40108b36804f037c0a68b4a803f) (q (ReplayFast.packedGroup 5 0x58c6f880571be90036003810f001a000c0048066801b0004005800f036a04540468009000e003418a801a801b002c003800f036a0454001814f00120104000813103720032007c01d000e003c20d94d30006053c00a801706060c5400f844502a2004a00fc00902ae007a00bc00f003a005c0038003029e05c473d401f8ee2001c001814f0365005e003841b29a64d84ac3819d03ae0ee42208391238a035200ac01d001e001c001814f002a0c5416482cb1d6a147c009c005002500560038003029e067410a913f000e000c0a780170236005200ec007001e4d84ac3819d03ae000c20083b502460d04268812904620e94a25400f80022ed40038003029e0024007801d003e0ee401080cb160e2c0c3588769011636840f98d9e8043000400e85cb000600247418d99011a022c08a8b670ae22dba00fc001176a00740018e7a803b00040038003029e070a007c0070836000c00484012c160ed40918341172a225c1d6891104da003ca27808b19fa0bb2007c0010682001c20080030aaa225c488826d16e9000e003810f000605fc004800f000d000e00480070006003e0568dbc8007003c00180b7000e0ed44d290b92b0e0292001c151000e1004a75800f000626947ea801d060605ec05280b6803b08ec003840129d60072001c007080253ac18a800302a200760008249037204c4721401b835607c46da400f8036003c938808d00122e5401880ef1be9006e00781a1000e100400d94eb003a021c0188697122224bc064401d936e167c064401b800e003c0468009077606ac09f8dfe801f002400788ed031d003e004801f00a2063a004c01d001e009c00d8009003a003c05190dd003f47640e24009803a003c08a801b013a001c00f8029077600241bb400f8002003c00e801b013a028c0498007003e008401289731d120004003800f003e006c00e809d0146024c0108025007a06b2012c40101f60eec1f083e5021e0462010c007003600f400e809d003e00840bf950908020d0c00483728043006c00383bb007a05fa00dc001000e003c00f8bb50042053c00d8025008a00cc015802d12e6043c0008eb320621ac4143402d804200940078045003e02dc01680068067007c05b8007001e00a4016d60b021e0292014c001000e053c0078bb50b96007c4b981c31d55009600e8115001500861058007008600f40be401f803e007401096250eaa56340884021800e007c02387710042582493b811e8043001c00f87710802011c3aa800f07464efc1cf944a803f054c003401d815e0a3c00e801b8002003c07e4017800e046c0024015800e03840988219035e3882009c1e3000d) (ReplayFast.packedGroup 3 0x8003005d00060008aa50007003c0038003029e002c006819d2b0e004c08a953b000a079c0a240058012002c0098115000e003420f800f0006053c00a80df01d600140a980112812008a004c007001a067400480f9000e0034ac3800f0016004c08a953b002a04aca048152802b053400340138016176c0468007001a561c00580030012167400980150032005c0cd40158026001c006958700161674001814f0012065c00b8015027e0eec06c4017800e000c0d5803107762e54a9e4015811a00246da4013800e0034ac3800b0b3a023400482dd04a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36176 : (runProg 6 (evenMask 217) (s36176,get4 s36176 0) p36176).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 53] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [12] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6283 := (m.poolC false [10, 57] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h28 h60 h62 h64 h76 h80 h88 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s36176 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3427,(R (R Z7747 u64 64) u104 104),(R u1 Z3 1)⟩,⟨(R Z771 u80 80),(R (R Z4687 u62 62) u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1527 93),Z5434,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2330 45),(R (R Z6886 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z139,Z3644,Z139,Z139⟩,⟨(R u88 Z1027 88),(R (R Z4866 u62 62) u126 126),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1789,Z5654,Z1789,Z1789⟩,⟨(R u49 Z2576 49),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z297,Z3861,Z297,Z297⟩,⟨(R u88 Z1228 88),(R (R (R Z5052 u62 62) u76 76) u126 126),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1940,Z6002,Z1940,Z1940⟩,⟨(R Z2785 u126 126),(R (R Z7414 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4248 u62 62) u126 126),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1380,Z5225,Z1380,Z1380⟩,⟨Z2197,Z6630,Z2197,Z2197⟩,⟨(R u127 Z3038 127),Z7494,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3464,(R (R Z7802 u64 64) u104 104),(R u65 Z29 65)⟩,⟨Z906,(R Z4747 u76 76),Z906,Z906⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R (R Z5492 u62 62) u106 106) u126 126),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6941 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z180,Z3708,Z180,Z180⟩,⟨(R u93 Z1076 93),(R Z4923 u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1826,(R (R Z5700 u62 62) u126 126),Z1826,Z1826⟩,⟨(R u113 Z2616 113),Z7259,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u103 Z333 103),(R Z4054 u76 76),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u88 Z1244 88),Z5084,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨(R Z1974 u104 104),Z6210,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u127 Z2831 127),(R (R (R Z7441 u16 16) u28 28) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z538,Z4346,Z538,Z538⟩,⟨Z1401,Z5262,Z1401,Z1401⟩,⟨Z2229,Z6761,Z2229,Z2229⟩,⟨(R u127 Z3244 127),(R Z7538 u64 64),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3527,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z953,Z4778,Z953,Z953⟩,⟨(R u88 Z1643 88),(R (R Z5540 u62 62) u126 126),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2510 113),(R Z6986 u28 28),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z247,Z3760,Z247,Z247⟩,⟨(R u88 Z1125 88),(R Z4968 u76 76),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1846,(R (R Z5745 u62 62) u126 126),Z1846,Z1846⟩,⟨Z2670,(R (R Z7300 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨Z366,Z4126,Z366,Z366⟩,⟨(R u93 Z1281 93),Z5133,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2045,(R (R Z6311 u16 16) u80 80),Z2045,Z2045⟩,⟨(R u88 Z2873 88),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z574,(R (R Z4506 u62 62) u126 126),Z574,Z574⟩,⟨(R (R Z1463 u76 76) u124 124),(R (R Z5338 u62 62) u126 126),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨Z2253,Z6799,Z2253,Z2253⟩,⟨Z3320,(R Z7626 u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3594,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z993,Z4829,Z993,Z993⟩,⟨Z1735,(R (R Z5596 u62 62) u126 126),Z1735,Z1735⟩,⟨(R u49 Z2528 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z281,Z3816,Z281,Z281⟩,⟨Z1167,(R Z5015 u76 76),Z1167,Z1167⟩,⟨Z1871,(R (R Z5805 u62 62) u126 126),Z1871,Z1871⟩,⟨Z2747,Z7383,Z2747,Z2747⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4182 u62 62) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1344,Z5183,Z1344,Z1344⟩,⟨(R u109 Z2121 109),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2942 u125 125),(R (R Z7476 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R Z693 u16 16),Z4600,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1486 93),Z5378,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2297 45),Z6845,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3366,(R (R Z7717 u28 28) u64 64),Z3366,Z3366⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3436,Z7754,(R u1 Z12 1)⟩,⟨Z830,(R (R Z4704 u62 62) u126 126),Z830,Z830⟩,⟨(R u93 Z1532 93),Z5443,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2336 45),(R (R Z6917 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z152,Z3651,Z152,Z152⟩,⟨Z1031,Z4889,Z1031,Z1031⟩,⟨(R u103 Z1798 103),(R (R Z5661 u62 62) u126 126),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2587 49),(R (R Z7199 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z302,Z3875,Z302,Z302⟩,⟨(R u88 Z1232 88),Z5061,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1947,(R (R Z6042 u16 16) u80 80),Z1947,Z1947⟩,⟨Z2794,(R (R Z7418 u16 16) u80 80),Z2794,Z2794⟩⟩,⟨⟨Z513,Z4275,Z513,Z513⟩,⟨(R Z1384 u28 28),Z5230,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2209,Z6690,Z2209,Z2209⟩,⟨(R Z3049 u124 124),(R Z7515 u28 28),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3491,Z7818,(R u65 Z34 65)⟩,⟨Z923,Z4755,Z923,Z923⟩,⟨(R u93 Z1593 93),(R (R Z5504 u62 62) u126 126),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2473,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2473,Z2473⟩⟩,⟨⟨(R Z189 u76 76),Z3715,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1091,(R Z4940 u76 76),Z1091,Z1091⟩,⟨Z1830,Z5711,Z1830,Z1830⟩,⟨(R u60 Z2637 60),(R (R Z7271 u64 64) u104 104),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z340,(R Z4083 u76 76),Z340,Z340⟩,⟨(R u88 Z1248 88),Z5098,(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨(R u103 Z2016 103),Z6237,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2843,(R (R (R Z7445 u16 16) u80 80) u104 104),Z2843,Z2843⟩⟩,⟨⟨Z555,(R (R Z4363 u62 62) u126 126),Z555,Z555⟩,⟨Z1407,Z5271,Z1407,Z1407⟩,⟨(R Z2237 u111 111),(R (R Z6780 u16 16) u80 80),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7560 u64 64),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3536,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z960,Z4793,Z960,Z960⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5552 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2514 113),Z6995,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z256,Z3764,Z256,Z256⟩,⟨(R u88 Z1133 88),(R Z4980 u76 76),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1853,(R (R Z5759 u62 62) u126 126),Z1853,Z1853⟩,⟨Z2677,(R (R Z7305 u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4147,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1293 93),Z5144,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2049,(R (R (R Z6319 u16 16) u80 80) u104 104),Z2049,Z2049⟩,⟨(R u88 Z2881 88),(R (R (R Z7464 u16 16) u80 80) u104 104),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z4547 u62 62) u126 126),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u29 Z1469 29),(R (R Z5350 u62 62) u126 126),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2257,(R Z6817 u64 64),Z2257,Z2257⟩,⟨Z3328,(R Z7698 u28 28),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3616,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1014 u24 24) u28 28),Z4840,(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1751,Z5604,Z1751,Z1751⟩,⟨(R u49 Z2532 49),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z285,Z3823,Z285,Z285⟩,⟨(R Z1172 u24 24),(R (R Z5022 u76 76) u106 106),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z1906 109),(R (R (R Z5841 u62 62) u106 106) u126 126),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2757,(R (R (R Z7400 u16 16) u28 28) u80 80),Z2757,Z2757⟩⟩,⟨⟨Z470,Z4194,Z470,Z470⟩,⟨Z1348,Z5197,Z1348,Z1348⟩,⟨Z2150,(R Z6359 u28 28),Z2150,Z2150⟩,⟨(R u60 Z2962 60),(R (R Z7480 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z714,(R (R Z4614 u62 62) u126 126),Z714,Z714⟩,⟨(R u93 Z1491 93),Z5386,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2303 45),Z6850,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3382,(R Z7724 u28 28),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3452,(R Z7771 u104 104),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4733 u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1555 29),(R (R Z5462 u62 62) u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2364 109),(R (R Z6932 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z163,Z3672,Z163,Z163⟩,⟨Z1035,(R Z4908 u76 76),Z1035,Z1035⟩,⟨Z1818,Z5674,Z1818,Z1818⟩,⟨(R u113 Z2602 113),Z7208,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z317,Z4016,Z317,Z317⟩,⟨(R u88 Z1236 88),Z5068,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1956,Z6078,Z1956,Z1956⟩,⟨(R u103 Z2816 103),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z518,(R (R Z4306 u62 62) u126 126),Z518,Z518⟩,⟨Z1389,Z5243,Z1389,Z1389⟩,⟨Z2213,Z6722,Z2213,Z2213⟩,⟨(R u60 Z3066 60),(R (R Z7521 u28 28) u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3498,(R Z7841 u64 64),(R u1 Z38 1)⟩,⟨Z929,(R (R Z4766 u62 62) u126 126),Z929,Z929⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z5521,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u111 111),Z6950,(R (R (R Z2485 u80 80) u104 104) u111 111),(R (R (R Z2485 u80 80) u104 104) u111 111)⟩⟩,⟨⟨(R Z193 u76 76),Z3724,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1114,(R Z4947 u76 76),Z1114,Z1114⟩,⟨Z1834,Z5721,Z1834,Z1834⟩,⟨(R u60 Z2646 60),Z7284,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4100 u76 76),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u88 Z1252 88),(R (R Z5113 u62 62) u126 126),(R u88 Z1252 88),(R u88 Z1252 88)⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),Z6270,(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z7449 u16 16) u80 80),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R Z559 u76 76),Z4398,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1411,Z5279,Z1411,Z1411⟩,⟨Z2242,(R (R (R Z6785 u16 16) u80 80) u104 104),Z2242,Z2242⟩,⟨(R u127 Z3298 127),(R Z7583 u28 28),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3570,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z979,Z4802,Z979,Z979⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5566 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2518 113),(R Z7011 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z261,Z3773,Z261,Z261⟩,⟨(R u88 Z1137 88),(R Z4991 u76 76),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1860,Z5775,Z1860,Z1860⟩,⟨(R u49 Z2682 49),(R (R Z7345 u28 28) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u88 Z391 88),Z4155,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1315,(R Z5158 u106 106),Z1315,Z1315⟩,⟨(R Z2053 u39 39),(R (R Z6327 u16 16) u80 80),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u49 Z2902 49),(R (R Z7468 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4567,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1473 29),Z5364,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 Z2261 60),(R Z6833 u28 28),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3339,(R (R Z7706 u28 28) u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1019,(R Z4852 u106 106),Z1019,Z1019⟩,⟨(R Z1760 u106 106),(R Z5618 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2552 113),(R (R Z7079 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z289,Z3827,Z289,Z289⟩,⟨(R u88 Z1178 88),(R (R Z5036 u76 76) u106 106),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1925,(R (R Z5855 u62 62) u126 126),Z1925,Z1925⟩,⟨Z2772,(R (R Z7404 u16 16) u80 80),Z2772,Z2772⟩⟩,⟨⟨Z478,Z4215,Z478,Z478⟩,⟨Z1354,Z5203,Z1354,Z1354⟩,⟨Z2157,Z6426,Z2157,Z2157⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R Z7484 u16 16) u80 80),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4660 u106 106),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5404,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2314 109),(R Z6857 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3393,(R (R Z7732 u28 28) u64 64),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3458,Z7782,(R u65 Z25 65)⟩,⟨Z883,(R Z4740 u76 76),Z883,Z883⟩,⟨(R u29 Z1567 29),Z5476,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2395 45),(R (R Z6937 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z167,Z3690,Z167,Z167⟩,⟨(R u29 Z1050 29),(R Z4916 u76 76),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1822,(R Z5688 u106 106),Z1822,Z1822⟩,⟨(R u113 Z2612 113),(R Z7245 u28 28),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z328,(R (R Z4044 u62 62) u126 126),Z328,Z328⟩,⟨(R u88 Z1240 88),Z5077,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z1969,Z6146,Z1969,Z1969⟩,⟨(R u103 Z2823 103),(R (R (R Z7437 u16 16) u28 28) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z529,Z4318,Z529,Z529⟩,⟨Z1393,Z5249,Z1393,Z1393⟩,⟨Z2219,(R (R Z6749 u16 16) u80 80),Z2219,Z2219⟩,⟨(R (R u60 (R Z3077 u28 28) 60) u64 64),Z7527,(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3506,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z933,Z4771,Z933,Z933⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z5527,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2506 113),Z6955,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3741,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1119 u24 24),(R (R Z4959 u76 76) u106 106),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1838,(R (R (R Z5736 u62 62) u106 106) u126 126),Z1838,Z1838⟩,⟨Z2660,(R (R (R Z7296 u16 16) u28 28) u80 80),Z2660,Z2660⟩⟩,⟨⟨Z353,(R (R (R Z4115 u62 62) u76 76) u126 126),Z353,Z353⟩,⟨(R u29 Z1260 29),Z5122,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2041,(R (R (R Z6305 u16 16) u28 28) u80 80),Z2041,Z2041⟩,⟨Z2867,(R (R (R Z7453 u16 16) u80 80) u104 104),Z2867,Z2867⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4462 u62 62) u126 126),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1444,(R (R Z5305 u62 62) u126 126),Z1444,Z1444⟩,⟨Z2247,(R (R Z6790 u16 16) u80 80),Z2247,Z2247⟩,⟨(R (R Z3316 u124 124) u126 126),Z7591,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3577,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z986,Z4817,Z986,Z986⟩,⟨Z1712,(R (R Z5575 u62 62) u126 126),Z1712,Z1712⟩,⟨(R u49 Z2523 49),Z7022,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z270,Z3799,Z270,Z270⟩,⟨Z1148,(R Z5007 u76 76),Z1148,Z1148⟩,⟨(R Z1867 u104 104),(R (R Z5784 u62 62) u126 126),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2731 u125 125),(R Z7372 u104 104),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u65 Z434 65),Z4168,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1333 u28 28),(R Z5173 u106 106),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2083,(R (R Z6338 u16 16) u80 80),Z2083,Z2083⟩,⟨(R u113 Z2928 113),(R (R Z7472 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4584 u62 62) u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1477 29),(R (R Z5371 u62 62) u126 126),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z6840 u104 104),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨Z3353,(R (R (R Z7711 u28 28) u64 64) u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3637,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1023,(R (R Z4857 u62 62) u126 126),Z1023,Z1023⟩,⟨Z1765,(R (R (R Z5636 u62 62) u106 106) u126 126),Z1765,Z1765⟩,⟨(R u113 Z2556 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z293,Z3835,Z293,Z293⟩,⟨(R u88 Z1184 88),(R Z5042 u76 76),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1931,Z5974,Z1931,Z1931⟩,⟨(R Z2781 u126 126),(R (R Z7408 u16 16) u80 80),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z491,Z4240,Z491,Z491⟩,⟨Z1358,Z5211,Z1358,Z1358⟩,⟨Z2162,(R Z6538 u104 104),Z2162,Z2162⟩,⟨Z2999,(R (R (R Z7488 u16 16) u64 64) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4668 u62 62) u106 106) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1503 29),(R (R Z5413 u62 62) u126 126),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2324 109),Z6864,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3399,Z7736,Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3432,Z7748,(R u1 Z4 1)⟩,⟨(R (R Z772 u80 80) u111 111),(R (R Z4701 u62 62) u126 126),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u93 Z1528 93),(R Z5436 u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2331 45),(R (R Z6902 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z141,Z3645,Z141,Z141⟩,⟨(R u88 Z1028 88),Z4872,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R Z1791 u39 39),Z5657,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2577 49),(R (R Z7195 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z298,Z3864,Z298,Z298⟩,⟨(R u88 Z1229 88),Z5057,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1943,Z6006,Z1943,Z1943⟩,⟨(R Z2786 u126 126),(R (R (R Z7415 u16 16) u80 80) u104 104),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R Z510 u106 106),Z4254,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R Z1381 u28 28),Z5226,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2198,Z6638,Z2198,Z2198⟩,⟨(R u127 Z3042 127),Z7495,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3467,(R Z7803 u104 104),(R u65 Z30 65)⟩,⟨Z907,(R (R (R Z4749 u62 62) u76 76) u126 126),Z907,Z907⟩,⟨(R u93 Z1590 93),(R (R Z5497 u62 62) u126 126),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6942 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z183,Z3710,Z183,Z183⟩,⟨(R u93 Z1077 93),(R Z4926 u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1827,(R (R Z5703 u62 62) u126 126),Z1827,Z1827⟩,⟨(R u113 Z2617 113),(R Z7265 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z334,(R Z4058 u76 76),Z334,Z334⟩,⟨(R u88 Z1245 88),(R (R Z5086 u62 62) u126 126),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z1975,Z6223,Z1975,Z1975⟩,⟨(R u127 (R u103 Z2833 103) 127),(R (R (R Z7442 u16 16) u28 28) u80 80),(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨Z550,Z4350,Z550,Z550⟩,⟨Z1402,Z5263,Z1402,Z1402⟩,⟨Z2231,(R (R Z6764 u16 16) u80 80),Z2231,Z2231⟩,⟨(R u127 Z3246 127),Z7546,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3528,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z957,(R (R Z4782 u62 62) u126 126),Z957,Z957⟩,⟨(R u88 Z1647 88),Z5542,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2511 113),(R Z6987 u28 28),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z249,Z3761,Z249,Z249⟩,⟨Z1127,(R (R Z4972 u76 76) u106 106),Z1127,Z1127⟩,⟨Z1847,(R (R Z5748 u62 62) u126 126),Z1847,Z1847⟩,⟨Z2673,(R (R Z7301 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4134,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1286 93),(R (R Z5136 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2046,(R (R Z6314 u16 16) u80 80),Z2046,Z2046⟩,⟨(R u88 Z2875 88),(R (R (R Z7461 u16 16) u80 80) u104 104),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z580,Z4518,Z580,Z580⟩,⟨(R (R Z1464 u76 76) u124 124),Z5341,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u60 Z2254 60),(R Z6805 u64 64),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3321,(R Z7690 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3613,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z999,(R Z4831 u106 106),Z999,Z999⟩,⟨Z1736,(R Z5601 u106 106),Z1736,Z1736⟩,⟨(R u49 Z2529 49),(R (R Z7069 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z282,Z3818,Z282,Z282⟩,⟨(R Z1169 u24 24),(R Z5016 u76 76),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u45 Z1880 45),(R (R Z5809 u62 62) u126 126),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2750,(R Z7387 u64 64),Z2750,Z2750⟩⟩,⟨⟨Z455,(R (R Z4183 u62 62) u126 126),Z455,Z455⟩,⟨Z1345,(R (R Z5185 u62 62) u126 126),Z1345,Z1345⟩,⟨(R u109 Z2122 109),(R (R (R Z6347 u16 16) u64 64) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2946,(R (R Z7477 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R Z694 u16 16),Z4602,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1487 93),(R (R Z5380 u62 62) u126 126),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2298 45),(R Z6847 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3373,(R Z7718 u28 28),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3437,(R Z7758 u64 64),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4714 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1534 93),(R (R Z5452 u62 62) u126 126),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2338 45),Z6918,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z158,Z3654,Z158,Z158⟩,⟨(R u88 Z1032 88),(R (R Z4892 u62 62) u126 126),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u103 Z1808 103),Z5663,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2588 49),(R (R Z7200 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z303,Z3881,Z303,Z303⟩,⟨(R u88 Z1233 88),Z5064,(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨Z1948,(R (R Z6043 u16 16) u80 80),Z1948,Z1948⟩,⟨(R (R Z2808 u39 39) u63 63),(R (R Z7419 u16 16) u80 80),(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨Z515,Z4278,Z515,Z515⟩,⟨(R Z1385 u28 28),Z5231,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2210,Z6694,Z2210,Z2210⟩,⟨(R u60 Z3054 60),(R Z7516 u28 28),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨Z35,Z3493,(R Z7822 u64 64),Z35⟩,⟨Z924,Z4757,Z924,Z924⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5510,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R (R Z2482 u104 104) u111 111),Z6946,(R (R Z2482 u104 104) u111 111),(R (R Z2482 u104 104) u111 111)⟩⟩,⟨⟨Z190,Z3716,Z190,Z190⟩,⟨Z1095,(R Z4941 u76 76),Z1095,Z1095⟩,⟨Z1831,(R (R Z5715 u62 62) u126 126),Z1831,Z1831⟩,⟨(R u60 Z2639 60),Z7275,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4086 u76 76),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u88 Z1249 88),(R (R Z5100 u62 62) u126 126),(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R u103 Z2019 103),Z6238,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2846,(R (R Z7446 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨Z556,(R (R Z4364 u62 62) u126 126),Z556,Z556⟩,⟨Z1408,Z5273,Z1408,Z1408⟩,⟨(R Z2238 u111 111),(R (R (R Z6782 u16 16) u28 28) u80 80),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),(R (R Z7580 u28 28) u104 104),(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3540,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z962,(R (R Z4797 u62 62) u126 126),Z962,Z962⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5554,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2515 113),(R Z7001 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z257,Z3765,Z257,Z257⟩,⟨(R u88 Z1134 88),(R Z4981 u76 76),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1854,(R Z5769 u106 106),Z1854,Z1854⟩,⟨(R Z2678 u124 124),(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z380,Z4151,Z380,Z380⟩,⟨(R u93 Z1299 93),(R (R Z5146 u62 62) u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2050,(R (R Z6322 u16 16) u80 80),Z2050,Z2050⟩,⟨(R u88 Z2884 88),(R (R (R Z7465 u16 16) u80 80) u104 104),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z4548 u62 62) u126 126),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u29 Z1470 29),Z5352,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u60 Z2258 60),(R Z6830 u28 28),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3333,(R Z7699 u28 28),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3617,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1015 u24 24) u28 28),(R Z4842 u106 106),(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1754,(R (R Z5606 u62 62) u126 126),Z1754,Z1754⟩,⟨(R u113 Z2549 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z286,Z3824,Z286,Z286⟩,⟨(R Z1173 u24 24),(R Z5023 u76 76),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5843 u106 106),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2763,(R (R Z7401 u16 16) u80 80),Z2763,Z2763⟩⟩,⟨⟨Z471,Z4198,Z471,Z471⟩,⟨Z1349,Z5198,Z1349,Z1349⟩,⟨Z2151,Z6378,Z2151,Z2151⟩,⟨(R Z2971 u62 62),(R (R Z7481 u16 16) u80 80),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4615 u62 62) u126 126),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1493 93),(R (R Z5388 u62 62) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2304 45),Z6851,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3384,(R (R Z7726 u28 28) u64 64),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3454,(R (R Z7775 u64 64) u104 104),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4734 u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1556 29),Z5469,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2381 u106 106) u126 126),(R (R Z6933 u16 16) u80 80),(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩⟩,⟨⟨Z164,Z3674,Z164,Z164⟩,⟨Z1039,(R Z4910 u76 76),Z1039,Z1039⟩,⟨Z1819,Z5675,Z1819,Z1819⟩,⟨(R u113 Z2603 113),Z7209,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z322 u39 39),Z4036,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u88 Z1237 88),Z5069,(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨Z1957,Z6083,Z1957,Z1957⟩,⟨(R u103 Z2819 103),(R (R (R Z7434 u16 16) u28 28) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z519,(R (R Z4307 u62 62) u126 126),Z519,Z519⟩,⟨Z1390,(R (R Z5245 u62 62) u126 126),Z1390,Z1390⟩,⟨Z2214,Z6724,Z2214,Z2214⟩,⟨(R (R u60 Z3073 60) u64 64),Z7522,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3500,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z930,Z4768,Z930,Z930⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z5522,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u111 111),Z6952,(R (R (R Z2486 u80 80) u104 104) u111 111),(R (R (R Z2486 u80 80) u104 104) u111 111)⟩⟩,⟨⟨(R u1 Z195 1),Z3733,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1116 u24 24),(R Z4948 u76 76),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1835,(R (R Z5723 u62 62) u126 126),Z1835,Z1835⟩,⟨Z2647,(R Z7291 u64 64),Z2647,Z2647⟩⟩,⟨⟨(R u103 Z345 103),(R Z4108 u76 76),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u88 Z1253 88),Z5116,(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),Z6283,(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7450 u16 16) u80 80),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z560 u76 76),Z4402,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1412,(R (R Z5283 u62 62) u126 126),Z1412,Z1412⟩,⟨Z2243,(R (R Z6786 u16 16) u80 80),Z2243,Z2243⟩,⟨(R u127 Z3299 127),(R Z7584 u28 28),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3572,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z983,Z4809,Z983,Z983⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5568 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2519 113),(R (R Z7015 u64 64) u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z262,Z3774,Z262,Z262⟩,⟨Z1140,(R Z4997 u76 76),Z1140,Z1140⟩,⟨Z1864,(R (R Z5777 u62 62) u126 126),Z1864,Z1864⟩,⟨(R u113 Z2708 113),(R Z7350 u28 28),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4156,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1327,Z5161,Z1327,Z1327⟩,⟨(R Z2054 u39 39),(R (R Z6329 u16 16) u80 80),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2916,(R (R Z7469 u16 16) u80 80),Z2916,Z2916⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4576,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1474 29),Z5367,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u60 Z2262 60),(R Z6834 u28 28),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3341,(R (R Z7707 u28 28) u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3632,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1020 88),Z4853,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1761,Z5620,Z1761,Z1761⟩,⟨(R u113 Z2553 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z290,Z3828,Z290,Z290⟩,⟨(R u88 Z1179 88),(R (R Z5037 u76 76) u106 106),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1927,(R (R Z5858 u62 62) u126 126),Z1927,Z1927⟩,⟨Z2773,(R (R Z7405 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z482,Z4218,Z482,Z482⟩,⟨Z1355,Z5204,Z1355,Z1355⟩,⟨Z2158,Z6434,Z2158,Z2158⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R (R Z7485 u16 16) u64 64) u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z722,(R (R (R Z4665 u62 62) u106 106) u126 126),Z722,Z722⟩,⟨Z1500,(R (R Z5406 u62 62) u126 126),Z1500,Z1500⟩,⟨(R u109 Z2315 109),(R Z6858 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3394,(R Z7733 u104 104),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3460,(R Z7786 u64 64),(R u65 Z26 65)⟩,⟨Z894,(R Z4742 u76 76),Z894,Z894⟩,⟨(R u93 Z1580 93),(R (R Z5479 u62 62) u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2435,(R (R (R Z6938 u16 16) u80 80) u104 104),Z2435,Z2435⟩⟩,⟨⟨Z174,Z3691,Z174,Z174⟩,⟨(R u29 Z1056 29),(R Z4917 u76 76),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1823,(R (R (R Z5691 u62 62) u106 106) u126 126),Z1823,Z1823⟩,⟨(R u113 Z2613 113),(R Z7249 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u103 Z330 103),(R Z4050 u76 76),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u88 Z1241 88),Z5079,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R Z1971 u104 104),(R (R Z6174 u16 16) u80 80),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u127 (R u103 Z2827 103) 127),(R (R (R Z7438 u16 16) u28 28) u80 80),(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨Z531,Z4322,Z531,Z531⟩,⟨Z1394,Z5253,Z1394,Z1394⟩,⟨Z2223,Z6755,Z2223,Z2223⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),Z7532,(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3508,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z934,Z4772,Z934,Z934⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R Z5530 u62 62) u126 126),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2507 113),Z6956,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3756,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1121 u24 24),(R Z4960 u76 76),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1839,Z5738,Z1839,Z1839⟩,⟨Z2664,(R (R Z7297 u16 16) u80 80),Z2664,Z2664⟩⟩,⟨⟨Z354,(R (R (R Z4116 u62 62) u76 76) u126 126),Z354,Z354⟩,⟨(R u29 Z1261 29),(R (R Z5125 u62 62) u126 126),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2042,(R (R (R Z6306 u16 16) u28 28) u80 80),Z2042,Z2042⟩,⟨Z2868,(R (R Z7454 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨Z564,(R (R Z4463 u62 62) u126 126),Z564,Z564⟩,⟨Z1450,(R (R Z5308 u62 62) u126 126),Z1450,Z1450⟩,⟨(R u60 Z2248 60),(R (R Z6791 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3317,(R (R Z7611 u64 64) u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3589,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z988,(R (R Z4824 u62 62) u126 126),Z988,Z988⟩,⟨Z1723,(R (R Z5579 u62 62) u126 126),Z1723,Z1723⟩,⟨(R u49 Z2524 49),(R Z7026 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z275,Z3800,Z275,Z275⟩,⟨Z1160,(R (R (R Z5010 u62 62) u76 76) u126 126),Z1160,Z1160⟩,⟨Z1868,(R Z5796 u106 106),Z1868,Z1868⟩,⟨Z2734,(R Z7374 u104 104),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z440 65),Z4170,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1335,(R Z5174 u106 106),Z1335,Z1335⟩,⟨(R u45 Z2084 45),(R (R Z6341 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2933 113),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4595 u106 106),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1483 29),Z5373,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z6841,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨Z3357,(R Z7712 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3639,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1024,Z4859,Z1024,Z1024⟩,⟨(R Z1786 u39 39),(R (R Z5641 u62 62) u126 126),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2557 113),(R (R (R Z7191 u16 16) u28 28) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z294,Z3847,Z294,Z294⟩,⟨Z1190,(R Z5043 u76 76),Z1190,Z1190⟩,⟨Z1935,Z5978,Z1935,Z1935⟩,⟨(R Z2782 u126 126),(R (R Z7409 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z502,(R (R Z4245 u62 62) u126 126),Z502,Z502⟩,⟨Z1359,Z5213,Z1359,Z1359⟩,⟨Z2189,Z6578,Z2189,Z2189⟩,⟨(R u60 Z3003 60),(R Z7490 u28 28),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R Z747 u16 16),Z4680,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1505 29),(R (R Z5429 u62 62) u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2326 109),(R Z6868 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3412,(R Z7741 u104 104),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3433,Z7749,(R u1 Z5 1)⟩,⟨(R (R Z773 u80 80) u111 111),(R (R Z4702 u62 62) u126 126),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u93 Z1529 93),Z5438,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2333 45),Z6903,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z146,Z3647,Z146,Z146⟩,⟨Z1029,(R (R Z4874 u62 62) u126 126),Z1029,Z1029⟩,⟨(R u103 Z1796 103),Z5658,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2578 49),(R (R Z7196 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z299,Z3866,Z299,Z299⟩,⟨(R u88 Z1230 88),Z5058,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z1945,Z6018,Z1945,Z1945⟩,⟨Z2787,(R (R Z7416 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4258,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R Z1382 u28 28),(R Z5228 u106 106),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2199,Z6666,Z2199,Z2199⟩,⟨(R u127 Z3043 127),(R Z7500 u64 64),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3488,(R (R Z7807 u64 64) u104 104),(R u65 Z31 65)⟩,⟨Z908,Z4751,Z908,Z908⟩,⟨(R u93 Z1591 93),Z5499,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6943 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z186,Z3712,Z186,Z186⟩,⟨(R u93 Z1082 93),(R (R (R Z4935 u62 62) u76 76) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1828,Z5708,Z1828,Z1828⟩,⟨Z2628,(R Z7266 u104 104),Z2628,Z2628⟩⟩,⟨⟨(R u103 Z335 103),(R Z4062 u76 76),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u88 Z1246 88),Z5091,(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨(R Z1976 u104 104),(R (R Z6234 u16 16) u80 80),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2840,(R (R (R (R Z7443 u16 16) u28 28) u64 64) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z551,Z4352,Z551,Z551⟩,⟨Z1404,Z5264,Z1404,Z1404⟩,⟨Z2235,Z6776,Z2235,Z2235⟩,⟨(R u127 Z3255 127),(R Z7551 u64 64),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3531,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z958,Z4789,Z958,Z958⟩,⟨(R u88 Z1650 88),Z5547,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2512 113),(R (R Z6991 u28 28) u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z250,Z3762,Z250,Z250⟩,⟨Z1131,(R Z4973 u76 76),Z1131,Z1131⟩,⟨Z1848,(R Z5754 u106 106),Z1848,Z1848⟩,⟨(R Z2675 u124 124),(R (R Z7302 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4142,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1287 93),Z5139,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2047,(R (R Z6315 u16 16) u80 80),Z2047,Z2047⟩,⟨Z2877,(R (R (R Z7462 u16 16) u80 80) u104 104),Z2877,Z2877⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4534,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R (R Z1465 u76 76) u124 124),Z5343,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨Z2255,(R Z6807 u28 28),Z2255,Z2255⟩,⟨Z3325,(R Z7694 u28 28),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3614,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1005,(R (R Z4836 u62 62) u126 126),Z1005,Z1005⟩,⟨Z1737,Z5602,Z1737,Z1737⟩,⟨(R u49 Z2530 49),(R (R (R Z7071 u16 16) u28 28) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z283,Z3820,Z283,Z283⟩,⟨(R Z1170 u24 24),(R Z5017 u76 76),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5812 u62 62) u126 126),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2755 u62 62),Z7389,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z459,(R (R Z4184 u62 62) u126 126),Z459,Z459⟩,⟨Z1346,(R (R Z5188 u62 62) u126 126),Z1346,Z1346⟩,⟨(R u109 Z2128 109),Z6350,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z2949 60),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R Z695 u16 16),Z4607,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1489 93),(R Z5383 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2299 45),(R Z6848 u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3375,(R Z7720 u28 28),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3439,(R Z7769 u104 104),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4715 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1553,Z5455,Z1553,Z1553⟩,⟨(R u109 Z2357 109),(R Z6924 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z159,Z3656,Z159,Z159⟩,⟨(R u88 Z1033 88),(R (R Z4896 u62 62) u126 126),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u103 Z1809 103),(R (R Z5670 u62 62) u126 126),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2589 49),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z308,Z3980,Z308,Z308⟩,⟨(R u88 Z1234 88),(R Z5066 u106 106),(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨Z1949,Z6062,Z1949,Z1949⟩,⟨(R Z2810 u39 39),(R (R Z7420 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z516,Z4294,Z516,Z516⟩,⟨Z1386,(R (R Z5233 u62 62) u126 126),Z1386,Z1386⟩,⟨Z2211,(R (R Z6716 u16 16) u80 80),Z2211,Z2211⟩,⟨(R u60 Z3055 60),(R Z7517 u28 28),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3495,(R Z7826 u64 64),(R u1 Z36 1)⟩,⟨Z926,Z4759,Z926,Z926⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5516,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u111 111),(R Z6948 u28 28),(R (R (R Z2483 u80 80) u104 104) u111 111),(R (R (R Z2483 u80 80) u104 104) u111 111)⟩⟩,⟨⟨(R Z191 u76 76),Z3718,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1102,(R Z4942 u76 76),Z1102,Z1102⟩,⟨Z1832,(R Z5718 u106 106),Z1832,Z1832⟩,⟨(R u60 Z2643 60),Z7278,(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4088 u76 76),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u88 Z1250 88),Z5110,(R u88 Z1250 88),(R u88 Z1250 88)⟩,⟨(R u103 Z2022 103),Z6239,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2852,(R (R Z7447 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z557,Z4374,Z557,Z557⟩,⟨Z1409,(R (R Z5275 u62 62) u126 126),Z1409,Z1409⟩,⟨(R Z2240 u111 111),(R (R Z6783 u16 16) u80 80),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u127 (R (R Z3261 u111 111) u125 125) 127),(R Z7581 u28 28),(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3564,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z967,Z4800,Z967,Z967⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5555,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2516 113),(R Z7009 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z259,Z3767,Z259,Z259⟩,⟨(R u88 Z1135 88),(R Z4986 u76 76),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1858,(R Z5770 u106 106),Z1858,Z1858⟩,⟨(R Z2679 u124 124),Z7317,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u88 Z382 88),Z4152,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1304,(R Z5150 u106 106),Z1304,Z1304⟩,⟨(R Z2051 u39 39),(R (R Z6323 u16 16) u80 80),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R Z2887 u104 104),(R (R (R Z7466 u16 16) u80 80) u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4555,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u29 Z1471 29),Z5353,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u60 Z2259 60),(R (R Z6831 u28 28) u104 104),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3335,(R Z7702 u28 28),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3618,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1016 88),Z4844,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1757,(R Z5610 u106 106),Z1757,Z1757⟩,⟨(R u113 Z2550 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z287,Z3825,Z287,Z287⟩,⟨(R u88 Z1175 88),(R Z5025 u76 76),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R (R Z5845 u62 62) u106 106) u126 126),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2764,(R (R Z7402 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z472,Z4206,Z472,Z472⟩,⟨Z1350,Z5199,Z1350,Z1350⟩,⟨Z2152,Z6386,Z2152,Z2152⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z7482 u16 16) u64 64) u80 80),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4616 u62 62) u126 126),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1494 93),(R Z5399 u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2306 45),(R Z6855 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3385,(R Z7727 u28 28),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3455,Z7776,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4738 u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1564 29),(R (R Z5471 u62 62) u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2383 45),(R (R (R Z6935 u16 16) u28 28) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z165,Z3675,Z165,Z165⟩,⟨Z1042,(R Z4911 u76 76),Z1042,Z1042⟩,⟨Z1820,Z5676,Z1820,Z1820⟩,⟨(R u113 Z2604 113),(R (R Z7240 u28 28) u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4042 u62 62) u126 126),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u88 Z1238 88),(R (R Z5071 u62 62) u126 126),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1967,(R (R Z6110 u16 16) u80 80),Z1967,Z1967⟩,⟨(R u127 (R u103 Z2821 103) 127),(R (R (R Z7435 u16 16) u28 28) u80 80),(R u127 (R u103 Z2821 103) 127),(R u127 (R u103 Z2821 103) 127)⟩⟩,⟨⟨Z522,(R (R Z4308 u62 62) u126 126),Z522,Z522⟩,⟨Z1391,Z5247,Z1391,Z1391⟩,⟨Z2217,Z6725,Z2217,Z2217⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),Z7524,(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3501,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z931,Z4769,Z931,Z931⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5523,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2490 49),Z6953,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z218,Z3735,Z218,Z218⟩,⟨(R Z1117 u24 24),(R (R (R Z4950 u62 62) u76 76) u126 126),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1836,(R Z5732 u106 106),Z1836,Z1836⟩,⟨(R u60 Z2648 60),(R (R Z7293 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u103 Z346 103),(R (R (R Z4113 u62 62) u76 76) u126 126),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1254,Z5117,Z1254,Z1254⟩,⟨(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R Z6294 u16 16) u80 80),(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R u103 Z2028 103) u104 104) u111 111)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7451 u16 16) u80 80),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4414 u62 62) u126 126),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1440,(R (R (R Z5296 u62 62) u106 106) u126 126),Z1440,Z1440⟩,⟨(R u60 Z2245 60),(R (R Z6787 u16 16) u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u127 Z3300 127),(R Z7585 u28 28),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨Z87,Z3574,Z87,Z87⟩,⟨Z984,(R (R Z4811 u62 62) u126 126),Z984,Z984⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5570 u62 62) u106 106) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2521 113),Z7016,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z263,Z3793,Z263,Z263⟩,⟨Z1141,(R (R (R Z5000 u62 62) u76 76) u126 126),Z1141,Z1141⟩,⟨(R Z1865 u104 104),Z5779,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2714 113),(R (R Z7352 u28 28) u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z406,(R Z4164 u106 106),Z406,Z406⟩,⟨(R Z1329 u28 28),(R (R Z5163 u62 62) u126 126),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R Z2055 u39 39),(R (R Z6330 u16 16) u80 80),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u113 Z2921 113),(R (R Z7470 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4582 u62 62) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1475 29),Z5368,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2273,(R (R Z6838 u28 28) u64 64),Z2273,Z2273⟩,⟨Z3351,(R (R Z7708 u28 28) u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3633,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1021 88),Z4854,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R Z1762 u106 106),(R (R Z5623 u62 62) u126 126),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2554 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z291,Z3829,Z291,Z291⟩,⟨(R u88 Z1180 88),(R (R Z5038 u76 76) u106 106),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1928,(R (R Z5864 u62 62) u126 126),Z1928,Z1928⟩,⟨Z2776,(R (R Z7406 u16 16) u80 80),Z2776,Z2776⟩⟩,⟨⟨Z483,Z4220,Z483,Z483⟩,⟨Z1356,(R (R Z5206 u62 62) u126 126),Z1356,Z1356⟩,⟨Z2159,(R Z6510 u28 28),Z2159,Z2159⟩,⟨(R (R Z2997 u106 106) u126 126),(R (R Z7486 u16 16) u80 80),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨Z724,(R (R (R Z4666 u62 62) u106 106) u126 126),Z724,Z724⟩,⟨(R u29 Z1501 29),Z5408,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2317 109),(R (R Z6862 u64 64) u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3395,Z7734,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3462,(R Z7797 u104 104),(R u65 Z27 65)⟩,⟨Z904,(R (R Z4744 u76 76) u106 106),Z904,Z904⟩,⟨(R u93 Z1581 93),(R Z5489 u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2456 u64 64),(R (R Z6939 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z177,Z3696,Z177,Z177⟩,⟨(R u29 Z1057 29),(R (R (R Z4919 u62 62) u76 76) u126 126),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1824,Z5694,Z1824,Z1824⟩,⟨(R u113 Z2614 113),Z7254,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z331,(R Z4051 u76 76),Z331,Z331⟩,⟨(R u88 Z1242 88),(R Z5081 u106 106),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R Z1972 u104 104),(R (R Z6175 u16 16) u80 80),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u103 Z2829 103),(R (R (R Z7439 u16 16) u28 28) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z534,Z4326,Z534,Z534⟩,⟨Z1395,(R (R Z5256 u62 62) u126 126),Z1395,Z1395⟩,⟨Z2224,(R Z6756 u104 104),Z2224,Z2224⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7533,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3510,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z936,Z4773,Z936,Z936⟩,⟨(R u88 Z1637 88),Z5533,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2508 113),(R Z6958 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3758,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1122 88),(R Z4962 u76 76),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1840,Z5739,Z1840,Z1840⟩,⟨Z2666,(R (R Z7298 u16 16) u80 80),Z2666,Z2666⟩⟩,⟨⟨Z357,Z4122,Z357,Z357⟩,⟨(R u29 Z1266 29),Z5129,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2043,(R (R (R Z6307 u16 16) u28 28) u80 80),Z2043,Z2043⟩,⟨(R u88 Z2870 88),(R (R Z7455 u16 16) u80 80),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z567,(R Z4487 u106 106),Z567,Z567⟩,⟨(R Z1461 u124 124),(R (R Z5325 u62 62) u126 126),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2249,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2249,Z2249⟩,⟨Z3318,Z7612,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3591,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z989,Z4826,Z989,Z989⟩,⟨Z1733,(R (R Z5582 u62 62) u126 126),Z1733,Z1733⟩,⟨(R u49 Z2525 49),(R Z7030 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z276,Z3811,Z276,Z276⟩,⟨Z1161,(R Z5012 u76 76),Z1161,Z1161⟩,⟨(R Z1869 u104 104),(R Z5798 u106 106),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2738,(R (R Z7376 u64 64) u104 104),Z2738,Z2738⟩⟩,⟨⟨(R u65 Z441 65),Z4175,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1336,(R (R (R Z5176 u62 62) u106 106) u126 126),Z1336,Z1336⟩,⟨(R u45 Z2090 45),(R (R Z6342 u16 16) u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u113 Z2934 113),(R (R Z7474 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z671,(R Z4596 u106 106),Z671,Z671⟩,⟨(R u93 Z1484 93),Z5376,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6842,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3359,(R Z7713 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3641,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1025,(R Z4861 u106 106),Z1025,Z1025⟩,⟨(R Z1787 u39 39),(R (R Z5645 u62 62) u126 126),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2558 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z295,Z3854,Z295,Z295⟩,⟨Z1193,(R (R (R Z5045 u62 62) u76 76) u126 126),Z1193,Z1193⟩,⟨Z1936,(R Z5986 u28 28),Z1936,Z1936⟩,⟨Z2783,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2783,Z2783⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4246 u62 62) u126 126),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1360,(R (R Z5220 u62 62) u126 126),Z1360,Z1360⟩,⟨Z2191,(R Z6606 u104 104),Z2191,Z2191⟩,⟨(R u60 Z3009 60),Z7491,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4685 u62 62) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1506 29),Z5431,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z6869,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,⟨Z3417,(R Z7742 u104 104),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3434,(R Z7753 u64 64),(R u1 Z8 1)⟩,⟨(R (R Z774 u80 80) u111 111),(R (R Z4703 u62 62) u126 126),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u93 Z1531 93),(R (R Z5441 u62 62) u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2334 45),(R Z6906 u28 28),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z150,Z3649,Z150,Z150⟩,⟨Z1030,(R (R (R Z4887 u62 62) u106 106) u126 126),Z1030,Z1030⟩,⟨(R u103 Z1797 103),Z5659,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2579 49),(R (R Z7197 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z300,Z3868,Z300,Z300⟩,⟨(R u88 Z1231 88),Z5060,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1946,Z6022,Z1946,Z1946⟩,⟨Z2791,(R (R Z7417 u16 16) u80 80),Z2791,Z2791⟩⟩,⟨⟨Z512,Z4270,Z512,Z512⟩,⟨(R Z1383 u28 28),Z5229,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2203,(R Z6670 u64 64),Z2203,Z2203⟩,⟨(R u127 Z3044 127),(R Z7512 u28 28),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3489,(R (R Z7811 u64 64) u104 104),(R u65 Z32 65)⟩,⟨Z920,Z4754,Z920,Z920⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z5501 u62 62) u126 126),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6944 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R Z188 u76 76),Z3713,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u93 Z1083 93),(R Z4939 u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1829,(R Z5710 u106 106),Z1829,Z1829⟩,⟨(R u60 Z2633 60),(R Z7269 u104 104),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u103 Z336 103),(R Z4078 u76 76),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u88 Z1247 88),Z5093,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨(R u103 Z2015 103),(R (R Z6235 u16 16) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2841,(R (R Z7444 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z554,(R (R Z4362 u62 62) u126 126),Z554,Z554⟩,⟨Z1406,(R (R Z5266 u62 62) u126 126),Z1406,Z1406⟩,⟨(R Z2236 u111 111),(R (R Z6779 u16 16) u80 80),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),(R Z7556 u64 64),(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3533,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z959,(R Z4792 u106 106),Z959,Z959⟩,⟨(R Z1655 u80 80),(R (R Z5549 u62 62) u126 126),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2513 113),Z6994,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z251,Z3763,Z251,Z251⟩,⟨(R u88 Z1132 88),(R (R (R Z4977 u62 62) u76 76) u126 126),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1852,Z5757,Z1852,Z1852⟩,⟨(R Z2676 u124 124),(R (R Z7304 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4146,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1292 93),(R Z5141 u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2048,(R (R (R Z6318 u16 16) u80 80) u104 104),Z2048,Z2048⟩,⟨(R u88 Z2879 88),(R (R (R Z7463 u16 16) u80 80) u104 104),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4546 u62 62) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1468 29),(R Z5345 u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 Z2256 60),Z6811,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3327,(R (R Z7697 u28 28) u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3615,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1010 u24 24) u28 28),Z4838,(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨Z1750,Z5603,Z1750,Z1750⟩,⟨(R u49 Z2531 49),(R (R Z7073 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z284,Z3821,Z284,Z284⟩,⟨(R Z1171 u24 24),(R (R (R Z5019 u62 62) u76 76) u126 126),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u109 Z1905 109),(R Z5838 u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2756 u62 62),(R (R Z7398 u16 16) u80 80),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z460,Z4190,Z460,Z460⟩,⟨Z1347,Z5195,Z1347,Z1347⟩,⟨(R Z2133 u106 106),(R Z6358 u28 28),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u60 Z2960 60),(R (R Z7479 u16 16) u80 80),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z696,Z4608,Z696,Z696⟩,⟨(R u93 Z1490 93),Z5385,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2302 45),Z6849,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3378,(R (R Z7722 u28 28) u64 64),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3451,(R Z7770 u104 104),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4716 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1554 29),Z5460,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2359 109),Z6929,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z161,Z3660,Z161,Z161⟩,⟨(R u88 Z1034 88),(R (R Z4899 u62 62) u126 126),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1815,(R Z5673 u106 106),Z1815,Z1815⟩,⟨(R u49 Z2591 49),Z7205,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z314,Z4012,Z314,Z314⟩,⟨(R u88 Z1235 88),Z5067,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨Z1950,(R Z6070 u104 104),Z1950,Z1950⟩,⟨(R u127 Z2815 127),(R (R Z7421 u16 16) u80 80),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨Z517,Z4298,Z517,Z517⟩,⟨Z1388,Z5236,Z1388,Z1388⟩,⟨Z2212,(R Z6720 u28 28),Z2212,Z2212⟩,⟨(R u60 Z3060 60),(R Z7519 u28 28),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3496,(R Z7836 u64 64),(R u1 Z37 1)⟩,⟨Z927,(R Z4761 u106 106),Z927,Z927⟩,⟨Z1606,(R (R Z5519 u62 62) u126 126),Z1606,Z1606⟩,⟨(R (R Z2484 u80 80) u111 111),Z6949,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨(R Z192 u76 76),Z3719,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1113,(R Z4946 u76 76),Z1113,Z1113⟩,⟨Z1833,Z5719,Z1833,Z1833⟩,⟨(R u60 Z2645 60),(R Z7282 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z343,(R (R Z4095 u76 76) u106 106),Z343,Z343⟩,⟨(R u88 Z1251 88),Z5111,(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),(R Z6262 u104 104),(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,⟨(R Z2861 u64 64),(R (R Z7448 u16 16) u80 80),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z558,Z4386,Z558,Z558⟩,⟨Z1410,(R Z5278 u106 106),Z1410,Z1410⟩,⟨(R Z2241 u111 111),(R (R Z6784 u16 16) u80 80),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R Z7582 u28 28),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3566,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z970,Z4801,Z970,Z970⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5557 u62 62) u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2517 113),(R Z7010 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z260,Z3769,Z260,Z260⟩,⟨(R u88 Z1136 88),(R (R (R Z4989 u62 62) u76 76) u126 126),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1859,(R (R (R Z5772 u62 62) u106 106) u126 126),Z1859,Z1859⟩,⟨(R Z2680 u124 124),Z7329,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u88 Z385 88),Z4154,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1307,(R (R Z5155 u62 62) u126 126),Z1307,Z1307⟩,⟨(R Z2052 u39 39),(R (R Z6326 u16 16) u80 80),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2893,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z2893,Z2893⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4563 u106 106),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1472 29),Z5354,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2260,(R Z6832 u28 28),Z2260,Z2260⟩,⟨Z3337,(R (R Z7705 u28 28) u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3619,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1017,(R (R Z4847 u62 62) u126 126),Z1017,Z1017⟩,⟨(R Z1759 u106 106),(R (R Z5615 u62 62) u126 126),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2551 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z288,Z3826,Z288,Z288⟩,⟨(R u88 Z1177 88),(R (R (R Z5027 u62 62) u76 76) u126 126),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1924,(R (R (R Z5848 u62 62) u106 106) u126 126),Z1924,Z1924⟩,⟨Z2770,(R (R (R Z7403 u16 16) u80 80) u104 104),Z2770,Z2770⟩⟩,⟨⟨Z475,Z4213,Z475,Z475⟩,⟨Z1353,Z5202,Z1353,Z1353⟩,⟨Z2156,(R Z6406 u28 28),Z2156,Z2156⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7483 u16 16) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4659 u106 106),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1496 93),(R (R (R Z5401 u62 62) u106 106) u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2312 45),(R Z6856 u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3392,(R (R Z7731 u28 28) u64 64),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3456,(R Z7781 u64 64),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4739 u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1565 29),(R Z5474 u106 106),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2386 45),(R (R Z6936 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z166,Z3689,Z166,Z166⟩,⟨(R u29 Z1044 29),(R Z4915 u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1821,(R (R Z5678 u62 62) u126 126),Z1821,Z1821⟩,⟨(R u113 Z2605 113),(R Z7243 u28 28),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z325 u39 39),(R (R Z4043 u62 62) u126 126),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u88 Z1239 88),Z5075,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z1968,Z6114,Z1968,Z1968⟩,⟨(R u127 Z2822 127),(R (R (R (R Z7436 u16 16) u28 28) u80 80) u104 104),(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨Z524,Z4314,Z524,Z524⟩,⟨Z1392,Z5248,Z1392,Z1392⟩,⟨Z2218,(R (R Z6733 u16 16) u80 80),Z2218,Z2218⟩,⟨(R (R u60 (R Z3075 u28 28) 60) u64 64),Z7526,(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3505,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z932,Z4770,Z932,Z932⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5525 u106 106),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2505 49),Z6954,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3737,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1118 u24 24),(R Z4953 u76 76),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1837,(R Z5734 u106 106),Z1837,Z1837⟩,⟨Z2651,(R (R Z7294 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨Z347,(R (R (R Z4114 u62 62) u76 76) u126 126),Z347,Z347⟩,⟨(R u29 Z1255 29),Z5118,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R u103 Z2029 103) u111 111),(R (R Z6298 u16 16) u80 80),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4416 u62 62) u126 126),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1441,(R (R Z5301 u62 62) u126 126),Z1441,Z1441⟩,⟨Z2246,(R (R Z6788 u16 16) u80 80),Z2246,Z2246⟩,⟨Z3310,(R (R Z7587 u28 28) u64 64),Z3310,Z3310⟩⟩⟩,⟨⟨⟨Z88,Z3575,Z88,Z88⟩,⟨Z985,Z4816,Z985,Z985⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5573,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2522,Z7017,Z2522,Z2522⟩⟩,⟨⟨Z267,Z3794,Z267,Z267⟩,⟨Z1146,(R (R Z5005 u76 76) u106 106),Z1146,Z1146⟩,⟨(R Z1866 u104 104),(R (R Z5781 u62 62) u126 126),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2720 113),Z7359,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4166,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1330 u28 28),(R Z5172 u106 106),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2056,(R (R Z6331 u16 16) u80 80),Z2056,Z2056⟩,⟨(R u113 Z2927 113),(R (R Z7471 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4583 u62 62) u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1476 29),Z5369,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6839,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3352,(R (R Z7709 u28 28) u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3635,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1022 88),Z4855,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R Z1763 u106 106),(R Z5633 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2555 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z292,Z3830,Z292,Z292⟩,⟨(R u88 Z1181 88),(R (R (R (R Z5040 u62 62) u76 76) u106 106) u126 126),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1930,(R (R Z5970 u16 16) u80 80),Z1930,Z1930⟩,⟨Z2779,(R (R Z7407 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z485,(R Z4227 u106 106),Z485,Z485⟩,⟨Z1357,Z5210,Z1357,Z1357⟩,⟨Z2160,(R Z6518 u28 28),Z2160,Z2160⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z7487 u16 16) u64 64) u80 80),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z745 u16 16),(R (R (R Z4667 u62 62) u106 106) u126 126),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1502 29),(R (R Z5410 u62 62) u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2322 109),Z6863,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3397,Z7735,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3463,(R Z7798 u104 104),(R u65 Z28 65)⟩,⟨Z905,(R Z4745 u76 76),Z905,Z905⟩,⟨(R u93 Z1582 93),(R Z5490 u106 106),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2457 u16 16),(R (R Z6940 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z179,Z3707,Z179,Z179⟩,⟨(R u93 Z1070 93),(R Z4921 u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1825,(R (R Z5696 u62 62) u126 126),Z1825,Z1825⟩,⟨(R u113 Z2615 113),(R Z7257 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z332,(R Z4052 u76 76),Z332,Z332⟩,⟨(R u88 Z1243 88),Z5083,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R Z1973 u104 104),(R Z6202 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u127 (R u103 Z2830 103) 127),(R (R (R Z7440 u16 16) u28 28) u80 80),(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨Z536,Z4334,Z536,Z536⟩,⟨Z1396,Z5259,Z1396,Z1396⟩,⟨Z2225,Z6758,Z2225,Z2225⟩,⟨(R u127 Z3242 127),Z7537,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3512,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z941,Z4775,Z941,Z941⟩,⟨(R u88 Z1641 88),Z5537,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2509 113),(R Z6970 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z244,Z3759,Z244,Z244⟩,⟨(R u88 Z1124 88),(R (R (R Z4964 u62 62) u76 76) u126 126),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1844,(R (R Z5741 u62 62) u126 126),Z1844,Z1844⟩,⟨Z2667,(R (R (R Z7299 u16 16) u80 80) u104 104),Z2667,Z2667⟩⟩,⟨⟨Z360,Z4124,Z360,Z360⟩,⟨(R u29 Z1267 29),(R Z5131 u106 106),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2044,(R (R Z6310 u16 16) u80 80),Z2044,Z2044⟩,⟨Z2871,(R (R Z7459 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨Z569,Z4489,Z569,Z569⟩,⟨(R (R Z1462 u76 76) u124 124),Z5329,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u60 Z2252 60),(R Z6795 u28 28),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3319,(R Z7622 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3593,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z992,Z4827,Z992,Z992⟩,⟨Z1734,Z5587,Z1734,Z1734⟩,⟨(R u49 Z2526 49),(R (R Z7053 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z277,Z3813,Z277,Z277⟩,⟨Z1166,(R (R Z5014 u76 76) u106 106),Z1166,Z1166⟩,⟨(R Z1870 u104 104),(R (R (R Z5800 u62 62) u106 106) u126 126),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2746,Z7379,Z2746,Z2746⟩⟩,⟨⟨(R u65 Z446 65),Z4176,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1337,(R (R Z5181 u62 62) u126 126),Z1337,Z1337⟩,⟨(R u45 Z2096 45),(R (R Z6343 u16 16) u80 80),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u113 Z2939 113),(R (R Z7475 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z692 u16 16),Z4598,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1485 93),Z5377,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z6843,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨Z3361,(R Z7715 u28 28),Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3642,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1026 88),Z4864,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R Z1788 u39 39),(R (R Z5648 u62 62) u126 126),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2574,(R (R Z7193 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z296,Z3860,Z296,Z296⟩,⟨Z1200,(R (R (R Z5049 u62 62) u76 76) u126 126),Z1200,Z1200⟩,⟨Z1937,(R Z5998 u104 104),Z1937,Z1937⟩,⟨(R Z2784 u126 126),(R (R (R Z7412 u16 16) u28 28) u80 80),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4247 u62 62) u126 126),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1374,Z5224,Z1374,Z1374⟩,⟨Z2194,(R (R Z6626 u64 64) u104 104),Z2194,Z2194⟩,⟨(R u127 Z3037 127),Z7492,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z767,(R (R Z4686 u62 62) u126 126),Z767,Z767⟩,⟨(R u29 Z1508 29),Z5432,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2329,(R Z6873 u64 64),Z2329,Z2329⟩,⟨Z3422,(R Z7743 u104 104),Z3422,Z3422⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36176 ok36176)
