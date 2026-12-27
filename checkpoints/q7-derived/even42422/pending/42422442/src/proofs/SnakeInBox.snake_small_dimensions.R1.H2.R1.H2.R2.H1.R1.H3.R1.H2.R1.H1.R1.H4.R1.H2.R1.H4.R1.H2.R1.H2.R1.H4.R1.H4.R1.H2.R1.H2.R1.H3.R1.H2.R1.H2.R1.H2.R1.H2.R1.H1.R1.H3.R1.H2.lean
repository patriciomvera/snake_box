import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s20301 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1135019264605519888) (lf 155655) (lf 155655)) (node (lf 11879702695) (lf 96766418944012) (lf 11879702695) (lf 11879702695)) (lf 12765696389844770111562) (lf 3408183)) (node (node (lf 11342520453) (lf 7379517379178834346028) (lf 11342520453) (lf 11342520453)) (node (lf 516157) (lf 882795692824231972) (lf 516157) (lf 516157)) (lf 9003074085041038983332) (lf 3408241)) (node (node (lf 1499287) (lf 900818886352961588) (lf 1499287) (lf 1499287)) (node (lf 5839069255) (lf 127550328864824) (lf 5839069255) (lf 5839069255)) (lf 66528306044981) (lf 95663954616366)) (node (node (lf 57727112241189) (lf 1135024762163740736) (lf 57727112241189) (lf 57727112241189)) (lf 5033746447) (lf 1139544861982818492) (lf 1135023667417153620))) (node (node (node (lf 1597587) (lf 783718698434543656) (lf 1597587) (lf 1597587)) (node (lf 12282405043) (lf 891809492772634638) (lf 12282405043) (lf 12282405043)) (lf 16980353237) (lf 3522881)) (node (node (lf 5167751181) (lf 954857685445673004) (lf 5167751181) (lf 5167751181)) (node (lf 532541) (lf 891803990382542886) (lf 532541) (lf 532541)) (lf 136904835670185) (lf 3391869)) (node (node (lf 1228942) (lf 9298077846437966217268) (lf 1228942) (lf 1228942)) (node (lf 57729259986953) (lf 1044949476047650886) (lf 57729259986953) (lf 57729259986953)) (lf 139104933028069) (lf 1116991674574110772)) (node (node (lf 128104984289417) (lf 963886874932985940) (lf 128104984289417) (lf 128104984289417)) (lf 16309199059) (lf 3383707) (lf 92365419511824))) (node (node (node (lf 10000375941) (lf 92365419708456) (lf 10000375941) (lf 10000375941)) (node (lf 93091568025198314593337380) (lf 13959856148) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 942187) (lf 3539277)) (node (node (lf 9346855575561) (lf 7896026214343152943150) (lf 9346855575561) (lf 9346855575561)) (node (lf 1441187619047702584) (lf 127555160834104) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 110016824868412175078228012) (lf 116559171977232)) (node (node (lf 88255274414894044026257412) (lf 9150485880549023481910) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1044945627757707400) (lf 134156257230956) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 2040051) (lf 116553870213155)) (node (node (lf 15771984011) (lf 76974940848136) (lf 15771984011) (lf 15771984011)) (lf 990909030104334484) (lf 3375389) (lf 1116988373152940048))) (node (node (node (lf 11208302727) (lf 7527055302971760164908) (lf 11208302727) (lf 11208302727)) (node (lf 11437260579666835947542) (lf 10067050518) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 7047258149) (lf 3440993)) (node (node (lf 14295408787) (lf 954858784957300782) (lf 14295408787) (lf 14295408787)) (node (lf 97926090784102505085681668) (lf 129754184122456) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 3014764) (lf 963877533915988008)) (node (node (lf 30239724199943) (lf 954873077803057216) (lf 30239724199943) (lf 30239724199943)) (lf 114912724082885) (lf 1693419988130136120) (lf 1135017070347386952)) (node (node (lf 103915460010125) (lf 114358336552968) (lf 103915460010125) (lf 103915460010125)) (lf 66526963769431) (lf 3326247) (lf 100062001020944)))) (node (node (node (node (lf 1138821) (lf 117654187327504) (lf 1138821) (lf 1138821)) (node (lf 792729753094504590) (lf 11812306956) (lf 792729753094504590) (lf 792729753094504590)) (lf 14765670602) (lf 3277113)) (node (node (lf 1006739467) (lf 9297978762848117375020) (lf 1006739467) (lf 1006739467)) (node (lf 516139) (lf 108862657576996) (lf 516139) (lf 516139)) (lf 1908841) (lf 3539313)) (node (node (lf 12282159239) (lf 98962489475124) (lf 12282159239) (lf 12282159239)) (node (lf 98531217821732469624815622) (lf 16375513144) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 68727329169461) (lf 98960341893155)) (node (node (lf 31338833158153) (lf 9298077857433082495048) (lf 31338833158153) (lf 31338833158153)) (lf 183624750678030) (lf 3219847) (lf 136347495694371))) (node (node (node (lf 1409359877) (lf 783718700582027304) (lf 1409359877) (lf 1409359877)) (node (lf 16308953267) (lf 114358739206158) (lf 16308953267) (lf 16308953267)) (lf 794719) (lf 3227973)) (node (node (lf 94567463469188) (lf 1116987273641721900) (lf 94567463469188) (lf 94567463469188)) (node (lf 8389107765) (lf 11140530214) (lf 8389107765) (lf 8389107765)) (lf 1117020815994978472) (lf 3506557)) (node (node (lf 352291) (lf 9298122882434240004148) (lf 352291) (lf 352291)) (node (lf 12101532535098123534344) (lf 13288276038) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 136905641205941) (lf 954863187500105782)) (node (node (lf 1044931881915957384) (lf 1117010363385905238) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 8929188018558074372242) (lf 3293449) (lf 94562295316496))) (node (node (node (lf 13221666949) (lf 9150485872852442087464) (lf 13221666949) (lf 13221666949)) (node (lf 134702322573461) (lf 738672806019235862) (lf 134702322573461) (lf 134702322573461)) (lf 1990885) (lf 3391829)) (node (node (lf 1543675923) (lf 900815587818078254) (lf 1543675923) (lf 1543675923)) (node (lf 175926223011896) (lf 114362364067908) (lf 175926223011896) (lf 175926223011896)) (lf 139104127590605) (lf 13087014928)) (node (node (lf 99517145063557) (lf 9150503894947532996662) (lf 99517145063557) (lf 99517145063557)) (lf 630859) (lf 2039991) (lf 117660831105088)) (node (node (lf 11068316684945203691532) (lf 738665109437841416) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 1098999269653250196) (lf 3490077) (lf 900818886352863248))) (node (node (node (lf 13355835527) (lf 9150368781461153497132) (lf 13355835527) (lf 13355835527)) (node (lf 35737953558581) (lf 8560036937906308562980) (lf 35737953558581) (lf 35737953558581)) (lf 7852564517) (lf 3539297)) (node (node (lf 117110136283269) (lf 9298122879135705120814) (lf 117110136283269) (lf 117110136283269)) (node (lf 117111747322053) (lf 15839133804) (lf 117111747322053) (lf 117111747322053)) (lf 13651140117478999998514) (lf 107213658783784)) (node (node (lf 88859811120685952352403462) (lf 1135017065582231616) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 121510062301381) (lf 16712106216) (lf 112161125564492)) (node (node (lf 8707709976289488486540) (lf 107761266884616) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 66526426865737) (lf 3391789) (lf 112155286831120)))) (node (node (node (node (lf 1138823) (lf 138546787385360) (lf 1138823) (lf 1138823)) (node (lf 11879694508) (lf 107761535320076) (lf 11879694508) (lf 11879694508)) (lf 8389402717) (lf 3506491)) (node (node (lf 13624270987) (lf 963864884029161516) (lf 13624270987) (lf 13624270987)) (node (lf 11585104751533025017898) (lf 129753378816036) (lf 11585104751533025017898) (lf 11585104751533025017898)) (lf 8121032777) (lf 3309941)) (node (node (lf 10067542152) (lf 7822320306140008218676) (lf 10067542152) (lf 10067542152)) (node (lf 963880284776317062) (lf 1044949475913433156) (lf 963880284776317062) (lf 963880284776317062)) (lf 112434528969722038816768052) (lf 954862087988478004)) (node (node (lf 97318121824421) (lf 9298276015816687157320) (lf 97318121824421) (lf 97318121824421)) (lf 14027423944) (lf 3293443) (lf 138549404860512))) (node (node (node (lf 4630618117) (lf 7379508369780556333096) (lf 4630618117) (lf 4630618117)) (node (lf 31339638579221) (lf 9530179598) (lf 31339638579221) (lf 31339638579221)) (lf 1585320401457348696) (lf 3162439)) (node (node (lf 112161729912964) (lf 7896017207143898185774) (lf 112161729912964) (lf 112161729912964)) (node (lf 12685058221) (lf 13960003622) (lf 12685058221) (lf 12685058221)) (lf 1925323) (lf 116559171977283)) (node (node (lf 1466531) (lf 900819985864589366) (lf 1466531) (lf 1466531)) (node (lf 128107132035271) (lf 129756331606104) (lf 128107132035271) (lf 128107132035271)) (lf 139104664330421) (lf 107214598307894)) (node (node (lf 3154468875) (lf 9127813128) (lf 3154468875) (lf 3154468875)) (lf 48933972254741) (lf 3408145) (lf 94564442800144))) (node (node (node (lf 1543577607) (lf 954855486422417448) (lf 1543577607) (lf 1543577607)) (node (lf 1098977826827436180) (lf 114361021677590) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1925315) (lf 3211609)) (node (node (lf 945853788350218387) (lf 95663954591790) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 614467) (lf 108863463030854) (lf 614467) (lf 614467)) (lf 1135037413930598604) (lf 138551552344080)) (node (node (lf 125906229502117) (lf 9298113876334496874550) (lf 125906229502117) (lf 125906229502117)) (lf 15772246155) (lf 1761463) (lf 13087014976)) (node (node (lf 11068532865973856010252) (lf 8560036922513145774088) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 12617996333166656897046) (lf 3227941) (lf 98962489376784))) (node (node (node (lf 1122313) (lf 7379508371979579588652) (lf 1122313) (lf 1122313)) (node (lf 66524816023607) (lf 1062946280089419812) (lf 66524816023607) (lf 66524816023607)) (lf 15638241477) (lf 3309923)) (node (node (lf 1252030384766599174) (lf 819754092523339828) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 125908377247941) (lf 13153894456) (lf 125908377247941) (lf 125908377247941)) (lf 1990867) (lf 94568939257900)) (node (node (lf 6715398561535624495238) (lf 1117004865827602496) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 130306960629957) (lf 14020088513050675347516) (lf 1135019269370642508)) (node (node (lf 25841409253391) (lf 13959757832) (lf 25841409253391) (lf 25841409253391)) (lf 12691900407449987481672) (lf 3359023) (lf 136347495432208)))) (node (node (node (node (lf 1204363) (lf 7379472340983537303592) (lf 1204363) (lf 1204363)) (node (lf 3691421747) (lf 1044949472155336716) (lf 3691421747) (lf 3691421747)) (lf 8389369933) (lf 3408193)) (node (node (lf 1140957189) (lf 900814489917128748) (lf 1140957189) (lf 1140957189)) (node (lf 12617924778) (lf 114361021808678) (lf 12617924778) (lf 12617924778)) (lf 108807751456828358694338600) (lf 3449251)) (node (node (lf 156136825651220) (lf 7822338320538517733428) (lf 156136825651220) (lf 156136825651220)) (node (lf 57729259987013) (lf 13154058308) (lf 57729259987013) (lf 57729259987013)) (lf 136905641320629) (lf 98962489376803)) (node (node (lf 128104447402121) (lf 9150548943038434689100) (lf 128104447402121) (lf 128104447402121)) (lf 1728595) (lf 3449251) (lf 1135043458626453624))) (node (node (node (lf 9463472261) (lf 7379517376979811090472) (lf 9463472261) (lf 9463472261)) (node (lf 64325255864357) (lf 891794094777892884) (lf 64325255864357) (lf 64325255864357)) (lf 843877) (lf 3457353)) (node (node (lf 3154255887) (lf 819750793988456494) (lf 3154255887) (lf 3154255887)) (node (lf 4362592311) (lf 107763951239224) (lf 4362592311) (lf 4362592311)) (lf 8389501005) (lf 100066497314832)) (node (node (lf 88253503491431971867082756) (lf 1116992771199598646) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 128106595131529) (lf 16376266868) (lf 128106595131529) (lf 128106595131529)) (lf 9298276040563618382004) (lf 109955995164736)) (node (node (lf 11611234443) (lf 11812167736) (lf 11611234443) (lf 11611234443)) (lf 102762974726248130400632852) (lf 3358995) (lf 95661806960656))) (node (node (node (lf 4764917767) (lf 1134999473396383784) (lf 4764917767) (lf 4764917767)) (node (lf 31339772796967) (lf 107762206408726) (lf 31339772796967) (lf 31339772796967)) (lf 1089999767986520226) (lf 3490139)) (node (node (lf 3556941829) (lf 9150485876150976970798) (lf 3556941829) (lf 3556941829)) (node (lf 1728707) (lf 13960085592) (lf 1728707) (lf 1728707)) (lf 1135037413527748780) (lf 92369916002344)) (node (node (lf 1368103) (lf 1116992771199860790) (lf 1368103) (lf 1368103)) (lf 59928551661581) (lf 66528306077753) (lf 954873085252239432)) (node (node (lf 97318390243469) (lf 1062946278210371592) (lf 97318390243469) (lf 97318390243469)) (lf 53332287348821) (lf 3162407) (lf 900819985864507408))) (node (node (node (lf 9740205152082650513412) (lf 810742497369554988) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 66524279119913) (lf 90165859516452) (lf 66524279119913) (lf 66524279119913)) (lf 15906676901) (lf 3195245)) (node (node (lf 1237139) (lf 7896026217641687826484) (lf 1237139) (lf 1237139)) (node (lf 8412634141899923931268) (lf 13288128568) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 68727329415253) (lf 107213927219244)) (node (node (lf 819750800901554310) (lf 1117009263874179136) (lf 819750800901554310) (lf 819750800901554310)) (lf 8707800064226900869260) (lf 139104597410012) (lf 116561319559252)) (node (node (lf 1360121175480811534) (lf 936826797213990924) (lf 1360121175480811534) (lf 1360121175480811534)) (lf 1007709) (lf 3522863) (lf 1117002666804314128))))) (node (node (node (node (node (lf 155659) (lf 963886874261880848) (lf 155659) (lf 155659)) (node (lf 11879702671) (lf 882802293383659532) (lf 11879702671) (lf 11879702671)) (lf 1810643) (lf 3424567)) (node (node (lf 13490004101) (lf 7822239236948668891180) (lf 13490004101) (lf 13490004101)) (node (lf 499763) (lf 8707745998485074772004) (lf 499763) (lf 499763)) (lf 7047274567) (lf 3457393)) (node (node (lf 1761431) (lf 918833285130879028) (lf 1761431) (lf 1761431)) (node (lf 6912925767) (lf 720952) (lf 6912925767) (lf 6912925767)) (lf 66528305913909) (lf 107214061436974)) (node (node (lf 31338833174537) (lf 136347495694400) (lf 31338833174537) (lf 31338833174537)) (lf 6375923727) (lf 3162371) (lf 117660831187030))) (node (node (node (lf 7158066364012550996100) (lf 7527055300772736909352) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148170899) (lf 114361021612046) (lf 12148170899) (lf 12148170899)) (lf 16980353229) (lf 3547567)) (node (node (lf 81000834017446539126980612) (lf 9150539918246993887276) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8389140541) (lf 91265371144230) (lf 8389140541) (lf 8389140541)) (lf 136355080077512) (lf 3416479)) (node (node (lf 1335331) (lf 954862083492184116) (lf 1335331) (lf 1335331)) (node (lf 57730333745221) (lf 1098992671576195142) (lf 57730333745221) (lf 57730333745221)) (lf 139104933028053) (lf 1135006073083625524)) (node (node (lf 792726454291169416) (lf 1117009263874277460) (lf 792726454291169416) (lf 792726454291169416)) (lf 14295916691) (lf 3178761) (lf 1116985074618007568))) (node (node (node (lf 11074117765) (lf 1134999473396121640) (lf 11074117765) (lf 11074117765)) (node (lf 93091568025198314593337364) (lf 1098959680724205588) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 942147) (lf 3359055)) (node (node (lf 149534722342924) (lf 819750796135940142) (lf 149534722342924) (lf 149534722342924)) (node (lf 1441187619047702584) (lf 129754184122424) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 139104127639757) (lf 116561319460880)) (node (node (lf 99517413531813) (lf 9298059833138968330294) (lf 99517413531813) (lf 99517413531813)) (lf 1044949476249747592) (lf 16712098007) (lf 116559171977280)) (node (node (lf 8633859947400709554314) (lf 81372987424776) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1098999269653364884) (lf 3391773) (lf 1135002771930857488))) (node (node (node (lf 13355786375) (lf 7822203208151649861676) (lf 13355786375) (lf 13355786375)) (node (lf 12282388631) (lf 134150485868566) (lf 12282388631) (lf 12282388631)) (lf 7315693637) (lf 3473761)) (node (node (lf 12147925125) (lf 9150539919346505515054) (lf 12147925125) (lf 12147925125)) (node (lf 97926681079912863791333380) (lf 134152230699096) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 3014760) (lf 92365419511843)) (node (node (lf 56628540203047) (lf 963880277192015936) (lf 56628540203047) (lf 56628540203047)) (lf 130306155323595) (lf 1693419987324829752) (lf 954875284275494988)) (node (node (lf 6936768500368374268044) (lf 1044909887320424456) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 66526426882121) (lf 3162411) (lf 1116992771199516688)))) (node (node (node (node (lf 1204357) (lf 1117010363385823248) (lf 1204357) (lf 1204357)) (node (lf 97318524526761) (lf 114358604988428) (lf 97318524526761) (lf 97318524526761)) (lf 1810525) (lf 3359035)) (node (node (lf 2885787659) (lf 900814488306450476) (lf 2885787659) (lf 2885787659)) (node (lf 1007679) (lf 13959987236) (lf 1007679) (lf 1007679)) (lf 8121032807) (lf 3506547)) (node (node (lf 1237141) (lf 1116991671687970868) (lf 1237141) (lf 1237141)) (node (lf 117661167575234) (lf 936857587298123844) (lf 117661167575234) (lf 117661167575234)) (lf 112434676557187077582389332) (lf 98966985769012)) (node (node (lf 57728185999397) (lf 954873078608461896) (lf 57728185999397) (lf 57728185999397)) (lf 183624750645262) (lf 3227907) (lf 136347495694403))) (node (node (node (lf 2483101701) (lf 9150368779262130241576) (lf 2483101701) (lf 2483101701)) (node (lf 8929043885775664726162) (lf 9529917454) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 778327) (lf 3260741)) (node (node (lf 112159649513604) (lf 1135001672419639340) (lf 112159649513604) (lf 112159649513604)) (node (lf 499757) (lf 107763280150566) (lf 499757) (lf 499757)) (lf 7315742763) (lf 3539325)) (node (node (lf 1351843) (lf 1116991671688233012) (lf 1351843) (lf 1351843)) (node (lf 114912455614661) (lf 129755660517446) (lf 114912455614661) (lf 114912455614661)) (lf 136905641074869) (lf 954870335600754742)) (node (node (lf 1044931881915941000) (lf 1135024762163822678) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 1744981) (lf 3326217) (lf 918828887084204048))) (node (node (node (lf 13221798021) (lf 9298059825442386935848) (lf 13221798021) (lf 13221798021)) (node (lf 846776247694688404) (lf 747680005273993238) (lf 846776247694688404) (lf 846776247694688404)) (lf 1876163) (lf 3424597)) (node (node (lf 10109185075051545919507) (lf 918829986595995694) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 1597507) (lf 1062957276011003972) (lf 1597507) (lf 1597507)) (lf 139104127590573) (lf 136350381572112)) (node (node (lf 125906229469349) (lf 9298077847537477845046) (lf 125906229469349) (lf 125906229469349)) (lf 876619) (lf 16711868599) (lf 6442975267)) (node (node (lf 11068532865973856059428) (lf 8560027915313891016712) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 1761367) (lf 3522845) (lf 918833285130780688))) (node (node (node (lf 11208417415) (lf 9297942734051098345516) (lf 11208417415) (lf 11208417415)) (node (lf 31339772813353) (lf 91270471270436) (lf 31339772813353) (lf 31339772813353)) (lf 6778560549) (lf 3162467)) (node (node (lf 954862087049461892) (lf 1116988373153349678) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 125907840344261) (lf 16376004724) (lf 125907840344261) (lf 125907840344261)) (lf 2007283) (lf 1134999476013858856)) (node (node (lf 100617059377319) (lf 954875276826345536) (lf 100617059377319) (lf 100617059377319)) (lf 130306155323589) (lf 1024123) (lf 112156629106755)) (node (node (lf 8707709974640019669132) (lf 936857583271591944) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 66526963769417) (lf 3457325) (lf 116553870213136)))) (node (node (node (node (lf 1204359) (lf 1135043453861691408) (lf 1204359) (lf 1204359)) (node (lf 11879694504) (lf 936857583540027404) (lf 11879694504) (lf 11879694504)) (lf 794717) (lf 3522875)) (node (node (lf 909820592747806859) (lf 94564442964012) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1548467) (lf 134151425392676) (lf 1548467) (lf 1548467)) (lf 8121032745) (lf 3342709)) (node (node (lf 4093812749) (lf 900818887963639860) (lf 4093812749) (lf 4093812749)) (node (lf 117661100425350) (lf 13960249412) (lf 117661100425350) (lf 117661100425350)) (lf 112434676557187076642734132) (lf 954870335466537012)) (node (node (lf 128104447402149) (lf 954875277631717452) (lf 128104447402149) (lf 128104447402149)) (lf 1712332) (lf 3318163) (lf 138546787385411))) (node (node (node (lf 2483200005) (lf 7527082322370501181480) (lf 2483200005) (lf 2483200005)) (node (lf 29140480991253) (lf 8707601874500905631764) (lf 29140480991253) (lf 29140480991253)) (lf 193520556818524) (lf 3211591)) (node (node (lf 1171471) (lf 810743596881182766) (lf 1171471) (lf 1171471)) (node (lf 16980091061) (lf 11140792358) (lf 16980091061) (lf 16980091061)) (lf 1941613) (lf 13087014947)) (node (node (lf 1351717) (lf 954863182198341686) (lf 1351717) (lf 1351717)) (node (lf 114912455614601) (lf 1704024) (lf 114912455614601) (lf 114912455614601)) (lf 134705544077493) (lf 1135007172595253302)) (node (node (lf 7181033515) (lf 96766419492876) (lf 7181033515) (lf 7181033515)) (lf 64327403610133) (lf 3457297) (lf 1135001672419213328))) (node (node (node (lf 2617319431) (lf 9150539916047970631720) (lf 2617319431) (lf 2617319431)) (node (lf 9002857884217955877012) (lf 11812388886) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1925283) (lf 3277145)) (node (node (lf 1220629) (lf 1116988373153087534) (lf 1220629) (lf 1220629)) (node (lf 1614019) (lf 1062958375522631750) (lf 1614019) (lf 1614019)) (lf 1135037413930598572) (lf 774711505823563816)) (node (node (lf 125906229436549) (lf 963870382258569270) (lf 125906229436549) (lf 125906229436549)) (lf 1053954476615417994) (lf 136355683942582) (lf 136352529055808)) (node (node (lf 97318390292621) (lf 91268592222216) (lf 97318390292621) (lf 97318390292621)) (lf 12617996333166656798742) (lf 3260709) (lf 1116991671687872528))) (node (node (node (lf 40134926016521) (lf 7527082324569524437036) (lf 40134926016521) (lf 40134926016521)) (node (lf 66524279136297) (lf 11812503588) (lf 66524279136297) (lf 66524279136297)) (lf 15638241445) (lf 3342691)) (node (node (lf 1252047976952643590) (lf 7379517383576880857140) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 117111747289221) (lf 108857557303352) (lf 117111747289221) (lf 117111747289221)) (lf 1990835) (lf 954857689941966892)) (node (node (lf 819750800968704162) (lf 1135019264605519936) (lf 819750800968704162) (lf 819750800968704162)) (lf 121509793800333) (lf 14020088513050675216444) (lf 963886879429279828)) (node (node (lf 11142112669538808283150) (lf 9127526408) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 778333) (lf 3408175) (lf 138546787123216)))) (node (node (node (node (lf 1335435) (lf 7895981175048344272936) (lf 1335435) (lf 1335435)) (node (lf 3691405331) (lf 9395961868) (lf 3691405331) (lf 3691405331)) (lf 761933) (lf 3440961)) (node (node (lf 3020038157) (lf 7896125292435443646508) (lf 3020038157) (lf 3020038157)) (node (lf 1548349) (lf 1044931881714122790) (lf 1548349) (lf 1548349)) (lf 136904835899593) (lf 3187075)) (node (node (lf 156136825651212) (lf 7896125296833490157620) (lf 156136825651212) (lf 156136825651212)) (node (lf 40136939708425) (lf 129755526299716) (lf 40136939708425) (lf 40136939708425)) (lf 139104664576213) (lf 98966986031156)) (node (node (lf 97318121808009) (lf 1117004865827766348) (lf 97318121808009) (lf 97318121808009)) (lf 5839167571) (lf 3482023) (lf 810740295393411088))) (node (node (node (lf 10000343173) (lf 819747497601056808) (lf 10000343173) (lf 10000343173)) (node (lf 64325255864341) (lf 9932570644) (lf 64325255864341) (lf 64325255864341)) (lf 942181) (lf 3391821)) (node (node (lf 11745222795) (lf 7379517380278345973806) (lf 11745222795) (lf 11745222795)) (node (lf 4362592303) (lf 108863462883384) (lf 4362592303) (lf 4362592303)) (lf 8389500973) (lf 10939269136)) (node (node (lf 88255274414894044227608610) (lf 1135007169977516086) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 128107132035209) (lf 15838576728) (lf 128107132035209) (lf 128107132035209)) (lf 9150688575524852891828) (lf 109964249595968)) (node (node (lf 15772000427) (lf 1007672) (lf 15772000427) (lf 15772000427)) (lf 117112149942421) (lf 3277077) (lf 918829986595848208))) (node (node (node (lf 4765048839) (lf 6641611587432091074604) (lf 4765048839) (lf 4765048839)) (node (lf 34638441930791) (lf 891795195497594902) (lf 34638441930791) (lf 34638441930791)) (lf 1876069) (lf 3318163)) (node (node (lf 5704687637) (lf 7896125293534955274286) (lf 5704687637) (lf 5704687637)) (node (lf 1613893) (lf 134154378674292) (lf 1613893) (lf 1613893)) (lf 1925295) (lf 918841537642201128)) (node (node (lf 30239724216359) (lf 1135007169977778230) (lf 30239724216359) (lf 30239724216359)) (lf 12249124504285601153092) (lf 66528305946681) (lf 963880284506996808)) (node (node (lf 130304007577765) (lf 1098975075229401096) (lf 130304007577765) (lf 130304007577765)) (lf 48934106603593) (lf 3211559) (lf 918834384642424848))) (node (node (node (lf 9740205152083120300038) (lf 9150395803058917769260) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 66524816023593) (lf 1044925280483213348) (lf 66524816023593) (lf 66524816023593)) (lf 16443547845) (lf 3244397)) (node (node (lf 12282159251) (lf 819754094670823476) (lf 12282159251) (lf 12282159251)) (node (lf 8412670170696942895236) (lf 13959364664) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 68727329415221) (lf 1135001675037114412)) (node (node (lf 1384489) (lf 1135023662652096576) (lf 1384489) (lf 1384489)) (lf 8707854109071898132620) (lf 139104597409980) (lf 1117009266760155220)) (node (node (lf 1360121175480778766) (lf 936830095748923404) (lf 1360121175480778766) (lf 1360121175480778766)) (lf 778323) (lf 3391797) (lf 963882476215304208))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 116554675683344) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 96218744414351) (lf 114361021595660) (lf 96218744414351) (lf 96218744414351)) (lf 1810635) (lf 3178809)) (node (node (lf 13490266249) (lf 7896026213243641315372) (lf 13490266249) (lf 13490266249)) (node (lf 499755) (lf 107763145932836) (lf 499755) (lf 499755)) (lf 7047274535) (lf 3482023)) (node (node (lf 12282159239) (lf 954862082686713908) (lf 12282159239) (lf 12282159239)) (node (lf 5839052807) (lf 15570108472) (lf 5839052807) (lf 5839052807)) (lf 68727329300565) (lf 819754091852234787)) (node (node (lf 57728185999399) (lf 138546787385408) (lf 57728185999399) (lf 57728185999399)) (lf 183624750678086) (lf 3187075) (lf 1135024764781297750))) (node (node (node (lf 1089541) (lf 7822203205952626606120) (lf 1089541) (lf 1089541)) (node (lf 16308936883) (lf 11812323342) (lf 16308936883) (lf 16308936883)) (lf 138553297895628) (lf 3178821)) (node (node (lf 112711552835723) (lf 9150548925446248644652) (lf 112711552835723) (lf 112711552835723)) (node (lf 4094074925) (lf 1044926379994841126) (lf 4094074925) (lf 4094074925)) (lf 136355080077480) (lf 3441021)) (node (node (lf 303139) (lf 9298113875234985246772) (lf 303139) (lf 303139)) (node (lf 48933166948361) (lf 13960265798) (lf 48933166948361) (lf 48933166948361)) (lf 139104933028021) (lf 1135014320561684532)) (node (node (lf 1044931881915957412) (lf 1135023662652194900) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 14430134419) (lf 3211529) (lf 783720896249823248))) (node (node (node (lf 13221601413) (lf 7527172394363048755240) (lf 13221601413) (lf 13221601413)) (node (lf 99517816152213) (lf 9932832788) (lf 99517816152213) (lf 99517816152213)) (lf 106994141370981130044981282) (lf 3490127)) (node (node (lf 149534722342920) (lf 9150404811357684154414) (lf 149534722342920) (lf 149534722342920)) (node (lf 175926223028284) (lf 134152230699064) (lf 175926223028284) (lf 175926223028284)) (lf 139104127639725) (lf 10939531280)) (node (node (lf 95119098552453) (lf 7896125297933001785398) (lf 95119098552453) (lf 95119098552453)) (lf 1044949476249731208) (lf 16712097975) (lf 116561319460928)) (node (node (lf 1417261) (lf 82472499068936) (lf 1417261) (lf 1417261)) (lf 1098995421161226388) (lf 3440925) (lf 819754091852234768))) (node (node (node (lf 10134610055) (lf 7895990184446622285868) (lf 10134610055) (lf 10134610055)) (node (lf 12282290327) (lf 792724804888477732) (lf 12282290327) (lf 12282290327)) (lf 7315693605) (lf 3490145)) (node (node (lf 14295408773) (lf 963865984212058158) (lf 14295408773) (lf 14295408773)) (node (lf 97926681115941660810297348) (lf 1441880) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7852679251) (lf 92369916264488)) (node (node (lf 88859811084653856798556166) (lf 109957605818432) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 130305886871749) (lf 13872496542763149099064) (lf 963882483530252364)) (node (node (lf 8707709976289488486564) (lf 9127264264) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 53332287332425) (lf 3244331) (lf 1135007169977434128)))) (node (node (node (node (lf 1335429) (lf 1135024762163740688) (lf 1335429) (lf 1335429)) (node (lf 97318457409704) (lf 9395699724) (lf 97318457409704) (lf 97318457409704)) (lf 6510321749) (lf 3391803)) (node (node (lf 9597722763) (lf 918828887084367916) (lf 9597722763) (lf 9597722763)) (node (lf 417835) (lf 1062939679261392932) (lf 417835) (lf 417835)) (lf 7047274569) (lf 3195253)) (node (node (lf 1237129) (lf 1135006070465888308) (lf 1237129) (lf 1237129)) (node (lf 963880284776317062) (lf 108864805060676) (lf 963880284776317062) (lf 963880284776317062)) (lf 112434676557187077582389300) (lf 900818892459933748)) (node (node (lf 57727112224777) (lf 9150539933640156676168) (lf 57727112224777) (lf 57727112224777)) (lf 14027423944) (lf 3260675) (lf 136352529055840))) (node (node (node (lf 4630585349) (lf 9297942731852075089960) (lf 4630585349) (lf 4630585349)) (node (lf 1482805) (lf 108861181181966) (lf 1482805) (lf 1482805)) (lf 1585320401457348696) (lf 3293509)) (node (node (lf 112161729912970) (lf 6715425586424339398702) (lf 112161729912970) (lf 112161729912970)) (node (lf 8389107757) (lf 891803991590617126) (lf 8389107757) (lf 8389107757)) (lf 1941739) (lf 3383707)) (node (node (lf 1368227) (lf 1135006070466150452) (lf 1368227) (lf 1368227)) (node (lf 128106595147973) (lf 134153707094086) (lf 128106595147973) (lf 128106595147973)) (lf 139104664461525) (lf 963877534855512118)) (node (node (lf 1400875) (lf 9298276023513268551766) (lf 1400875) (lf 1400875)) (lf 46734814781461) (lf 3195149) (lf 954857684640038928))) (node (node (node (lf 1105927) (lf 918826689403387944) (lf 1105927) (lf 1105927)) (node (lf 1098981675319574692) (lf 91269531746326) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 1876131) (lf 3539285)) (node (node (lf 12013723795) (lf 954858784151830574) (lf 12013723795) (lf 12013723795)) (node (lf 565315) (lf 13154779204) (lf 565315) (lf 565315)) (lf 130307497500845) (lf 136352529055760)) (node (node (lf 125905424130181) (lf 954863183003811894) (lf 125905424130181) (lf 125905424130181)) (lf 15772262603) (lf 1990871) (lf 10939531328)) (node (node (lf 11068532857727317475340) (lf 90169080578056) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 48934106488855) (lf 3178789) (lf 954862082686615568))) (node (node (node (lf 13355901063) (lf 6715425585324827770924) (lf 13355901063) (lf 13355901063)) (node (lf 66524279136309) (lf 96768029556772) (lf 66524279136309) (lf 66524279136309)) (lf 15906709733) (lf 3195235)) (node (node (lf 1237015) (lf 1135002771931267118) (lf 1237015) (lf 1237015)) (node (lf 125908377215173) (lf 114362363183160) (lf 125908377215173) (lf 125908377215173)) (lf 16443662547) (lf 810742501865848876)) (node (node (lf 100616656707719) (lf 963882476215304256) (lf 100616656707719) (lf 100616656707719)) (lf 114912724033677) (lf 1007731) (lf 112163273048140)) (node (node (lf 8707709976289488437388) (lf 108860778528776) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 12691900403601495457864) (lf 3506477) (lf 117653516058640)))) (node (node (node (node (lf 1335431) (lf 6420241649148895789096) (lf 1335431) (lf 1335431)) (node (lf 11879678120) (lf 108861046964236) (lf 11879678120) (lf 11879678120)) (lf 8389369941) (lf 3350935)) (node (node (lf 1155085) (lf 1116987273641459756) (lf 1155085) (lf 1155085)) (node (lf 1548459) (lf 96768163774502) (lf 1548459) (lf 1548459)) (lf 7047028777) (lf 3252619)) (node (node (lf 156134677839884) (lf 9150485879449511854132) (lf 156134677839884) (lf 156134677839884)) (node (lf 1646665) (lf 1062957271447437380) (lf 1646665) (lf 1646665)) (lf 139104933028083) (lf 963869287243235380)) (node (node (lf 97318121824393) (lf 9150539935839179931724) (lf 97318121824393) (lf 97318121824393)) (lf 1712328) (lf 3326211) (lf 138551552344160))) (node (node (node (lf 4630683653) (lf 810740298346299432) (lf 4630683653) (lf 4630683653)) (node (lf 64324987412501) (lf 747678905762365460) (lf 64324987412501) (lf 64324987412501)) (lf 193520556818520) (lf 3260743)) (node (node (lf 1140973579) (lf 9150395804158429397038) (lf 1140973579) (lf 1140973579)) (node (lf 16980091053) (lf 129753513033766) (lf 16980091053) (lf 16980091053)) (lf 8389501035) (lf 92369915805712)) (node (node (lf 29140078370853) (lf 963870381587300406) (lf 29140078370853) (lf 29140078370853)) (node (lf 128106595147913) (lf 15570960488) (lf 128106595147913) (lf 128106595147913)) (lf 9298276040563618513108) (lf 1135014320695902262)) (node (node (lf 90068884478223274941366282) (lf 114358605537292) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 64327135043605) (lf 3490065) (lf 810743593928343568))) (node (node (node (lf 4764803079) (lf 963862685677174824) (lf 4764803079) (lf 4764803079)) (node (lf 1098981675319459988) (lf 1044917583901818902) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 1990851) (lf 3359067)) (node (node (lf 3556941843) (lf 1135002771931004974) (lf 3556941843) (lf 3556941843)) (node (lf 1630403) (lf 1098987172541661254) (lf 1630403) (lf 1630403)) (lf 1067481769849749676) (lf 810740302842593320)) (node (node (lf 8412490009117514285188) (lf 9150548930943806783542) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1679437) (lf 2039929) (lf 138549404860480)) (node (node (lf 130304007577771) (lf 96766150508552) (lf 130304007577771) (lf 130304007577771)) (lf 14430036119) (lf 3309861) (lf 1135006070465789968))) (node (node (node (lf 9740061023700435124228) (lf 7822230229749414133804) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 35737953542185) (lf 882795691481956388) (lf 35737953542185) (lf 35737953542185)) (lf 16443613413) (lf 3178857)) (node (node (lf 1252047979033059346) (lf 7527091336166825705524) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 125908377182341) (lf 1044943972181000248) (lf 125908377182341) (lf 125908377182341)) (lf 2007157) (lf 954870334929666092)) (node (node (lf 783718705347707014) (lf 963886874261880896) (lf 783718705347707014) (lf 783718705347707014)) (lf 8707854109071898132676) (lf 14020088513050138345532) (lf 963886881576763476)) (node (node (lf 1360121175480811558) (lf 129751499767816) (lf 1360121175480811558) (lf 1360121175480811558)) (lf 761939) (lf 3457327) (lf 954873077803057168)))) (node (node (node (node (lf 1597579) (lf 774711501327269928) (lf 1597579) (lf 1597579)) (node (lf 7717969971) (lf 792716007318929422) (lf 7717969971) (lf 7717969971)) (lf 1024093) (lf 3473729)) (node (node (lf 5167521805) (lf 918828888426643500) (lf 5167521805) (lf 5167521805)) (node (lf 4362575925) (lf 1062946280223637542) (lf 4362575925) (lf 4362575925)) (lf 136904835899561) (lf 3219847)) (node (node (lf 1279072875734794252) (lf 918833286473154612) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 57730333745223) (lf 134153572876356) (lf 57730333745223) (lf 57730333745223)) (lf 139104664576181) (lf 98962489499700)) (node (node (lf 128104984289445) (lf 1135019264605683788) (lf 128104984289445) (lf 128104984289445)) (lf 7718232147) (lf 3514795) (lf 92363272028176))) (node (node (node (lf 11074084997) (lf 900812289283194920) (lf 11074084997) (lf 11074084997)) (node (lf 64324987297813) (lf 891794095985967124) (lf 64324987297813) (lf 64324987297813)) (lf 827427) (lf 3457357)) (node (node (lf 11745222791) (lf 7527091332868290822190) (lf 11745222791) (lf 11745222791)) (node (lf 4228309039) (lf 13960085560) (lf 4228309039) (lf 4228309039)) (lf 7315497005) (lf 13086752784)) (node (node (lf 88255274378863047984037892) (lf 7896107283534492270646) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1044949476249747652) (lf 16375513176) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 9298262528114529304756) (lf 112161125400640)) (node (node (lf 11745452171) (lf 1007704) (lf 11745452171) (lf 11745452171)) (lf 121510330671253) (lf 3211543) (lf 963865983540641808))) (node (node (node (lf 9597689991) (lf 6715398563727063498796) (lf 9597689991) (lf 9597689991)) (node (lf 31339772698647) (lf 108861718052886) (lf 31339772698647) (lf 31339772698647)) (lf 7315726437) (lf 3375457)) (node (node (lf 10182981059645083369476) (lf 918829987938271278) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 46734412161093) (lf 1704112) (lf 46734412161093) (lf 46734412161093)) (lf 1917102) (lf 954855490918711336)) (node (node (lf 30239321546759) (lf 9298276005921082507318) (lf 30239321546759) (lf 30239321546759)) (lf 12249052438445024641036) (lf 1693419988130267224) (lf 109964249792584)) (node (node (lf 103915728511117) (lf 11812274184) (lf 103915728511117) (lf 103915728511117)) (lf 66526426882133) (lf 3260711) (lf 954863182198259728))) (node (node (node (lf 11342520455) (lf 9297969755648862617644) (lf 11342520455) (lf 11342520455)) (node (lf 11511308765289750364200) (lf 1098968476816965668) (lf 11511308765289750364200) (lf 11511308765289750364200)) (lf 16443547813) (lf 3342701)) (node (node (lf 14429642899) (lf 9150404814656219037748) (lf 14429642899) (lf 14429642899)) (node (lf 8412670172895966150788) (lf 127557308317752) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 68727597867093) (lf 954858789453594670)) (node (node (lf 31338833174565) (lf 117654187327552) (lf 31338833174565) (lf 31338833174565)) (lf 8707854107422429315212) (lf 139104597278908) (lf 1117009268907638868)) (node (node (lf 97318524510351) (lf 8707601870102859120652) (lf 97318524510351) (lf 97318524510351)) (lf 778315) (lf 3424565) (lf 112156629106704))))) (node (node (node (node (node (lf 1106053) (lf 1117009263874179088) (lf 1106053) (lf 1106053)) (node (lf 11745419407) (lf 1098975075497836556) (lf 11745419407) (lf 11745419407)) (lf 1728715) (lf 3211577)) (node (node (lf 900812293645844612) (lf 819749696624312364) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1007677) (lf 891802892078989348) (lf 1007677) (lf 1007677)) (lf 6912794663) (lf 3506545)) (node (node (lf 12282159251) (lf 963869282075672628) (lf 12282159251) (lf 12282159251)) (node (lf 6912794631) (lf 15838576696) (lf 6912794631) (lf 6912794631)) (lf 68727329300533) (lf 819754099167117364)) (node (node (lf 57727112241161) (lf 1135043453861691456) (lf 57727112241161) (lf 57727112241161)) (lf 1504253957554880526) (lf 3195139) (lf 1135024766928781398))) (node (node (node (lf 872488965) (lf 7895990182247599030312) (lf 872488965) (lf 872488965)) (node (lf 12282388627) (lf 891790796243009550) (lf 12282388627) (lf 12282388627)) (lf 6510338135) (lf 3195205)) (node (node (lf 112711552835717) (lf 9298122878036193493036) (lf 112711552835717) (lf 112711552835717)) (node (lf 499765) (lf 1098969576328593446) (lf 499765) (lf 499765)) (lf 128108407095464) (lf 3473789)) (node (node (lf 319523) (lf 963869282746941492) (lf 319523) (lf 319523)) (node (lf 12101460469257547055112) (lf 1044943972181147718) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 136905641205973) (lf 100066497396790)) (node (node (lf 1044928033423917192) (lf 9298276022413756923988) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 16309182611) (lf 3260681) (lf 810742494416699408))) (node (node (node (lf 11074183301) (lf 7822320299542938452008) (lf 11074183301) (lf 11074183301)) (node (lf 134702322573477) (lf 134150351650836) (lf 134702322573477) (lf 134702322573477)) (lf 1925349) (lf 3539279)) (node (node (lf 149534722326536) (lf 9297978763947629002798) (lf 149534722326536) (lf 149534722326536)) (node (lf 175926223028280) (lf 1441848) (lf 175926223028280) (lf 175926223028280)) (lf 130307900154029) (lf 6442999824)) (node (node (lf 125905692598437) (lf 918834385984782390) (lf 125905692598437) (lf 125905692598437)) (lf 1663051) (lf 2040023) (lf 117653516058659)) (node (node (lf 59926403915789) (lf 6125057697579801018376) (lf 59926403915789) (lf 59926403915789)) (lf 9003002017000365523092) (lf 3473693) (lf 98960341893136))) (node (node (node (lf 11208351879) (lf 783720899605282860) (lf 11208351879) (lf 11208351879)) (node (lf 100617260679318) (lf 747687701855387684) (lf 100617260679318) (lf 100617260679318)) (lf 7852564549) (lf 3514795)) (node (node (lf 14295670933) (lf 9150548926545760272430) (lf 14295670933) (lf 14295670933)) (node (lf 97926681115943859833552900) (lf 15570698344) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7852679219) (lf 92365419733032)) (node (node (lf 88859811120682653817520134) (lf 1117002666804314176) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 130305886871693) (lf 16712114409) (lf 112156629106723)) (node (node (lf 8707655931444491223180) (lf 936856483759947784) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 66526963769429) (lf 3375405) (lf 109955995140112)))) (node (node (node (node (lf 1597573) (lf 136347495694352) (lf 1597573) (lf 1597573)) (node (lf 97318457409704) (lf 936856484028383244) (lf 97318457409704) (lf 97318457409704)) (lf 6510321741) (lf 3473723)) (node (node (lf 11476787339) (lf 954857684640202796) (lf 11476787339) (lf 11476787339)) (node (lf 1007659) (lf 11006574628) (lf 1007659) (lf 1007659)) (lf 8121032805) (lf 3277173)) (node (node (lf 1220745) (lf 7527172400960118521908) (lf 1220745) (lf 1220745)) (node (lf 109964519030918) (lf 114362363347012) (lf 109964519030918) (lf 109964519030918)) (lf 112434676557187077582258228) (lf 900827139937992756)) (node (node (lf 57728185999369) (lf 1135017065582428232) (lf 57728185999369) (lf 57728185999369)) (lf 14027423944) (lf 3285391) (lf 138546787385379))) (node (node (node (lf 2483134469) (lf 810740296198815784) (lf 2483134469) (lf 2483134469)) (node (lf 31339638579237) (lf 114358739468302) (lf 31339638579237) (lf 31339638579237)) (lf 1585320401457348696) (lf 3342661)) (node (node (lf 918828891447050372) (lf 810743594733699118) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1024061) (lf 108862791794726) (lf 1024061) (lf 1024061)) (lf 15906726059) (lf 116561319460899)) (node (node (lf 1400995) (lf 9298276004821570879540) (lf 1400995) (lf 1400995)) (node (lf 110514274869385) (lf 127557308317784) (lf 110514274869385) (lf 110514274869385)) (lf 139104664461493) (lf 100066497658934)) (node (node (lf 3154485291) (lf 1135043453861691488) (lf 3154485291) (lf 3154485291)) (lf 64327403610181) (lf 3244301) (lf 963864884028997648))) (node (node (node (lf 1006706695) (lf 9150503887250951602216) (lf 1006706695) (lf 1006706695)) (node (lf 1098981675319574676) (lf 96767090032662) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 1990891) (lf 3359063)) (node (node (lf 14161207443) (lf 963865983540789294) (lf 14161207443) (lf 14161207443)) (node (lf 581699) (lf 114362498285638) (lf 581699) (lf 581699)) (lf 139104127393965) (lf 138549404860432)) (node (node (lf 99517413499013) (lf 9150539923744552026166) (lf 99517413499013) (lf 99517413499013)) (lf 13758980235) (lf 1990839) (lf 6442999872)) (node (node (lf 11068532865973856059404) (lf 747672308692598792) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 12617996333166656897094) (lf 3195173) (lf 963869282075574288))) (node (node (node (lf 13356032135) (lf 810742495222071340) (lf 13356032135) (lf 13356032135)) (node (lf 35737953558569) (lf 1044931881579905060) (lf 35737953558569) (lf 35737953558569)) (lf 16443580645) (lf 3228003)) (node (node (lf 47832446984211) (lf 9298276001523035996206) (lf 47832446984211) (lf 47832446984211)) (node (lf 117111478853765) (lf 107758045659192) (lf 117111478853765) (lf 117111478853765)) (lf 16443662515) (lf 819749701120606252)) (node (node (lf 100617059360903) (lf 112156629106752) (lf 100617059360903) (lf 100617059360903)) (lf 121510062301325) (lf 2072701) (lf 1117004870861127756)) (node (node (lf 1433647) (lf 114358336815112) (lf 1433647) (lf 1433647)) (lf 12691900407449987498056) (lf 3522861) (lf 6442975248)))) (node (node (node (node (lf 1597575) (lf 6641602578033813061672) (lf 1597575) (lf 1597575)) (node (lf 1466419) (lf 114358605250572) (lf 1466419) (lf 1466419)) (lf 761941) (lf 3375425)) (node (node (lf 1140957195) (lf 1135001672419377196) (lf 1140957195) (lf 1140957195)) (node (lf 1466539) (lf 882802295128490022) (lf 1466539) (lf 1466539)) (lf 66527500509225) (lf 3424633)) (node (node (lf 156136825323532) (lf 9298059832039456702516) (lf 156136825323532) (lf 156136825323532)) (node (lf 48933166964805) (lf 1098986069003272260) (lf 48933166964805) (lf 48933166964805)) (lf 136905641320661) (lf 963877534721294388)) (node (node (lf 128104984289447) (lf 963882476886474828) (lf 128104984289447) (lf 128104984289447)) (lf 14027423944) (lf 3350935) (lf 1135043456478969976))) (node (node (node (lf 4630814725) (lf 9150395800859894513704) (lf 4630814725) (lf 4630814725)) (node (lf 31339638464533) (lf 96766955814932) (lf 31339638464533) (lf 31339638464533)) (lf 193520556802136) (lf 3293511)) (node (node (lf 1140973575) (lf 9297969756748374245422) (lf 1140973575) (lf 1140973575)) (node (lf 138551150149804) (lf 134151559610406) (lf 138551150149804) (lf 138551150149804)) (lf 8389501029) (lf 98966985670672)) (node (node (lf 24741763391493) (lf 100062001102902) (lf 24741763391493) (lf 24741763391493)) (node (lf 128107132035269) (lf 15839395948) (lf 128107132035269) (lf 128107132035269)) (lf 9298276040563618513076) (lf 109955995140131)) (node (node (lf 11745468587) (lf 96766956363796) (lf 11745468587) (lf 11745468587)) (lf 102762974726248130400632900) (lf 3522833) (lf 819750793317302288))) (node (node (node (lf 2617434119) (lf 1116985074618466344) (lf 2617434119) (lf 2617434119)) (node (lf 1499191) (lf 10066788374) (lf 1499191) (lf 1499191)) (lf 1990819) (lf 3391835)) (node (node (lf 5704425491) (lf 900815589428756526) (lf 5704425491) (lf 5704425491)) (node (lf 1663171) (lf 13288996934) (lf 1663171) (lf 1663171)) (lf 1135037413930401964) (lf 819747502097350696)) (node (node (lf 8412526037914533249156) (lf 9298122883533751631926) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 59928551710789) (lf 66528306077785) (lf 138551552344128)) (node (node (lf 103915728511141) (lf 882802293115224072) (lf 103915728511141) (lf 103915728511141)) (lf 118211594469526) (lf 3326245) (lf 100059853537296))) (node (node (node (lf 9740205138888510980100) (lf 7896017206044386557996) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 66524816023605) (lf 891802890870915108) (lf 66524816023605) (lf 66524816023605)) (lf 15906676933) (lf 3309929)) (node (node (lf 1252047979033059334) (lf 7822239241346715402292) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 7822338331541218279556) (lf 1098987168514752568) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 68727597867123) (lf 94568939520044)) (node (node (lf 819747502366670982) (lf 116554675683392) (lf 819747502366670982) (lf 819747502366670982)) (lf 8117504253868195217548) (lf 139104664527069) (lf 116559172075604)) (node (node (lf 1360112928808026126) (lf 134149546344456) (lf 1360112928808026126) (lf 1360112928808026126)) (lf 761931) (lf 3506479) (lf 109957605818384)))) (node (node (node (node (lf 1335443) (lf 6715398561528040243240) (lf 1335443) (lf 1335443)) (node (lf 7717937171) (lf 96766553161742) (lf 7717937171) (lf 7717937171)) (lf 14832804045) (lf 3506497)) (node (node (lf 42334217707533) (lf 7896161321232462676012) (lf 42334217707533) (lf 42334217707533)) (node (lf 4362575917) (lf 11812519974) (lf 4362575917) (lf 4362575917)) (lf 128108474212521) (lf 3375485)) (node (node (lf 1237135) (lf 9150503893848021368884) (lf 1237135) (lf 1237135)) (node (lf 48933166964745) (lf 114362497564742) (lf 48933166964745) (lf 48933166964745)) (lf 134706483601589) (lf 107214464090164)) (node (node (lf 128104447385737) (lf 9298276018015710412876) (lf 128104447385737) (lf 128104447385737)) (lf 14430150867) (lf 3547567) (lf 963862685005709328))) (node (node (node (lf 13221568645) (lf 963862685005905960) (lf 13221568645) (lf 13221568645)) (node (lf 93089501971846011145191444) (lf 108861583835156) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 942183) (lf 3490125)) (node (node (lf 95667109314694) (lf 7822239238048180518958) (lf 95667109314694) (lf 95667109314694)) (node (lf 1441187619047702584) (lf 11811881016) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 68726792233005) (lf 112163272884240)) (node (node (lf 88255274414891845003001860) (lf 900819987475267638) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 936859236700815496) (lf 134155988795496) (lf 936859236700815496) (lf 936859236700815496)) (lf 9298276040562678857908) (lf 112163272884288)) (node (node (lf 15772016811) (lf 936825697433911304) (lf 15772016811) (lf 15772016811)) (lf 1098999269653364932) (lf 3277079) (lf 95663954444304))) (node (node (node (lf 10134560903) (lf 783720897457799212) (lf 10134560903) (lf 10134560903)) (node (lf 11437260579666835947558) (lf 13959872534) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 7047258181) (lf 3408225)) (node (node (lf 12147925139) (lf 9150503890549486485550) (lf 12147925139) (lf 12147925139)) (node (lf 97926681115943860034904130) (lf 127555160834136) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 24696946792) (lf 954870334661230632)) (node (node (lf 56628540153895) (lf 918844280247222336) (lf 56628540153895) (lf 56628540153895)) (lf 12249124504285601153036) (lf 1693419988130267192) (lf 1117002671837872200)) (node (node (lf 130304812916909) (lf 891787497708126216) (lf 130304812916909) (lf 130304812916909)) (lf 53332287348809) (lf 3309863) (lf 963870381587218448))) (node (node (node (lf 13490004103) (lf 819749694476828716) (lf 13490004103) (lf 13490004103)) (node (lf 11511308769138242388008) (lf 11006312484) (lf 11511308769138242388008) (lf 11511308769138242388008)) (lf 15369543845) (lf 3285391)) (node (node (lf 1237127) (lf 9297978767246163886132) (lf 1237127) (lf 1237127)) (node (lf 1630279) (lf 1703992) (lf 1630279) (lf 1630279)) (lf 68727597867061) (lf 954870335063883822)) (node (node (lf 22542605918217) (lf 1117010363385823296) (lf 22542605918217) (lf 22542605918217)) (lf 8707854109071898083468) (lf 139104060407996) (lf 1135023665269669972)) (node (node (lf 11879702699) (lf 936839991353720844) (lf 11879702699) (lf 11879702699)) (lf 680011) (lf 3359031) (lf 1117004865827602448))))))
set_option maxRecDepth 524288 in
private def p20301 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17f634c85fc8b2b1a8c2ca458d8d461632306c6a30c751006356840081971ab406545ff8d5a17fa0dac695036916b634e85ac8b071a6c2c144e98d1613a2222c6730889179633884448bb319bc22244018caa10022dcc6590801165632b84008523184414845918c1e0a422c6c60d052106d62f281b4819716e406540058b1a00122c5c58b0009160e2c1800488cb164400244618b2a00121a9c05b0bb1095616a8254827b119409e41c383161182097c12f038505d6096817482e704b40b942d785ae0d4a0abc12b02ad0556095815482e304b40b842f785a60bda17ec2d305f908ae098822a87530b641d44b51855e2d4217cc2d305f105de035817696e30b4c5d6448588462dc2132c36d05f107b607c802282cf1214093826502cd079e0f3829503d930361978ba089db0c8c2764c0b80c62e825fbc21316ba08522f0c6150bc119d60c28bf68933023c05f42658cea12620bbc12d04ca05da5ecc65f0c931a8c32444ed859a117c5ec43bd8bc60afa188c2cf0621033e2768409019e0ea21ddc3bd07750b9616682e49813049c0b34bf7824e12145fb43d5805201e2188c3cd061101b616a806d07aa0c42603c41f078530160d084a68cf31a7433c467f88ce0ed4288460b8d5a182c14845bf8b7e19fc2d34c0383fe0a6226ac46d09a9300622784dc8a730acc12543c9825a14e21e2c3c508060f2217dc2d305f5083e0f7820e89530ce42544bff808203aa21ec43d08722fde12e81668c6f2fdc31b4bfd80a601e2336c54108b118b634e866d0889164e2c9862c895311c425440af803202ba26ac4ad09a92f5e25684dc837f06fc14c462797ae189a5fac02d17e91766093848702cd01ee093825d02ce176434d85a300f52fee024811097f307740e9829897ef196c2ef4bf5859a119c1d782e497e701bc5d0447b89d611ec22c4bd987620b9233bcbf300aa19dc03c85a98cb616a2230c12508c1136629a822509b11776093818302ca2f6403c430b85aa0c2a29fc5dd061f19fc2df425580d20c3a128c2550526094229cc06f02ed136629f84490a71135e26c844709ad12fe2b58419013e2efc25f81cf0d4e17ae34285ea8bdf188c2f74bf3890612625f8c1af03f10eee1dd840897df02340544bed89d614da5f5c4eb08f614da09ec125005e071c09e4be9817e06e404681ea97cf12e459b46138522188c30946038d32180a5f2c1e503da06e40554be3811a02aa346c69d0d192f8609781b900452f7e167805b06112f762e9868f8cfe1a3a5edc22105312f665a685a297af1a742d24675969a19d2318c6310d36168a325c6990c952d262b58b4897ab1164278840897a700142e6869b0b052f460928b8502812f3e15d82c0979b0a8416146978d4a15842ccc5990d2d0b8e16682e297971a6c3184bc9824a04f22b8c56b0ae113b6276840888c308dc2308033027d2f1e13e85d90d3618125e2c5310af92f0e1a4840f06b902c60818120815b02b400480b097732ee42184bb585762ed25e0c52d0a3611625dfc2ad097e15d25dec2a30822109c5ddc43317730b145d4c6650cce187a5d3c4210a461602526c41909722d22510c4230afd28762be857f09d611d422c45898b4a161e00285890b0d0c4e0368ba882f3118409e404d82f20144026805514b901360bc805100a629340268a1c841b137425681ea809b013410082d5041a0c4a50ec2d502f20144027804d143a0c4c103820d8aa22e4a0bccba700a601545578ba700aa013c026812d023e2884100826502f106460c881d704192ede1148298976b0a8c1624bb38b9e181a329c2071725163e2c7865307d92e9e16a804d174d182633f860897630b4c095804b00452ebe1cf84088d230cb45d045938b261a425d6c47f00960be25d5c65b0c59173e34e85ce8baf0cc45d045978b2e175a5d4c2d5174f0f541894ba58cfe194a186c2d506192e8e096817697430b541874145828a008a5cfc3990781190e32186ad0cb92e7607080e500452e6e22785369733107c1e045a18852104c1c385a10c852e5e5c38432972b0b541894b93825a05e25c8c4b309c116be34a85ae971f1ab432145bb8cfe16ea33dc6950cf52e36275853497171a74313464f8d5a193a5c4c5c30cbd17a635185e88b43168432e8432970f1a8432f4b858c5a196c2ea4b8388460df25c0c6270d3a19425bfc5fd0d3217125bec4ff055215ca5bdc4ad09a52de62fe86990d492dde0db84cd028e0792341c5c90d51166e2cd868296c30aac5b04b6d854e2db25bac12f02620a625b9c1b703d12dc615a84cf0b012dbe24984e296a315ac5a84b6d8ad6107427f857296d70ae45a945e38c32170e35185c28b6b2d64160459d8b3a16d22c2c5850bc606d25b4c1430562078a2fdc6a30bf52d9e16b82d908112d961cd83d096c7034c27a83c296c3107425d857496bf08845aec1b705620a625adc41d02312d66350861896af07a45aac143042522ee15d82b911752d4e10c826096a310742b94b4f8b9a2d3634d85d88c430254061459f8b3e18822fcc59f0bf119ae2c2866b088917d634285f48be31ab42f84b4b873e0f0a5a4c4e10aea1a04350c6a30d412d1e15d82a1058a026c30f811b0b9316742e44b458136046c164c0c30b861a8c2d842c7885210ca140c2c905020b1a5a1c4130542046221bc34d06e910d621b83f30869) (ReplayFast.packedGroup 6 0x22cc5da86190d4218742cd8b5109ea15a4670c48909c5336e66d890899bf32f443c4cdb8546336c30c86a109b61c6c38f8b5109ea33762b4849b0cd9336e16282b90a9223ea2dac2b90b69336648482810c3a166c2704cd7883a046466acb5101a613d41e24cd3812a2e2a668c5c306e1195626d866c897f0a8c32a84bf0d560a24667c59f058933361108c90999702e40fc4cc985d2107408c80d30789106625c8418998f0ba4662c0e70789330e30c85c319831074631448185d6120265fc2e9078932f631e841d0d06318a65dc6190d42323265cc29703d532de0698b5a996b079c0f581b7042515162a28458992f027c0e74c8b8be2185a625c3470b29117e18c845e81bb00cc06e4a65881a312a1eac32307a9064e0c98a6480f7014c03d4b65884e2d92641c469192d30b60148c8296d70ac4616469588e22daa2b6c0370d2913a62b684e88b0b04a42c241b5825206d2640c2ab190130f61598c8a97170abc5c5433380c60cca5bec03716f9304e02d8c12982b105461e4bf5864a2fd2338c0350ce10c360cf8c1480df01bc1864cb3881e10ca640c41b190132c620d82c30bc63202613c2af083a170c3508119184e2d42657c2b301ce14c41274cad82d6099a655c29f057d32a620b8c6286e3106c1b84ca7844a2d72652c2210202328e6488207024132862138c9f882610c264ec22105622d7c5aa824a993709bc1404b6587b22d92648c10104cd322e292857a983b0a5c149814303c92ffe1588c1d04992f2e1518c1a9717107408d4483899e28821b8c09d02350d961b283710811117e016845f090601e419085a50b462e2c5e582e507ba322a06ec3b3047a0372057c041015e2ffa199c3331921326619c8c0a992f08f409f4c89800e2e820b3c25d02cd11ae23580371911325601b846b179132261718b8517910cae1958c88972f2e5c2ba467f8b2619fa649c473033a129a648c039010d323e20e82af0ae9323620e8574858310741604631879a18c25cdcb9b09a5189e0138626991701541844c8988ee0dac17c4c87862a129a642cbd105c5320e0288074978b10841598bc49903028408d4c7f81ce044263ec3e507ce1fe263dc2d905aa0f5a63cc2c30c07180c30d4c778962102263ac39f078131ce2078c4698e31474297845898df2e5419f4c6d8826318a635c41318c631a65c4843098cf10a4632c41318c62e2421945b7886a030c0e8c5b70cd107360e882850399318e155809b023531861ca837898bf2ae455f832513a931761cd84009283250448a827111e5250613b82691281316e2f881f298b3019c0b84c5789262b9a2fcc1f90bf20e22613c0d3184d106620c857498ab13c41d44c538d2e2d42628c5250499313e2f881f8989b10341f3842c98970f9c1dc465588321952624c50916f1311e1a4835e988b14942be43d181da0f420b7c16f04cd310e23285e4988313d45a84c3f8926095c0ad827302e62a9261ec2a90a1215ca61dc133096607aa61ccb590ae530de0b6826685830b0430acb590ae90d6e30a835a986b124c2b14b7985522de42b94c3387460342326c5cb0c9930c61578c2f883a12cc2ba4c2d82860932615c59b09c530a61cf83d6984f13d41274c2582b6097a611c3490711308627e84ff1221307e1f0843496f32de41214c1d852e079260dc41509fa15ca60cc4fd16a10f4e18083d286bb30641ae45f98bf2191a60cc6110b8d185630a86a88ccf0efc0248666982f05ac104463180a60c7c24380790c620c2260ac473066b00f40aa430f866a0c3a5a2cb7704722d12609c48702c9194e03386528c4f013403c44ed8b1a17cc0fc43d580520f5431384ec8ce30ed433843a780ce0e9a608c60b0c2e0b125d6c47f1759303e277822a977f05d45af8ba2976711fc02582fc975b012c17d4265865609925c0c471066e099231ac04b0c69099602282648c6b064c31a4a4d88e22932348c06f0d212dde11c8b7696fb11ac1714b7788d204fa5b5c337094d2d86073824e968b2ecc13e4a6f86620952532c06b0c69293619682f89493015c12e8c088d5b11f40ab46a385622dca34ec0e7169503f607e80d08d3711cc0aa46998c5e165c09f469588d62f245c282e48c6b11cc5d1817502ae2d7c0aa458f88fe055a02cc059079a163c31a437f807e0ce4043437986f210141bf468b9016203c1ec8806874f081c0ba4311874e13cc068405980b20c42342c3cd149119de2f5859087e3088412542e187e22e04170467580ae19d2339c4010b8119c623382e48cdf066403080868ccb1994536465b832a018432d430f80c60c32078c34f01250016078830f0009177e23285de8c6f18dc1a9466788ee0be2332ca6f030a299232dc20102e9033e5b380ce8bbb014c2ee4321864219da03dc18300f519662b58a4c8caf0aac5a244bf855a12fa132c2d304c910f602b843c88f70b4c23d4179824a05e232ac56b177d04ee092813a828304940a04139824a04e209fc125027d0b7e16682de85c30b3417042e7859a0b9a322c26916d505a6093816886130b3c1844165824e059231fc20b16ed18f62b58b608c4715ac5be45738ad615ca2bac56b0ae9172e31185ca8b6f188c2db45b98cce16e231dc6670cc918e633386448c2b199c31f44618c2a11822d5c6150b55119632d84648c231a1431e460f8d0a18e22d9c6850b65)) (q (ReplayFast.packedGroup 6 0x20a2696c24916b519466968bb501a60a8c32886189a5b2ed467886170c3217c42e186a103f206b45824c2f828607aa582c2b1054631041288143042630bc5824d2b84260bac5634d29821e0942645c2bb03f6322c5da4d278c320b12692c2b10532092c0a78be09a47054429482509a4333044434d1f81f230ca68ec301070d32ee66088988d4f17fc2f8815b04de32ea2dcc1ff0b721a9a68cc159024202cc0fb45b98b72344e65e889294c7088c5ae45b9856216e41108ca51a2516e6531874d0ea22d7411284db08b2054415885b919b306dc49b85530162040c10382031a3607942668392890302f42404c3f829e038c1284a638ca624dc26e844f088e298c61f84a11a3130fe468884104263362531c9371306154c0818c3f010a31fc4bb853509fa2c24531825d156d30fe4c188d11082129461f4d1b9562297c12e8afe9a33021468bc143034d316650f8c591529345605c841d0cad330e6488101198605d2689cc9102020a6409081b91a23019c05f4d0f8d062d42686c5eb0b8d3396059812085d73394175885699cb09ec13789589977309414681f298b70dc44a34b7b86e2237234cc5c305622d5a328c5c316b514160a881ea897f0aec5da81af18b6185a1f7c8eb197622a217ec0bf02410bae138883a8493178c16241ff8d4e07fc17e82a3097e33c416286190d421064124821105d63432124c2b107de0dcc1098143054633c416286190b8608942a98085049232dc12842498492040c08843ef85622dd41518cf1058a18643508c27158e07141518419062a08942a983cb15ca1a64575855b12b2266c1f7826f198e194442b89a30b9e050c282813b14e51a6611282970562339412384ad03c912fe67c82110d321aac2cf8bb510ce12fc25d82eb15d11a6656382a308320bac57484bb115209ec5e5881d114202140808c7e85d70c5426b8b7b08b611e4175846d0d3133e611082b106e5339620c84f508f615c42b984b708162d9c22c815108de1a62381c8670e06221a669c41f16cd330e033812085fb1a9c0ff82fc8ca7194c5c98c3980d60482615ccbd10cd2d5e5828b37852e309a582ccd303d1137e05c8388873b06b414c42fd99ca0bf45bd82110546152467882c50c321a8420a841915d212ec44e84df0ad10bf615182fd09121524678839d05891c0e0ad826f15290bf62b4851905f90dce6618298868b2d5c12842fd8a8e0ac45ba82a309ea14ac17e84590e062d9c5da840b18710bf615884ad037612c414c82fd0446091c1d481eb08120dcc1b783448cff32f4454449f852e0a5412644818176008a20ac4f50a5610521c0c4a10ad107fe3538381062a2cdc1aa867f03fe116c1758c2b194a2c1468682150296127c2404c2b85d6116c1aa831519f107fe59b84db0702134c615845508ae153c275854d1a1a085410181ff1a060e0c090808504a22e5407c8149033a0d0c1a0802306c20db40494d0d95d22b1c25d888704e222a2582c47908da2c1267cc47d08de2c1634c821504021a2604281a6882b15c42b984bb082a228233fccf90d4d19c633f867089bf0a8c24484a1198e343425d84df0d021a24350859f160a15d464d841512993436443881d073a326a680c2b905891a665398ac7159a2b9c5be803703161a6267cc54109b60e046158ce5893614a42b44c2b854630ac22c86f916ce12ec2058b48985732f437b4b378702135c1c982a30cb22cdc25d889c8d6715d42eccccf0d5516e62948cdc85fb0e4c1a28cf905f913461118022873b30ac30e438189a206dc158838108961134266815103ca07ac10180a7014a04840f6838381fe04821c0c4db19ca082c1018201070212cc151841d16910e060e281ef054615ac5af8b5d1a12085c16582d50d661cc437482b904de326c20e8b0715f228ac55486170c3e12d425b8381016a0e0c0af860b016216e40da8783073a1762672c2a319ca12cc5af8d090e62138415c8ccf0d1133960db82b103ca050c6528d090dd21cc41378ac689a3136c680820319ca13440ed84751a0f340c1284ce599fe06dc1588ce51a16054423781eb1a0e0942685c4db1a113396680820307263392684c2b116ba2dd4112845899ff0a8c67f4ce582420c4c6724d0189b606dc1588d0109a211d40a8825103c6341e0208d0597c6340e08581209a0306dc15882a303ca04ac0a88b5d044a116467fc6590ed933f63088c4699f713d41294cf9868a001c01f8b95068533de2ce861e825f0d341a7812e8d37010c34d4cf1857633c267ac067174533ce2f1828099e30ae44614cef844a0a624c9c371132533b6224855299d732e41294ce985322dd40dd845899cf0dc44264ce5821a0d0a66dc05d024133660ad8a9e868b0d1419e8063172905c6030817099af0e4c56e4cc9811e04ba661c1bb09b92c16428881d082a12ec2ba46a799b62c143534cbb99862ed2582c4b3121224b44958cd919be12cc1518b05197622ca582c27111f61c6c38f8b0508da12b45f3c54f08b11a9e4968cdb1256337c48482a30d4e22cc5da86190b861a8460d89230546106448e82e919ad1a9e48482a317ce2c142448cc918561a9a664c48918362d4449184f51992338e61585c6960b2c1413d8271106a23ec105816b010a06a2582cb05158e124c105883497cf24741c98be699b7336c4964cbb99762ed266dc90919b6) (q (ReplayFast.packedGroup 6 0x3382695c2b104a2093c0a784d09a4f056c1398a949a4b019c0ba43a782ee0e9c090413982722832688c49109c50ea61d484088b3b16742fb4cf7855e339c3418cf6848b091414c45b18b62084a67dc0d30221327655489d3031229aa2d8c5b1011e1d443298c9d044205b406f8cfa8d030ea463b45b1828632ec157841d068a2d242d886810966138c24481a700e2043c06380950ce50d1615783449a0300e40f14cfb85620a6469280e317c133460308ba29977023c4c24c37821230da65cc3af15e132be0768120994b2d6c5a880d319f530be68180b303f12d56151857294470dc4631889c936b14ac3c1c0e704a11a8e65489a48ce70ac465c824a827303044f240d1853e3402047c08f027203441598525187a15f4211867309ab13542b446738a4a0acc2be84230726151c26d840b187a2f1461f84cb0d4634243bc87830eda0a841cd809d06e20d2421589b50ce50346047854901a2256c15c8139011e0a845118d2711561e543c885c3197632a44d2852b078a094423f86549447034409c87950f22023c50eca631a1614a46918c3f1a7504e60478549027126ee1248118827304e4047898f97ae30f2351c0ab00360074336413999e2023c06888ed02721a8a0a5c52902960942351c8ab035e026c15082c5168e186420b85c30bd2269465d81c90a56345a09cccf101a2256c06882a1058a185c30c85f10b860dc44ce86a30272025408d8417134a14ac1288cbf078a050c4c7836d14462162351c0d301ce046420b89a48273348c3ca87910272131c33643ef96aa07aa09cc2b111da02e40fc81fb035a30bc351408f8272329409c808f07dd0fd61248370811f0884159810119220a64090808f1a210fbe09c822101a223b415082bb1a620b141588617053217c40d68cd087a32d9c50e42eb9952214209cc13901a20bac1e883ef01a204e417583d105660fd40588d030aa6089428e824e87eb080c56343d192b626bc45588d7057209c465586170c321874615864f0b86166c10184eb0a9a318c2718121161226ac1f983f50aae0f421f7c2b307de34ac65782a116ea0a640d68d390c320b1415c8731110e26ec04d85c70bd60724099824b01be038c69dc4811a0534e615085c30bd232ec4dd824b04e204cc454809b03910fbe1508d3918b609c41f74d398542171c2e185eb0c320b1414482b9128e221c64bc4bd192d34ae2118ca709861324695414982920942695c22502622d9c22c4ca788460acc2c084db194d32ee06980e70232045420b809b114107b61c1812116ce07b2653c2b316ea2d9c63842eb827232ec65382b109060bac1058cd6994f0ac409c8cbb0906329c1c98abc9977034409c895b135e09c45638ca7994e30aa09cc13901a2084467888d7054209245e28ac7137609c44548ca9134526ee4438ca91299235e4ad8b05135d1dae211842119751d9e2988cbe841b027416441399a56050c0bd82a1056233c40688653041a2f1424181390ece266c1f7809d0b8e16cc06180b30162340c46b476784e2092462d4139854233c415f86170c32170c1b88b7b18b6264c3b3876b082e046c09c8aa8841b194c1508cf112b61e3c3c989af11da09c45e786170c322b1c55485c30272283408d8bf90816105c11289a509ba154c1cf8c768273058453f89bb056207141168095012e026409c85cd0b06086c30581ad041934de1098ac69a6b06cc0fc4d3382d63242698c8ed11560aec0d782c50c2e17c4668c101192204840ac80b303e532c61508cb099770a844c98371195222725d8c2a106e11a8e42c815b11d90fbe1b8899a81a3034465283ee81a332f42b7822d03fe0e5465d86a307de0a8c37c86f7110e0ae420e82c50c32170c3508cd1171604645a88575113a025406984f5096609441bc814b0292034417d8481083e0e0c1bd834f176132ee2b7822d03fe1a8c65d8395054632f44438a231039347e30e82be81a3088c07c8d1f01a22eb4697c403080e0df2690c0e70446347a68bc13304a132ee151893f19760ae41244a2380e60ae41378a2313c202cc67fc10d024133e609884d099ef10644264ce1812a15d465bc68317151a8e1f786a3194a0ae453181b705620a8c3978731083a2d7426d82250cb22d2422c8947096605440f581e5014e0294101838300451a8e1f78b5f05460b1430c83ef196e1a842e1841d171615d404a84b30d4532de15182c50c321a842e182a3188232dc2b783ef16ba0894615822d03fe348c12881d903b6136c684839519fe0b4c1bc4c2b840602c42a943458d42170c158841d184e2d6c5c58b510aea0a5c069809509ea0d125c9c1bb0531294615881510a520932511c26f00e60afc381ccf70189194607f81ec882b017404343ef8ca20fbc1108c910202056409080b3191630aa1f7ccf10ca2084415182c51446186430e80b30b8617a4350859b0242043407f810b1a422e4c1f78415185609440998a510e06207467081a894471944108856f045a07fc5118c2a94a312ec0d781ca944733c415182c50c32170c690839514462af408f8a5104ba322a1f7c21107de2c161388ac68ca333e4328434589660d12328c651016604840858cf105620a8c16286190b861a846208b05052e093a46bc553044a092a328c65319e215bc11681ff0546194446b82c50c3a16cc2cd80c509c601c403984891a2e) (ReplayFast.packedGroup 6 0x19b42388c608a4f31e432244958ea21d344b789770cda0bc429383c686ff004448482b9058618642e185b919b2244c1ca891d00e612541bc8afd13c2017c1bf45178a4e145c01a4c2596c62d42047c5c505360044289808f125a23b44ad8985057a086415f86170bfe3092047c5c500220adc14d8213011d336e46888eb19e20afc380cb5916d9023e20e81c50022144c0478701126e33c415f86190b861a8462d8b5b171630ec2ba8b5101a602544a684b309ea0f1c66d81e68e03023c20e856b0022144c10c8653152a049c0ae815b0e02234467882bf0c2e186430585c30d422d6c5c5857501aa036404b84ab0369023e008808f11f5345e5ad8a7f1a2b08f45a84cfd8a4e15a261dc2a7082e036c08c46a3914225dc67e86a28ae30aa42b88c3b048107b604a80a7014a030c05981ec9893107406d8c489a1f0e5455e4a9b91262a6c4c14d078c3233d262cccd90d06106254dc4ff153505c611a80950966182c0d681e8811f00442898909116633c415182c302b6186462c8a950b8602cc0b8808f1715171600885c51a0e300c2c8c0110b21341e2e28011106a20ec42082691a6d336e17982f102ad171600885c50c96300e601820309e60484623c0f90455171600882130b8928d611e8a348b1f012c2c74be58b861a845ad823b16a12dfe005822a945304d453f4a0585461ab662382be8c9700442e2c513158d164641a8841107609a456345138a2623ec13a89368a2709ac13789088a1f2dfc121443b819a0bf600c801305f90e760f481e500861ab20e6c2d905a60efa0e5c5130876143a0b7ca0b13c2030451440b5853e072a047cd39143d00d626d84588023023c2c8801102de05ec449809b0ea22f941598b75178a25dc65485c70bd600d40a4857b073a12cc11181cd090204cc683403582de023c4498be5178a25dc65485c50c96171c2d985c10c9e105c04d874f0e9613d429289830cae031c05980b5016e02c44be842b07ba0e6c1e783b707720c0401a80d70b1100460b7808f1126026c3a8859117ca0acc5ba8a0502de023c2c88be5126e085442088930136336c15985250afa00442118d0e940b08840df8c710739273e1c980ad139e2812517c09b141109365178a17018227ba023c24f008e0932318c631157d343e1c98a049a1b007400780a89a0b0acc29884210b010f1e20f837d080e0f1a0aac155007a092a67ec5e3195533d615c82be998311cc2378250889f113c2a94c45873e17b61748b9889a711d4269415382a609420aac24b0bda05525f2c08f02de224c65e8984840b08141334109873e107c17483be80232f9400841078212041c011406b975e01ac1044c1d844234ca5f2c04100860942008cbef015200440de8baf974608225a3c2b31889288620f8bae939f026c04e889c9367108c51084c307a1238614f82c48ed31da43b680228bdb092c23e824e825f04bc14c45e780e203122c8cc1d05662f940b788e104223304155809b035e179c4e782171366160425981cf0bda17ac2e48c6307f233d415d8590936706bc04d82ab0816108c5a380ad136633d21cec39d139d23860b78867013630741598be5178a15ec2be88e10966102c2118ca902c62372621cd0d039d058e67e85c68293038c0a4416182c6058462145e7855617042f381151a0a07224e7c2ab049a093c09980d3139e0452682c0d31a2d33d610b82210c160af449b4be5983a330404788d10a6225dc20b8be4998305bc04788928d4733043514c4796b22d4260ec16f011e26144688d1511252f9605c86568b13162403c4a9b9a1e33024e8c1590345273e68681c8938f32f4443418b83162a6a308c09b115516c64e789c7031627422bbc5c70bd607320b7c16f028616c40478577090a09444b780d30836027467085c70c222f942598c4697cb16c42bb848502de050c128849f187e0ac468281ea8b3b06dc10581e48aef16c42bb82b1090515de04785b10e9a0ac42ce84c50aee0f422cec08f12de02740b785b10a6225dc20b81430562167412580d301c633845f285c7041616cc0ba88d08b3b0274047816f0442307449b820b11a20af46668371050a02e4061859d03f133362e381db8b6605d605c80c282df05bc0ba808f0b62298c0db874d0ea20ac46668c3f0902340c1c182511a56076c0ec8093080a1602666c5b10ea214bc6854175842605be0ba8b5f19990416082816e999b023c49b88410b6205d46668cdb99ea260a666c74d0ea2298c0db8525187e120466d820882eb16c4047884111a205d4666893702b62a5413989830a4a12141c98a989a7303044ea4d018562053c6804d31856214bc265857a99eb09cc5634ce1813a045a66cc2af06e1310665d85cb0d56310265dc0d30b170abc5ad41b5836a162a50ec10d14a516c665d85b1143a33646708cda99b316c41008a1d999a16c404787510562342c224815119b21d343a88a1c99b72d7c5df8c3999ea30e2652c22104cd017e02f8cda96d30abc65245b18b6234e40ba8d3b056208845c98b6b0286023c3a6875116d234c40d54d3b8ca634e20bac17500ce30e269cc08f1a72333449b4d398b6234e40a181a316d3050c65d82b1021e2da41254d39811e2104468815b0b622a7a698c4eb08de1162670c14305620abc5b48b6b049613d40698b510d062d6a5b4c41d055e0a5c60e8b690966)))) (q (q (ReplayFast.packedGroup 6 0xb2448482eb11f50b2633b82eb059119de4c1826d126d195604e891c8c632e2c49644a3810a128a308c455004208aa117c1e3045e068a2c3c59d0af615fc0a384ef0c2103de153858681eb12d40b0400181ee000407a43f585420fd2300c277138e26ba2dccb5b16a2034c2dc45f398761a0c60a45018a0225ba2e0c09d02e916f616285e31875161e61d89928a1f0044484896f054e140604e8383999a0dc21b3c12b025a06921b2c01d001e1db4055809d14110d8e06d850e845f00e40554115846a2d42014c02906fe08bc08a423f8432098412f80ed00ae048405980c50186025c04c823f01aa161c2c485bd092203cc1f18562847f0a9c08c8243047e0fdc1f9850117920e1c2e68b4d182508be008889310f20a9c37b86f9045e136c5cd888705720afc30c861d0b86166c61d876b11422f045c8857885d709a4138892a859309dc4ac41db80e2031a021c10119c900a6014809b1082004441a8115042a010c41d82b904d232ac30c861d059216cc0d680c301660e0c5d7404386fe04540148011106a076c21188410dd21b942a484db10ae2f9c13b84c9050215e430c8bc10b860baa020c1a90cd900a608a8041015a28bc056809b03de0e4c101820113fe340c1c1812113f6282c0868a17137e00a402180b1172a284a021c31f090e1772020c36306fe010c04d811506ca0d9c2e0801100822c144954041857209a46558a010c2e17fc32280ed008204822e0c01111f62564224c277158d0d9e0088909126e260c1368ac686cb108c04d801103520d945b384db0a82116400d800d0e361cbc054826914010d960d487510e9a19521b1c11506fe108c021809b0b82080c6818383016204842a98b95021a112427584f10af20d94204836706c60cfc25189f9142e26fc4fd8a0f1432013c1ea45eb862a0e522e0c11506fe108c021809b002206a42e08b670406080426d866d024204ac38d874d0e5e04340d3826909420e5450545c186fe06a408a8d0d0a8200d400d800d015106a621181a880832fbc08f80410b81010e08a85eb0136010c50445eb822a08ce10181cf82020482021c16b0086305c0e78bee808705ac14b81bd195a02a4086804283b7026c155884d19ce106c25e8162835313242908578822b045443388930576004443c8211045e2f340ed86170c3a02642f885b3017203140fb815900e220746878abd143e06a408f8331149e18c455d422f9126278413b85491151076e08a886711260aec5e681db0c39073e04080438086068a0e4c5230af10456108837f0022045441a80111166242404d82ab039208bc47d8271125602e40d782bb01360aac008823303f232a43b585f3124617a429181cf096615e2117c2bb0556040409080b30466318c1fc82c50c2e18642f88a22839306bc15d8a011956185c30c85f10bd208bc0e4812102660404086865303450456108811511a22b1c2efc27704d223ac2a488c28b8300e408842c98136170c2ef83f918c50456108811506fd08ce04d82c88463001c05f422f81662fbc0f980430072274208ac1af01360aac11782bb057a1d3449b823106e204544b789b305260404648812102b202cc0fb85f30bd2072411b8ac6846308bc15d82bd126e1d340d7809b055617042e385f10bd6073c25e896f13660a4c0808d19192108be0d7809b055608bc631811507f2177c2f986010c3207e4059812101da040411882bf16a624da117c1af0b82171c2f885eb185e07241178237046626e43054231846e08c433b81c8845f28dc4db82a5045d1846210853a8bbf0aac2e185e90b1a045411981c88b8b016c2ef8c128b7313d45a5437f86fe22ac4c282ab002224b430882b70b8a26bc13b82810c2e18642ff85c318c60fe45cd895b0b72086415c86451412182c07681ad02420a645f78b7f89e62dfa5cdc101158e192c09045c585560044496854912b609a42e286170c3218742ff85c30b66045406980c700e2044454dc0ed0c89288e0d782bb03e616340ac82171921278644382691125271e1578be48d47089c656467f857632aa325c20304210dfe1bf841d0c962a6c33f82770c462d641408d128c970dfc2a4864b055e10742b58011056e344c4e382b90502086430b86191892182c2e186a10d4606b45ad8a2316a2107c14c80d309ea0f0c46bc3a3074208aa325cd1304d2271a2e2c2b9195516e66018210845f17042e3860b0bd60a3411781c888c3035406c84608b2311d45cd41fb88f200f40ab41f783f60a240fb437f8022337a0f6c2c91715023e00885c5011e20d442c883b108209a40f685b9042507b62c8808f8b8a0a6c008808f0a260adc1bf892d12b6261410c82b9057e185c2ff81ed040632bc13041ed930a256c15c82bf0c32170c1b8899d002224b461d89a5083e18742d98791157a07b41ca8a01062a0ba404c8abf15720b842aa88d686ff171400882b70a26023c14d829306fe23ec3978731126e192c5fc81df050218642e186a118b62d6c61d8b5101a6253427a83c7083e0bc41e183a100690dfe2e2829b011e004428982b70c960a4c5fc81df06fe16e610c8011056e075c0ef829317f20a6c6248a0d14fe02742dc8b5b01a608f45848b510d56167c67a84db09d6125461545b985262fe4506809d03be0a6c2e185cb0c321aac67a8b6d16a21d443a6896f130613d426d856919ba) (ReplayFast.packedGroup 6 0x2e10581b70ea21d344c282b50532002c2a483d10b0d06ae00280290416076c0d5856f036106ae01480050be6082c66b83550d06075c0d5877683af00a4002856f03b60a8c00881dd03ae0a4c69982c9005200141058ac683bb082c2a4854102e2143c15c872f0e6200d20b8c20b02e1076e01480050022242433b896f041617cc0d5897683af06dc14c863f09e600d20d5c5f3083a0a9c5a48add096e0e54042831505d227745668ae505be00b431782e10b562db43138cb682e3051c24e81a50356081c67f4005800a00a40b882b510b2004441a82a7108220a467b8bb50be6186442885c30d422e2c5ad8c8d16a2025406984b309ea07566038407022905c6002884110520aec0088835054e00a4109817110b2120c67385c30bc21864426883a82e30aec1538171176903de048811481eb34545ad4005805203dc15a8011000a03d4484892d036307fc0bcc39515b903d601480f7000a03d415a829b02f233c428741798a9210ec56382bb04ee23aa07ac29b11a2140415a85610ca60ad44c2801106c60ad44c2801101ea2f5c2a089850e9a1d440f381470cda0d3408a89770a7a14241c0839515b503d604a81e11716068c2e385b303b5001607b8029056a0a6c00880051166242449682bb03fe0b1448986190c3a1a842cd84e316a2122424884f50ad224aa002c0f70052075c15a829b000a03d40bc8cf1058a18642e186a109da0dc468b899c82f3261433b896e81eb001407b802903be077415a829b002205e40d88cf1058a185c30c85ff0b861a8461d85cb01ea269408a81d3869a137207ac011059210740ea8b8b16b62d443118c8d0432097c04b809901aa141c27d878b0f1203d2002c02901ee0ad400241b18a92150467884dd088e0d3408a853d07020e541bc82fb0012001c05f812101da06b44ad85f3129906b6134852682f303dc01481df03ba0ad414d81c5002223444c28005083a24dc10c82bd035a260c16484ff03a62de408d80d501b2025c0bc41ad930a151c2a0897d09ba111c1a6811512ee14f4284838112ca0c2c1ca83011645045620f837d03620dea07bc21b054204540148011035a03dc1c188b281ef0a8407b8b7b0bbe33ca07bc2bb08920a84148842101ee171c2e185b30c320afc13485e10b82251a2f0c2a10576170c30c82bf04ee171c2d985490b82266a224c44911ba19dc47645cb91da2db4475444985760a84162861902e2170c1b8899c835b086c08a80290892120c008892d11660aec15082c50c2e18642f885c30d4218c46468095096607a40d68cca8ae30d3437b8b9282e315ac30c86a10b86185c5c58b5b16a205c464644498052120c10d844919e20a8408a850f858a186456384ed84d2271c4ad444984360454014854909da112447544ed8a92120c15d843b85420b1456386010c31086e10d850f11a1086e08a80290906086a10ec2a70439086e46880b90ae226142b588d1126e0af4008890904320a9c27681ad08760a644c184ff144a086c5754571890615864c28011121215241b1c98309fe1db210ec363187506ce24584e2822b04540148011036608721c1c6550706247224ac3dd0ac1087648482a111660aec16286190b860dc4241891c83670454014821d03650b5e04882d6843b0a9c10e85df050218642e1848316f508761538483043a03dc210829087a313142658be685232dd41e8857e843b0aec124421b981e006600c8013017d06ce0148115054e06cc1b8848312dd07d62f381108367045401488d10b8e16cc24185c112dd04a62f0867c822b00443b58115125a22cc48488fb055e0af40ff82c5122618642e18631012e02641578011121223ec45982bd058a18643508c8d096a12dc30e859b0c2e17c42b5871d0e32138c248892b087606b430581f5043a086c0b041158ed60044153811511da26144ad82bd058a185c30c85f10bfe170c61d8371134a267420f82bd0c8a03b409080b303f206b414c88d718ee137208ac76b0ad60a9c01481c5002204541648cdb03a62e2c5ad8095012e026406a81d504320af40bc82c50c2e18642ff860b0bf61a8412f8129035a06cc2b88b6d0a0e13ec3c5816082f30864153874b0e9e260c27f8b6d0d3e1a942ff85fd0b32097c13082410abe015c5e9817883ab2564380886683a70a9c2e185cb0c321aac5e78b6d130504562b582a7002210ec0d681d50376074c08a85c30b921864433821905220ae444341158be615ac153837116b6034c24a8cf1058a185c30c860b0d420452443c2bd11a1219e4618bb5126d213613482be8877150414c843b04551dae0088005125a22cc48482af057607fc16289130c3a166c2a48d111255001615382570a92153c0808121016600144768985135e09dc5e786190c3a170c2d98c3b06e226944ce841f0c422f5c26e84b115fe0df40d8c2e90729001615380110be6001427f8b6d0d521aac2e4859f16b606c41b88b7b176a25ba0d8c0d30ed62c2413b823712ee2a4c65f819d12ca124459f4005854e23ac3c5878913060aec5da8c8b0c2e18642f885c30c0207e45c58b5b14ae06c404c80d500ae001240ec299001718440db84db09e61164115863f028e006400580ab03c50f4626283d08edb2bac275876b89ba111c29b46f98966079a37bc8d708111a0e66987788cef0abc62c42eb856a133c1ce84848593)) (q (ReplayFast.packedGroup 6 0x2c1c53f8767006e04d417286290c5619ec347850b088213041aa83970ca905ce09a8a7d14ea0ebc53c412588b615540b98c3d0402212c1378549024908065818b0915e229fc3b380370396164c1724173922e072417581a9122221c4487815f897a17f2092c943187a23ca08ec49d08e211b4239849b08b6159c244811d053615240928831103a09bc47941258a92159c24d847308da11c424e8489023a0a6c092883904d22bc45838a7f097212ec23541258a92159c24d847308da11c424e8489023a0a6c22d8275158e2bc45848b0714fe0b3427d84b9096a04945be86250cd605cc554815f093e0f2c3c74173840205ca24fc17f090e27941878af88537116c2a48739107a240439b893104d62bc45848b0714fe13ec25c84b516fa1894335815f05362aa208ec78904a2034c24f89b512c2107415785fd0976222c15881eb012a338c08e481d95e22c1c53f84b9097600dc642478984a2034c4da878905720a8c696424984922d0a3fac76716051e263c4841116861e562e187938cbe0b1a3c7c5490a8e24f23c5c3d919411e2649f898b044217f452884bb11311db66688ab28ed72ca403683c914c20974559476799722c223a5c49b08e21d2a3a7c5c30b151d2e581872f15e11cc62388473151e2a142f08325061e2732397c317064a27946058af88e030c5c57b8a39075e1c0238ecaaf062e2aaa38cc39516651c0611e89248df3185434183af13ee2a4c0c48b088d071a0c4f4406f80de27340be89e480df32744f4806f062e27b22fec5fd16811bde08783c48dcf062453846e397560b9a351c5e1155e05f457c4697883e0efa33ec037075e08e433e4683950a0624578467d97a20b9a32aca8b167208e457f463f960e2a440be8ab48c63152c1e4461596061846547818913e5180e5c282e68c030f941cb8b328bfb2cec1d78b1a8bcf0f9458c45e397ba072a08bc41318d2045a2f0ca89062e2a122efc2b1028633aa2b2c49304e615922ecc22116c1172e34b8b548b8b0a8c25d861511c1170616385bf89c2166c33140418392130c02045b18a26307a2c6c4c90a5a16022c3c42707c210c22bec2a7023115ee2cf82808aef106c670457181ce1d9a22fc05508bd143e150850e85d70ad417540338066320a2b0c411172d0ef615083bc8a1f0aac287453f8a7e1d6c1ec87588a7f0f7c1f28774877b0ef408d40fd81be03f2293cb3703d1148632f8432880b101c20283c28a2b10d4289cba90501143e15788968a03104c32b44f38542046a07ec3a501f903ce2df80f289db1044206897a87530acc63885808447088c11283a8834704ac0d144d192c60fac4bf40fd844603f2257c2b119d1068e09681a28947170c640441584ba2d120c7c03d08290636251818f095e06040c685b0831f128c0c781850b6112be4e4818714cd128e25184af02fa06242d844af954a05fc4f144a394f629a40c189ca892f047c0884483852e0a54129444982a211bc5ff437f86fe25fc1f3897480cf040c1eb406580ca019c652443b96ea134414c4329892e0ca21e8cb5905010f3e63e880707d61fd21d3c06500ba04421c1c2a30bb22d521c0c38112f20f944b3438187d60f9c4b0437f87c20f644bc43658c7610d2131c427079d097e22a85528027004c00380ea846732042f188e0839310840e4422f814212f42bb8c8082af055c090421d855e170c3508b8b191a025437c41db8a0608720d6c1351211055e14c80cd84c6033209cc1391455023e15c81ac800b00140bd8233011e0e9c54f8ac702f605f40c28a7306fe2b9a047c00502f608cc008822f0a8e1524289829b011e15bc15a82eb03b6055c54a825f14d9023e2a4808e84630024118408f800a05ec047415782ae0d94336437f88e612920abc44717262dfc0ab437b96ce2f521b1c27504f2260a119c00502f608bc109823306c50d96007815686c700140bd8011011e0ad460142eb899614842bd42e186820e5216fc48109b906960d284a3034508be0028011045e144c0bd82a5842a2b1a14dcc391745097e0c0817f158227541878567021a043c55d8ac5157e293c51b83cd047a249a117c00502f60dfc117823f052604046518cc2847f2dd44d9422f800a05ec10a89ce819b033410dc4f3045507fe21083be83cf03ec35141e18a562d820b4c53f02d107762578cc883af0a7412140ef854615d2014c1af054a1632005c2b509050016005884105421ba43728011106a00a4077885704ee001441d8cf50c32170c3508ce718762db4428885908420ad42428571178100160058841002220d4077885704ee001401481b704660a0456e861907261a841758b6d10b103be005800510820a843718011106a1b9c0f785490a8e20ec42a82b9043209a421581ad057e03b407786170c3a04845c785ff0b6602cc1c5825f018a030c01380970b8906ae10c82b919ea180c12f4171856a14542be400b805200140d581db09b6082c0058d3303ae0a4c3ca848306c9002e0088029000a06ac00581db02e2078415a81dd1259078610581b7103907761508011059200140f78029038a1e3c3c9895b135e0ae467a86170c32187430d8b8f0bfe170c2fd85b30b3208fa0ebc20b036e05ac60b8d3317ce02ec14981470c7e08ba0b8c1db09b606dc2a4854102e2075c22c41db96ea0ad43c841d78f2a18440d8c2b50531) (q (ReplayFast.packedGroup 6 0x1b52022c17d153d00ce030813700aa0c54030856716122c0c01d817b009e01240258045007e28ec53f89e500660c7c2ea8af90b5201b409c8c2d14ad013e0bd831500b2279418f8aff15f209941958a6f141a04e45838a2b004e013c03a85a50b9e04f40bb405983422b1a02ac05513ca01bc030805513ca326457c803b1606159c5848339024a155425381991552121c02c405580c2057c50680550282189a02acb0300aa295c0448af9079a01842b38b09007615542d38ba507da049419b8afe82bf057c030408980c202240af813980e204e45378afe81130184038805514ae0cb45fd8a4d06aa014401d8aff04ca0cac5378a0d160e28ac013808900ee16942d680a3038e05de53f8c93158d05965a5830a824b0eac1d982fb009228ea02ac06100aa2be4196806c80ab049402a8aa8824b05dc0cb8ac680ab018402a85a50b46173c5a68125141a057e5c08afe824b2b1c0308125028305ec09bc69515fd049660981ef15fe0cdc5eb8c93160e04f453f405580aa2bfc5c08a0d004e1a540bd807880c32b1c57f8af11606159c584812513ca2fd431785ab005a018401d8137094e05ec0cb8bfd155104de5788b030ace2c2409289e517ea18ac5d280610ece155419884a115f20fb44f2805517ea18bc2d58625169a0f3452b81771552121c09b8a7f13ca00b403b81410d3604ea0a0c1d90277047c09c413782fe15b40b281c5041d049601d8ac715fe047619d8c04815f121c5ef406f821a295a030caf116060c54397403b88e202bc037811d00762be418b8af0807704740a0813700de018401d80af093a11c4239845b0ace15542f08213042a07bc0e2813b062e00dc64a8125165904ee5868b1d047204ec2e685d3169a1824609827d02be2aaa0c4cb13062e2c920afc25719a105060378061015e11c4236814102bd04de03780af08e211b408e813702bf2c6c18b8b2a826f0474037803b015e11c4239845b0ace15542f08acd062e00dc57c8b2d16ee049609283af0baa12e437141358a2210fc524411d82820182037c06102822ca45818567167a11cc24e803b00c211c458c806f0b9a2d342aa8ae5151e00dc10981ef168a304c12b876c80df159c239847100762c640378a8f006e2b1c5bb8ae280df11cc238849d00762c6410a81c5192a2a3a030c47100c22c6403089f3093602bc0308b03007612742398567005a0c6c2aa8a8f167a2d1412b876a80c300ec057849d08e211b4239849b08b6159c2aa806100de04744fb89cd13ca049601b83af0472178c5bb411d8ace116c24d847308e21274057803b08da01844f4806f863e0c945428b1d15e215540158239027e2d142e685d304ae2d34347850d087e2c3403683c91556292452c406180c227d41928b1a80c31554030831f064a2bc45868b1d150a01b40158a59168a095c12e83c91555018625d84b9139a27dc4f483af192a00dc301403b815e127423884730936047401d86830c2a0c9418b806f139a152c0be8c9d079227b201dc03b023a11cc547817d15ca196c559403b823a11c4239803b150a05f4566865b155500ee01d8061097612e408e80af093a11c4239849b0ace0c5c092854b19a2302c3514125862e116c18787310cfa2cb2030c0af093a11c42368473163618fc18b806117462cac2a5830e823b1d2c057403b823a02bc01d8125026a279403987f2826b049401d811d015e11cc30881371309049608e803b024a04d4486826b0a9224ea09bc3e507be25ec4c089b50a962434135893a824b11c42b387f50dee25ea01dc567093611cc23880af023a049437c81410fea057c13a826f02fa04dc01d866f0e3a2aca09bc0af08e2159c66088ff0a9624a41ed8b19167a0ed4522413588e6159c69441258ace11cc23880af024a116c2aa81370ace126c057811d024a15540a0847108e6116c09a85e1031200ec33786a30e3a0c5c0be8af0831311cc23885e119820f1449282750e022bc20a0c49b181504d65478b19167a2c0c01b8239026904de3418615064a27344f289f7006e09d409ac1cb17ba0502092c49d08e6071409281ad042a02bc24e847108da11cc24d845b0ace155409a8ae115962b0c373831702fa27645698a9d0c620c3a09ac137026a12f40e3818904022b6c1178ac88313317c0c489d713b608be17385930395080611782e7040218ac571868f039508be55c8a0302fa00e43378a9684030c5c173862b0d1e072c56a8333140d06b610a8a7282e7018c2eb415f950a2a4c1d78a8e824b12742388567024a2b9457583af159904960e28214823b02bc24e847108da11cc24d8567187a072417581a9023a04940af8601035a09d40b941ad923a0b7425e82151595057e0af8919097a0854574415f84ea28a2092c12510ea09d41524125824a227443983e504ea2c0a092c2dd024a09d42f38878824b0b741c68aec823b0474437888f112622341f282dd162e2bbc11c8a80823b0474482896b026a08ba08ec11d097a240c09a838d1515047608e82dd120625bc09a83e51519047658a8a8307ca06b2057c49d08da11cc24d811d024a25a441e8c3d03920bac0d4890112c2222c4af80db026a028425e8a33015e27f2092c11d093a11c4236849b0ace049442581c905d606a4423881902be2112092c5550ace116c24d847308da11c408e849d024a09d45818b0915e2) (ReplayFast.packedGroup 6 0xc1c1c5413d8d5e0b2c27b81b30cd504ee065811d0cbe04d62e186a117160d64647411d883a0b1a06ec41d023a037409d411d81960b4c32f81270359037621984270a8e1d92010c021002e003c00e813d0ed1032e157841d0042005c00782d3003a032c08e80dd0cbe0b1c3b486c906920dc404e835c823b032c0c481650ef1032e0c480cb083a0b6408e8b510d52172431d858b01a617b41638778823b05cc0658189026a1074225801705a613d40cc87790d860b1c65e865f0dea065c36f8acd15e215a44e3811d0e2627a45df81831555066620f81cc832f0b5416984a1010a0d020c4c41d0be604dc21484330cbe170c350858b16a20ecc1698b1882cb065c3b14135883a05940cc8165026a02540cf818905a60abc20e84290866197c3508c8f183612cc1bc81ad81ba1d8a0c4c41d05a61dbc0c48378833f065c0b241998f2a2e2a09dc13b0edd065e157841d00a6106425c83fd06b506262598c8f0d5205de31d82c682770b5416c8c1f00ce1d9209acb6702ca10742b7844b08aa0b4c58c81350276107c29a877d163a0ecc1638b890b1504ee366800f05a60074055876f013a284209ac2d302ca10742b7813501ba1e4a09ac2d316320f9c22584550a6a109409a86c3163a0dbc63d855b021a04ea0b9c2d3162505963c6841d0ade112c22a82d30d9204dc00885f30c4614dc3bc86a9078a172465d415f885210c209fc085094904f633b86c8826f1b24008871e826b1dd41f0877c81bb170c3508cd50b15032e3ae841d05aa032c21a843301ba109c3ac875b020630a2065c2d30cbe170c35080cb0b162d4406984f5078a1d640938395161d049609283be824f170c350858b076a2d42092cc41078103761d5853f020631ea065c6a10b860b4c5a8858b09ea034c1d983c50eb102be16a82d3063e2c2a051c5310bb1022e15684bb082215d2018c4630061022600887a080b30abc16040318062016203ac94112622404136896680df18dc057406d85aa2f52030c45d064101661ac82e280a712e42b0404f897a12ec40040498ace2fb201bc2bb058a0a140fc402f855a12ec2b0402d84e233d2015c2b116ba0dca001c0330ace0c54092817b000600ac016819f03322ac45558ab7156629ac23383af006e2ddc2ea8bab05ce0d541cb402d800601240158125005a00bc0cb8ab3064a274a024c06100de27b2017c125062a000c015802d01122fcc4e9402d9556065c566402b8aaa159c0198125000605ec18a802d163a2b340d08c9300c227a45428b0d005601b45a2825d14b100b62aa856700660494001802d062a0c9418b802f00da27b40d08058805f15542b38033024a000c0168325009200bc0cf819d13b901262aa856700660494001802d062e0c945968b3902e627da017c5550ace00cc0928003005a0c5c0bd83af005e013c52e823900a500be2aa856700660494001802d075e0c940bd802f0472014c4e281a114a500be18a8c0b139900b60bd831516322cf4017806113e62ca4016806d14c209740448b4519262a3a017c1a115c9000e0928003005e2ac40cc8691028100be001812502f60c54019803b0ace00bc0a0803f033e0bec32a8b3907561554029810d14bd00be2b38003167200bc18a806d14be04940bd803300761554545812b175a2dc41d580530476290418582d30a86012422c405384ba09f43028053169a10f2017c03300060c540368a5f04ba04940bd803b0aaa08e4234802f05f60eac13e80538c0e18143468b4d026901261a683ba805f00945a24003862a000c0178003062a3222017c03b0ace0bec17c836906c20eec0b240039702049400181a11412000c09281a102ee2a7c0018125033e0684024802f14e5012600181250342159c019817b00922bac2aa8b4504ba2872024c125033e068453940038ace00cc0928b8102f6062400180a3004e01240d685da8093000c5c080a30aaa159c019812502f605dc04580270092014c0c48315175a04f45bb8b450baa09742d480750182032c18f8201026d032e0ec8a608117000c5c080a30aaa159c019812502f605dc024818907560374069802700a6049c18a815f192604f411c846916ee2d142e685d304b2096c12e86090d1e09fc0e585110ad60a8c22184e5058a185c06585830116182a06ec3ab004e159c0c4812502f600cc2aa80dd0476071c21c843f0a221a4c2cb813e838f009c029817b149207c418f8a5d038e01d40608201823e28b20f8c02702f629840e380750182076608f8a30838f009c0bd85a5035b173c09fcb77027a06740af40dd948a0c7c51f40a394360c7c50a404995660c7c55740038ace06242aa803b006604940bb8b8102f60c544f989c113a627b44ee8c93027a08e4234802f035a04fc12c825b0b9a17442e98b4d0b5e16ec304868f182609fc1c889b1000607c41508c1080070dac4fa81c706c20d5400189c300920eec17d4003805e0ecc06e81cb00062ed438180a2835b2f1c1a941778332065c0bb4189967a27dc18f8b2c82ef27740afcad7063e2b920a0c9f116660c7c592413d939a2a3c18f8a8880ab01545924139846e08e45234137965a2abc20a8a5c80b32b9402c8ad6824b00ec6434089864a2b92037cb0d064a2ca2030c06113e60c6c58c4061862e0c7c4f44059862e2b3202acb3305fe0622027c5e1151d012e36b86d904d2))))) (q (q (q (ReplayFast.packedGroup 6 0x113422b853d05420c1c091877f0e4630ec2e186190cbe1e2c3c282e7058609a42a587328247048c388815d0e0e0ae415082c50c3e18ec3c585470e29048e00f800d01d6048a0aec12d02623242091c5f3025a04c4091826902c1048e2f9815d0dba0a840968131036a048c67a816199221ca2091c5f30d6215ac150812d024604c409586170c32170c3508b43171604e464780d901aa141c27d823519221b043948c6d012e0ae4379860b05aa12ac10581610df9057613a81b502ba33cc5a1415d84ea17cc358856b054204b409181310256036406a823d14fa08d414086170c32170c3508b8b191e3244360872918da025c15c860b0956057211ec275047a0f4409c41b5825a04ac5338a35154d05760ad815d03690c1e3c8871b05f317cc3bb42e78572154439942e58f2e1c842f9877a84b7107415082c5070613d430c825b04a1069613481a3854616d42b94177970e161a09cc41116a9043e2088430806705dc30f4003889a04b409581a506ce12840d1810f0ace04ac128812b0066000c386813914e50b8e096812b008b29cc0228ac685bf12ec39942dd85ba1e5c39185030efd0b7616e871109fa1c8216ec4ff0a121dea16cc26905010b5610e8d0684d709ac13a872685a7148c5a542cd8a621a72027c04f0f5612e43d941d1818a074421942cb88560b06180838a855b11bc5c642a583a2031214dc54d031509fe04d8c4318d909f615186b284cb0f641cd842f17b20ee212fc5c30d4216e212dc0d30e9d09662e186a10b162d8c2b9423b89fe09dc2e54137882e036c09b40a997f202a211cc0050d8901fe041807f004508de5ba81a082e30ad40b882eb0afe13140c5404197b6154a007c00f008108be00784ae841f003c1d44201801e33e20ffc00f05bd07c6007843a820f003c08341d9801e194201ac00f0069073600785168397003c24041c7801e342a0e1c00f1a1106b60078be68343003c336419f801e15120cdc00f173906660078c70832f003c5f04195801e2f020c5c00f08b1008e007802282ff0aec2fa8d1e80c7018c6064029805218620a2c00f03d20794046814482fb06dc14c4165801e153c01a413f84f60a0206ec2a10197104c5dd40218cca00840be818a818f104c21940ab93e205fc5584021952a060456040178b7e10d2007cb670816005c06e8021018e059400784290866197c35085c308a2137416a82d90726019c20f825f015604045e581950242081c6524021802e0e4c2118b66802f037406380cb01ba031c00b875f00421d845998b6707ce10843ac413b88260b1a065c2d505a60cfc22582d505a604fc19e40c7818e032c20980170a8e04ec3ba87590e8a109c0cb84330dbe19a42cf8c9b0a921caa09dc0c70196104c00b854705a604ec3ad853f0e76109c2198b190cbe170c61d8b4303321c3a09dc0c70a8e065c0cd87490dc204ec0cf85c30c32326c2a4872c833f0b4c61d8b430e2e0ecc1d885251639066e1ec813a83330ed42928b3c8277065c0638ae5042a002c1c98b32818f00842a38787018e0f640cc8756818f00841698781003a1c9466980210ee2066c2e385b300421dc400b876105aa0b4c368809d018e01c409d419b854e0dc436841998042151c3c384270542104c5dc82b90a921cd20cacc3b0e490626251865e83070aec162417384e20a020b2c0210f3104f605c850082770e4c19f4137987619341dc413584ee0a02093c423168d02be0a18250815700843c040878cbe1a8460a403184ea0a0200ec52b1989003e00e800f0ea500762a3874908161d4400e80210eae108c39f8427085a19742108745073626f41a48400803b1d44010875708421d1416a82d907b2019c3a4400f8ea2005c018875708421d141f384230e7e003c00e86bd0156027450d4017802e049c2f5808705a60c5405781351591049e00b831508960b5418b83230bd604ec093413588963012043c2d505a62c2c18e8b10802f02bc1698017010e17ac09b8134810f0b540578017010e2ab40ca8ad0810f0b5457982d5010e2a1c00b80af15a20684593810d021e296c51e8675169e070a043c2d5002e02bc0cd8ad0802f003c00b8315010e02ba09acb0f06322cba092c3650d5102be18a8395015d032e2918124815f02bc065412585a60b640ff40dd800a1b22065c9ef05aa0b4c587831b163d008606580dd026a0494010813b815e0b541698b0b06462c840d08ace824b008405782d3062e0c7458881a1159102be05782d505a6049209ac13501ba032c01082d5163e0c6c18c89ef165e04de0d08ad8826b0b4c0658b0e81bb008418a8017001e021c06e4127894e2c8206ec0cb00420b5416980dd13de04964f3831713d503760658021024a037432f8435015f0c9405740dd80420b4c2e186a101ba2e2c647809509660de436d80730d7d049601086e900e61b2206ec02105a604d40578b0e819717ac010c03100421de42f98136816f0eb42004021816e00c420f8020816f0b4c16c812480631074163813b01ba032c16582d30cba197c33186690be22e3c2e186a1024e16cc2cd858b17162d4464780d3012a00c427a84670966189431783c70d5e1b0c65e84b5012e10a437a813d016e13ec27387130bbe1b7c0b280b903ee03140c384e282cb1bd4157856b0dfe16145af86130e8a0ae439540b788ce19c43358461016e) (ReplayFast.packedGroup 6 0x319c32f86630cd22214350859b0b3e152409c8281114a15642714001867605740f7831705720cdc16f84db03860404090820704062a7c56b8a5300ae121c0b4800083872554676822f038623e219bc4110a920b1c32f86690b86167c2c5828101a6271c19b88f886770cec20e80cb0022249c0ae88e5057619dc5da83830be609f416ec9970c3213d44d084b30b862e2c2c5809505b90c9615d832486770574065833b062e0aec65e88648677057419d833f06a60aec18b4353916208bc473433f8562010414b802a8677057418b82bb05721524460431785460c5c162433398aa1022196c32d06650b46633889082bb057419d82d0867b0cf421942d192fa0b4400d889085a325f44bf833f120e0b445b6433f836e0ac4020433b86760574065833f197a224219fc97d082210a416381d70cbe12cc2e186a11716162c5a8809501a613d419b8907182a07544ba4337836e0ac4677831b9a4600d2155c5c316ad057619d80cb12fa233c20882af02ba2d2425982ab09ba02e4258831903d90aae4bf897506fe0c6a0aec97d0196233c0ae822b02b6152449a415d8196104446780b9058e032c0f68097013232f444887470cbe198c2e186a10b66166c2c58b51191e031406984f5096612d402682ab120e0cdc06a815d06721234271433d8cbe170c66c409b813a026c44d433b819619dc4b6427f84062b720aec27f02b90ce613f8588866f09fc230433384fe1792198c27f0c590cb613f8464865712442b1432585722302191c21d10c90c7e10e88da863b197c33489c70af50c6e0928c188633025408a404199de0102115c11d017219742f881f682af2e4c0ab801904550c3e154805285cf18f45ac8caa8557170c5c580950562177c10985268197032c21488088197032c4044189836e305c0598c2282c3306c5c38c4c8197032c0b0880d00161fec1488421100632cc32f85c318761f3c69881c717ae13740158c3d0442113a0b0c0cb082605843de81b7058e197c0eb85c309662e2c04a81890f9e0ac428281c68313104c163865f0d422d4427a85c3171602542c580d303ae12cc15780530ff617cc0ea880282c31fb415d816081971ebc06581890ff5032e3f687af005e2034211823f0526032c15d82b90f7a1f7c26d8549031634cc40582e70f3e085462b40cb8fda1ebc15580ca85a30c3c3544189831232ca13fc2d1082609fa189c2e301610c2e1d98b5085c702cc2d042df972a0c4c034812083b7086413681da85a3001436342cf8102079c03e800c853714ac663427f858e190c13f428584ee145213fc2cf05a210a41c2425b88520e1a0bbc41102ee188a124c12b001a0bcc1e042398a621212117cb6d04ee0f4209bc503026d087605c82bb085209245dd82c7050a313c32e420f87120fdc21741ff832a04820efc0110fdd07665c4826a83af0abc2b0407f85762eea001c00300fd0736001829a82e3000c0b84145800605120b2c00302c9072e001847a801f000c00741ad8006083a0d0c00303fd067e001837a80db000c03641078006041a0cdc00303b100d600180348333000c0e641958006072a0c5c003035904c600181a0825b000c0cf412b8006066a011c0030331007e0018194802b000c0c5400d8046000e001800d05c5000e00680030db20054375812d0262007c09582b919221b5a00fc6e5003e1b4a00ac0150d6904ae151800d02560b1410e861881530b1430f863b0275012e2088b48803f319c35a400d801a075c18582390d9e012c10586eb0eaa04c45fb801f04ea104c019c0330501012e63386fa801b012c11c830b001a082c378801b885200ba006c04b16ea1aec11c800d0262006c5fb80a9042a1c2c0ef86770be6047439e87430cbe107c08a85c30d42101c612858a80970a8c11c830b03ae04c4095804b042a34cc5ba82b704b60a2415c86b90dde0b7c13f404b8616082c11c844d025a115c098822f1922012c14083178c3e0c3e31d811c8617114c26e423585622f6a0ebc1d7002a1aec140861f0c7604ec36241d7802a1aec00a812d02620c2c11a81d702161b2c13382710d710c2e35d812d02621adc1348c910d71051e0a3859c860f108c2c042f9829e080201dc03b19f90b9e237846d0af1061614e818482cf015c0b3423d857a1a9a025c23d0095075e15981d685a7108416940a38566028a0d5c4230b1901262378048830b09a40d540f5854e03d20b3c18502cd0b962158d1c85ab11b42244291856a0a42124c2bb07e60fdc1c485f90c8e0a1466741d7826204ac628408f84d208640eb40458542092200ac015056a2dd200ac23905aa319c150812d002a04ac00d8b7505661bb40478121017e080c00180450da5023e0768101011e1bba16ec11501a6101216ac74d18ce1bc2135c2a706e108f6135870b04de1c1a11ac131025614e2106c20d176106d6150841b0231058615784111775057628384fb088903ae157826f0585007e00f871b0e46057420982a10e0e0ae41c182c5049213d430f80d30c7603ac38a84130247109c21940eb820604441e280631851007e150812305ba007c38d87230e42104c09c86a90d5618ec2cf8587005a1c542a88706803f048c00f800d01d6058417c879082c30b7422684570a7a0b940b0827708260a843bf8b6d0d5a1aa415c863b0e52161c2a8877282c3036c1f38a428247)) (q (ReplayFast.packedGroup 6 0x2ec40098551027606942678183058a0ae44628673027e050c40f41a5843a237c01688bc82770ac426e835317ae00ac223821309b2177a09ac1b7056202c40be8a63017a02ec0ca82f9014e080c0f140db81fa040c05881950166038c0fa4067884606b2009c01301b6104c03387c702261fac163865d0cbe2e3c2e1857d01a631143f4834904b5044e3ca8c3a80cf004c089839f026a108409d865f0b862d0c0698c750206019c1978110826b04d4089839f01b6104c0098547058e197432f8b8f0b862d0c05880d30166311403382ff04820694400424188520d241c341a584be1ffc27f81a50aa21f6a09ac0db0826151c3e9842906be10ca089c0db0226151c1ad813a8227036c3e684290a8e1f4c1af8c4c81b7004c06d839f022604d420982a7058e197c2e186a104d615f408d80d3188a019c17f854706d62db44b9842108120d1c18940db822604d400983150a8e104c15382c70cbe198c2e185fb0d4216cc2be8c3b01b6046c06c80d512f21d0404a809716da25ec15a8485099e13d405880b30aa224cc10c826d048204cc65a817b05a5044e09a80130852104c219865d0cbe2e3c2e18113048e2434210839f08120d1c12dc39f016202cc12d4113826a241409a81130aa223c2089c1350a8e242c092890d082610a4219865d0cbe170c30680b7120602c4059848509ea0f9c33085990cc616cc3248b8f0e12004c18a856505ee044c53283ff0732096e12d82ff00cd044e08980c285ef046c08c80970132035c169c3390189091e12f8cd9120502de209842906e202741a48577050e02dc5e1413588260b1c334859f0a8e197c2e18bb1048e004c5a180d3188a0b4c16c8551026a2522169c91f02e6154447a42478a8e091c20982c70cd2167c16c865f0b8630ec2a88135129d091e20982c70cbe170c5a184f30cd2167c33185b30a8e004c18a80b101660b4c12381730aa2026404b870511ee0f9c06b8515018a09ec19c4247856a2ec448f84cf090a087412388b485a702c420982c70cbe170c5a180d30cd2167c35082d30aa20bdc1b342d3925e0b4c2a888fc85a70ae4075883704ff021424b4247848e05f2092cc1907ce049212fc10918823112009c013082609fc3e384290866197c12f836f0e31097e2e18c3b0fd615f406986a1054e0b4c3f980f50ae6097c27a841f078a0e3c5b88a8a84ff0d94009854704fe0f3c21a835b8cbe19a42e1859f187615441ad43658026151c3e987c907d610d41afc6690b3e05cc19fc5510f890b4e1cf8421056a148c1698ba7090a199a17bc33f16a9004e009827f873e015405840138a8e004c1c0871880ab040c12a83d68027151c02a80b1056a040c2a6855104aa0c5c1eb8403074a160410d853b08fa05f45f48013074d01562098395020602c42a8835f07ae100c13f84dd17ae08c402a844705f610da02ac23106ca0bdc02a41b1836e06c20a0c141007e01521b7c7f107d61f9a1b5c09d12e10da661d880681b709ac2be80db12d50d9e497817311fd0d9603a82a111760b0c30c85c30d420d945aa8c21131a305448a4365931209ac48b436185de0d021afc25501610d7661d87c686b71fac40381730fb90d561098adc82d305a4052800c86a713745eb81bb03d1068e13881a2831b2ccc5898a41166a27c40c683d485af12c416b433f8c460a8c27e802d11ed0cee3f183e70fb90c960018110863f1334263801482d305a400642f1854a10d20b8c2f10d2d05a60cb80f0813f089c0d8409b87ce227a021c043000a032a021c0430002032c0b8831f0826026c1918169058e197c33485c30b3e31b41408173110a09dc13d8877183a206a04dc4130542026c27985c70b8616cc30c80c3058a02cc15c81210202221404f8944864706a419b431f82e2010c20981b700020ad406582d105320c7c26784850f2a091e2778413036e13cc5a1809501a62dcc0f5820b08fa091c2c7853b041b0834630431f88260b1c32f86690b86167c5d88281133209dc138891b17b62512168c2eb066d05c606582d10086000415a841301960b1c32e865f0cc6170c2fd860d0b660c7c4b68423099e12140b8897f036e0a641918095014a029c061819b19c90c8e10b84f5036e2dcc0f5820b0266091c41f890704f20a9c120431f8852104c04e837104d615dc6398bc306920a1c48384b3080234141d68974845f11f40f540438676032c0218c670645010e19d80cb00020cfc117832500860c7a192c4130542133c10e82c70cbe19a42e1859f09e60464140809501a609dc13d88b1104e050c339420d9a5e17b2021c3f5041a010c1924339809a0ce219fc33b01960004005831f0a920c941fa433b81960b4420988cf0196000415a823f12da10a405c82c70c86308a19bc5410069027e14f840f013e12f419d8cb307fa0d7c320859f0bde0cda19dc29f0cbe19a42f4859f066f325c14488e0862f132c2628014845f08744734001800208bc06589ab18ce229a16ec15b03ed09f6153811a845f00044d58981045e104c1508429058e2eec33482b90b3e255c140854916be26b413b8928845f00044d580010196260410e88e883871e545d8415d85e60f12000c00102ba032c0088927045e070c4d482b90a92254a0e1c0cb083a004449382a3058a0e0c13e85f307ea0b720b4cc67114900060ae84110196000418b82b9058e) (q (ReplayFast.packedGroup 6 0x4c618082e507fe098a096c0b905b904961ec8c6a80c3056c030410f8c7618e410740ef81720a940af40db8716138c0ad83208193108c00781a902623004340404582a20fc2017c1d3144100ae0dc80f0802b02a400a802b116a1ed4017885b031a0f841508ca10cbe19a42e1859f168600b406988ad0202048405982f100e2125a017c0a90056319c3da402b805e01141508413056610a45dd802b011708840808c9117b60484692816d093101160548015005e1f043e18045002600041f08ca10cbe19a40fa859f02e61eda022c02f01521f0c00d87a4805f02a400a802f008a03240c68c1f0cd2167c09f865f0c92170c32e83e108262ec45a184f302e6034c04a80db082606342138423090a133c27a85310116079445f40db917a091441140c9808a06342138413058e197432f85c30c922ec427988df012a108c24284cf09ea14c447183d901170e6c1db82db06fa0d1c12c828b01b90116159804518ce10a404580dd00860ae42d8885d04f608845ed8101102a30dc24c8120811701442a8886310ba0f9c0d0404598ce21a2017c0a9002a00bc022818d07c2109c04582a3021e197c334859f027e00b4350813909ea03bc25985c3082207d45a184f3103e034c04a85de81170f8415882a11942197c33485c30b3e2d0c09f802d01a620b4463814307e1011618482a118ce10a408e865f0cd2170c2cf8371027e218440a812510c6039c350813909ea03bc25984110b8613cc04a83c717760ae442e8281044232442ac855b184e05b43c1863503222b7a017c8ef023a197c33485c30b3e00bc350813909ea03bc25985c3082207d45a184f3118a034c04a80db0bbe20aa017cc6d10d1005600a818d005e011411b8427025a0372022c30503190056017808b002a1e943da8153024e1eea00ac2bb002a1e9c064861f0c76151c021878b04661f3400787ca802b149415982bb008a034c128824f044a30f425684790029022e017821d0116216c2a38043084e3192045c525056608fc26a8c3c805f00bc045818d060a22dc5de812d85721524456408b805e04b43d387d50f6a022c5ac80c8825b00bc10e88b7197a216a017c02f025a0a8c208818d084e158421984b30cbe170c3508699168604e410980d309ea02ba096c02f031a04b42138305118e0c2e15c80dc860b109c182402f8a9202a418585470002109c5de802f05722172185c7c30613319c43540a985760a8405443058542104c03f412d856208845288b9302590c0e0af86430595092620f824885ff089c0708c3285f30f8c1e9402987f200a2175c3e30655073665384c3099207320b8c52d02e10b3617582cd12550bde26184c903150bae1b1827710ad037e06f80e300190b5620e85c4852b0a5425242d387360f7409b42cd84f620d2156c2b317b50aae0a7800c84b310ac62e4219855e0962014c2bb04d20864014867e82c7106c25e80a102c6320214ac2b5099611bc2c04289856a132c0a3409f836e027a132c48b09220c2212fc4ff04ee2812077c41101dd09761818305065907d61108151056207d212dc1bd00190956640888a84a7041c0ff4245856a09120f2c2b5044205445c9825303ca14c4412424584422e4c0f24237856230f417584c5046d090622784dc83cb08840f241f58d42170c5b44151856208845c98151031507960118b6a83c706f45ed41cb852e0a541274189841606220d6c973003622320a9c4bd02a5069e15c8bba834b0a7c14e87a682a70a7c119828902a50686138851482d705ac0d341539902028462140e98a6603a40a940eb884e03aa0aec0e502b906360098042826b159c15640f3853e288a075c40d04c9036e15c80ea80af0ac402b40c985762382055c13d111d01ee09e889480af1a8461882aa804b01241a04013804a090400980250726040c05581e31851009602b8025026a004a02bc3930206297c009802501fa01dc071814f016206dc15881c7040e080c55882d503ca340402b84770319009601281030a8e0694005807b14c215443298ab3160609744998939024a24ea03dc413058e197c33185c30d42166c03d83e7130e0c2c2c5407b92f625e45a8855709c501de08181fe80a31084166402b85720aec3db40258056004c0db82b1020603f40ff814f004a029c677831f03d500ae00980250396151c2a886530162040c07e80db0562153418f80510016068401584470376136403b821303d207940528245064901de18a82b1028602145f4825100d2034c03b8ab314c227cc5818b29090e01ea03bc33b05720112028c3cf0e310096081801301fa00941cf80e707ae01440ff80b100120c9412a4051804a004c0588103073e0f5c158823117c606b41098352804b151c1c981f50026040c07e81ff01c6009406d83cb1666290452f83cf01920c5404189f100a203cc03b4247810604420fac54701b62ccc08185510ca6346c19d40db81b607d4120c0130397107c1cf8c77073e039c5cc81cb180d06860588019046206820fac0db034a004c055c39314c60e7c1d581c5020602c461481ff017a01540d6814f05de020c5df831515162c4c055856c83c70d540d6cc7f010a302a0d2c0b100260ac41188bd709ba2f8c0dd83ef06a504ee1fd8c4c81b7104c16386630b6604ec06d80128277151c1508413058e19a42cf865f0b862d0c06984f3012a) (ReplayFast.packedGroup 6 0x223c00e803318ce1faa019c01d004200f42a380330826319c43a82c70cd2167c16c8551110500ce01084130f9a201c13b8032807b00740108043084e010401e8c6710ea00fc14288a2807b00843e6803d100e01ac6504041803a15240208c650616220a020c4130f5a1f7415c8040803b007403c807300f6151c3f88c67112901ee61d85c30cbe0f9c03e4079803a02c4206854700f2044c03d407d827604da03dc2a101661404206802108522eec15c855110d901e603c8c3b0b86186416c828104ee15443f14079881a00843d387d308520f9c21886690b3e034419f406b84ee144a00ec01d0086109c3c5865f0b8630ec035401d80f210340108043084e0f641cd878b0cbe19a42e1859f18762ec41508c6b002a21cc03d887b02c205cc09f801d10da205c21181e718aa2eec204828b189501ee0108549034e21b203cc02101961e2c32f85c306ba032c3c5865f0b8601e461d801480f3032c3c586690b3e197c2e1839b084e103401081a51876046c3d380a10f9603443e285490fa605843ea842311c204fc145879b0b2a079c1a3833280e700843e3806f98ce21ba035c02100861f1c092886e804308b4010801480bf144c2c340478d4218f403d4041853e2eea01fc03f0136229401fc3d907c2228a01ec04307c21a2a013c221020a078c06f40218042008c01380bb017a037c128803d061a15a201ec02101c6009e0118549024203fc08581cb004e052c19b4027842a2eba011c51900f10086011805f19fe02ec01080df0566009c0428081072a02ac03e81f1008607f456c83e107be01ba013c2b30176017c0aa820100e600f429782508043008c02f80bb01be009c08185510156091c0408039007e00f4605805519a2022c61484f5026a104c5c684751a5e0e3c10a8021028203aa013c02300be02ec06f8027183a02040cd81950622154a013c02300be02ec06f802719da0cd412884eb0aa5009e1108101040e099a011c06b01b6009c071812101f203fc02381210566113c0208023029101060cd81bd0081011e1598215008e14bc28e803480df0f644c6406b81b6009c67680e30242042c035806f006a147c27881490396301c202819b015a024a037c17b01c6048408580ff01b6009c6768b8d029209440e5819b172a01bc0c9819d041101be03782fb072a2cd45898b2513e2117c599406f86820d0c5d9836d00dd01ae07181210216009c06d8ced00d6072c275803481d720e44258849034620f2071c0bb017a037c24b40db844204040828121092e02ec06f40278206009c055406b842a01aa06bc39506ed02ae07e807680fb34840cd800d00fa31fa045c0e30222091c0c7825080f71f94632888880f314a401a4047975e01e414b804680f3096c5d74073844a00d2037c1bd01e1018612a895e809b0f641cd80d709f20974131402781c6044200bc5c306b20d5c08d82870b29005600b8015115e009c46587b900c2013411b867711a901863dc802711960274469804d031a109c1f08c9f0cba197c32785c319b223542db80b3024203b45b28bc51199009e0138413024e2354026818d084e01ea026c7b918ce217a013c02711aa0abc46987b90826319c42f818d084e0f842c381610cbe198c46685c30d42183c0738b8b16a2323c04a84f50966331c2ef88c9104201cc1808328804f234c209802710be004c0c6848504720dfc2c384f5119a1984075859901a6011432988b90aca157441084890922050c34488c8804f1ee42098c650cae109c05980b1119d005e00b80150f8e009c00b8015031a071438480611216104c21384330cc6166c0d983e10b6619745c7863b0172308c0ba80ef16de138c27083890582025c04c804d00f20ce422e83ff0696169433c8331098213dc10f84e880c3109c2aa84130866198c2cd85b30cba2e3c2f880b902ea07440fb84e309c20e2c04c845d0097061c1904027802e00543e38017002a009a017c4dd0376055a013c13d10dd0076635887c802f009c00a802f00c201bc158801701ce01143eb8653046e0784295801d0fe60a5c05782af04261e740ad804b0cb22a6425987e906da07a2022c2b1008901be00b806f1a0a12cc20985c080df0ac40458017005e010c2138061082610cc32e865f0be2039c2958345015e24ec0968842802f00bc00b855500c30ac40d44017805e01bc1bf87f1005e010c21382b1011624e405c8c9f021e0bc42db80170cba17dc3438099171e07dc2718061071501be01780430a9208dc276842700de0f644bd807b868a1482037c23709da109c03787f3085a0d1432f406f846e13b4213815f0cc6166c32e8b8f0be2197c05c8345127603bc2db801703ee0e2c271809900c1009e00a8027042200bc021807b07c22b92013c5490aaa00bc0218427131e064401381a1027a0f641ef8677111e222c14d81ac804f104c0c881a1027a03bc0af80b903da075c43f80270cba198c25b822b171e166c06d402f80260844037802f19ad01be0098547016202cc1e581e500f602ac2b7842907ce313432e86630be22e3c2cd8c230716005c0fb8b6f09c60e2402d848f092209941a5806f0c660af433c8bf109810796287807b015610a40b081a10fe502ae05587ea80f701ec3f841d3805e09020dcc273186906a626e81bb0081068609e889683231fcc00d87a882db13441f083df12cd)))) (q (q (ReplayFast.packedGroup 6 0x11f431081ea802b00243e3807d1206241c207800f084e10cc017865d0cbe242c04e85c30c1a0f8405b811718e62f0c48280d305b6005c2108b9e80170054004c00b00120064116800f005e0634213803f00121524209800f031a109c219865f0cd2170c2cf8c3b0afa0b6406987e512a200e404340198826003c0c684270076104c1168009001e00bc14e818d084e01fc06e82b90a92231a005c00f001208b40178031003200c4004800f054e0634213830f003e002c0cc815d0ac212cc03c802b03360122005c00f031a00c401e822d001200bc1538413084e004c0058741023a158432e865f096e12d45c785c30d42271c2be827d0ae6036406a809709f6097402a80b30715015667f82df13be0304513401f801e00240c68031007a104c213839312d610cc0cc865f0b861a842be80f501a62a2c1e2847f066d006615384130aaa0184007818d084e006420f8561003e10ca00cc00f031a109c187801900aa232a030c00f031a109c005806100ab047405c85610cba198c0f681d1096e17c45c7859b013207dc1c5804b09c500c61168009001e00bc209818d0fe60b1c037865d0cbe198c5c785c30b66166c2be826b01a625cc01888d500730664024815d01fe03e40ca81688063107c05c805505960ba44b4402f8a920ad41688541005d00ae015808d01ed007e32f84b30b86086413e8407063100663f9830f0fd1002e3f9803d0fd5002600780390012104c00c84cf090a063421384330cbe170c13e8095022a0d3400f40098072003c0058009053a01f4021841300321084091865f0cd2170c2cf82d90062060c140822d04ea2ec44a488df00f6213a018c07d0086048c334859f05b219745c7829d084e002c3ff87e300fe1f040c48030801301f4021842708261fc400489708073002c01c806b001e0064211800b031a109c14e8413003208b45dd82bb057210cc32f86690b86167c14082751876238c4a7885300f7082c027406b801600e403e80430016104c091865f0b860da461d8bb1132900e601c8978809f06dc15a81cf013e2edc05e83170b0205141ce400b8016006400784210521002e04583e1194201ac0458019001e002c1168c1f0cbe170c03d804e81430a240b2407b80f609ac4b5407d8026003a027c35d0fd500fe208803b863a10ca00cc03b0032003c0098043007a05dc21382a9082208b44bc87f1067a25c408e865f0cc6170c350860f0afa046c01f85750ae6034c04a896702da12cc27a8301078e0b6c19380c100f900ee00c831d023900660078013008608b401d80191026104c163865d0cbe19a45c7864f0b86167c61d826b05b2269c4cf895d007e073c4c880b307be04c200cc03b0826004c00c80428077004c021822d130e1fcc1f084130b0e197432f864f0b8600ec1358973007e25a4180804f04c603b41ff82e30241024e113825281170634007405582ea01542708095068e12cc6978408810f09ac4a540638222018c1e0403389ba12c45eb80330a8e108c0648579019e0bf203ec3df060501d614a8afc80df25ec01c890c80c300542f988cc80bf12241b040558852137a027c42b05f1011e00a88b280570294015403f85d215f413e80d3012a00fc65f8475041900fe65f85ed074214da018c0310f4500f6043878a807725ec03d89868073104c089402581f60bfa00ec02100dd006613b805e801f003c00c839304222b7200cc019001e0e4c3258adc803302c402184270242042c0808cff001e00942098021056e02b400e83930866197c334859f00720f7c00c803b05de0bb40cd81bd006a024c14c84ef080900662e180210032018416c8047110100e626b824d009e2cc2012c00f015a00742108039004a0bbc01f80550242066c0de8093080a0d4400f4025803a003c2108039004a00f401fc2d708120e8c1d0819505ea00d201ec00f072602b401080b119fe0484021810105be109c06386690b3e00fc126816f07be01d201dc0b100fa048201cc01d007602ec05e812b007100ee00e8121021600e605083c4804b150401d803480331f246368870801f0074010800f0a8e00f4058400f8072003c021801d04220b7c00c81d315ae2b9408083cd14a500661088021003a0adc2a48179004a048400c823117de086c097829903ba0452012c2e9021604340128cbe80730084007801d05be0adc01c8121017602f4095804903322fac2c88b99041a0e8c0038bee80ab038408581fe801f007400780430116084405482e900aa04841188bef01560bdc6978b8302e20d340c540ab801e074a054c39515b20f841ef816d01522362045c01d0116048405e80bb02560124050c52d0137146c01a408b803a0156007841f020203fc07c844f19da0154203819e8093107c1e183c507460bcc0ff4039883e03fc07c80cd00aa06fc14c8407037a04ac0cd82f3078a0124269811506ea00e417040818202311a03ec0ff021a31ba03cc10b01ca03840ff403f807e0e5458f83010fce1f2416c87d880ab107c204834f049100f601e8073073e040c1eb805500d202fc084834f011a164408a403d873e040c1eb80b100aa01a405d803c80e70e7c0818a21069a007c0848055024100260ec8432800f107c004800701ca0bcc1248111080e00e404180d6808309b4175403f87c20f7c3fc403d825617b2019c4dd095a072200ec01d0066) (ReplayFast.packedGroup 6 0xacc00980cb05d600742b8803d082e125427a830704a2093c2598133044602d41a3828f04b1004e0068023009201340b986190d42002c016863d0042054c01f86170be20ae405881cd01662fc4025400b80920034011804d02e6186c2cc86190b86185c15c80090026006408f801b003e010c07e800b007a002401183a7092e00bc00e839507d22bea017c247010a01dc5d1821300a9002e0288c29073e00841d38ba10bda002a00fc0b305d6007400f803d1a42125c0428083004e065411e804a803f12541ee84f5037209440a180268037012415080d301ce046420b803c80330ac4024800d004601340b986170bfe0ae4004812101da03fc08580f904c2085c14c824b029e065a009c049001a008c02681730c2e17fc01c801315360482009c0490046013415c803904be008415a81db007a10840b9861b0b3218642fd85c30012047c0c281590026032c175801d002e13d42428581007e06d40698497080a0f1404281fb004e33b422784a900da006a00bc08f002e034c13f802680271084614839f081201a4048812b00c500362a4800d009a012415c82a1003e008420e80190016281402c82c3077a13d42598619012a170c350858b01a6075400980af1a46015c0e38212803300840268049057200641378027083a0a8416283830c3213d42e18cbb015d007e11b802e801b1524006804d005a012400c82b905ce0084658803f064600ca006c04d001a0ae4024400d805a012416a8021024e0032005c0490ade002c02c4003852e0812000c0050aa20b7c0008021009202ec2a480090046153c00f803d004a0654001803901d200d2001c01f007a107427f8b6d04761a941f18599003a157c001805e802b06dc0d882b5099e1214168822901260054053822f0a75007e27e83dd18a5005e24982790abd00560d5809a802305442418234801f0a34141817f03f100360b1803e8017008425c803e8013013c00a8009001608840088023007e0a8413d81530836014c01682b1028605f41f8804b01a60aec4dd4009802a073c05981010016016c01b82f7001e02ec05e84db0316019c00481e71a660b3c0068293029a0c1c237816a801f002c00a81cf0166016c00782a1004600ec00f8011057616f4018400f802a002c08081cf01660a8402d803705ee15bc2a8804304ae018400b804705760b1430b861d0be22e3c2cd800e80c3019403382b317b6070405f4037802a00140108023002e00f45e5827b04421a7c3558027195a17c42cf80370095016e00a81010016016c00280210046005c13d8221194a039c0138cad02b2011402584bf0059016e00a80a3009f001400b4015809e0054027805b009e0044011405b84e200440264047803e09dc0234055804601340138d270095002600482cc80a70024044404f80120b22026c0090fc1012e00487be809300243f7403f80121ff201ec009100900ee00489a2807300243e84031801224aa016c0090f61009e00487a08047002440740218012204200fc00911d5007600487f68037006c00e801f030229541e68af4803f2a841e68a4a803b2c040c08aa2803729e43428a76803300243f787e104d21f4200bc0090fa21fbc13b880e802700243e880131021001600480048023002400840158012077a009cc151009003e21580b917e2308c27081f716de138c69a838b03661174260805b02523022005c009000a1fba004c00b00120084531800f002606dc1588cef0aa6008c61f81ff02160c6a007c2b103c6009c11083f1020a0aaa004c00f002e00540048413031a109c00584330cbe1a8409c84f50546158425a84b7096619a42cf86630b36170c32e864f171e006400d8bbd05020ae400e85490e0a2e2c5a180950132025c069804d03aa23da00ec00909c6156447e81cf020202cc101820714a60b2c0b38a9e80370a8c0c684270ac212cc21986690b3e002400d8549034e1f1200dc01b0fa60a4c09f802d0f3634cc3e240178012005c209818d084e002c00a84330cd2167c331859b0cbe170c0f787d501ba13cc14082b9013223fc0e785490166080c103892f09c634440e88a9f0916177200cc18d084e002400b8413002a002c1c982c70cba197c3318669171e170c350859b0b3e006415180530ac204e43e584b7177a2e2c14082b9013223d40e780b30406081c27181d107162a642ac804a80331f545d88920802f003c0058019031a109c2118323002a002400b80dd057223f40e78203009d005e005801500320c8c0c68009056a133c00d8c1f0cc616cc24281b109de0c8c04081210166005c062853b00e201e424b401b836e06343e984130b0e197c33485c30b3e13cc09f80950f36082c0f44019802a002c004800f05a2006400d84130386247a00dc0190012003c03e8043183e16c432f866304f609c42e185b300362ec447a401b839e02cc061809d014220ca00cc009001e0b4403e8043084e1f2c3e98cb30cd2167c09f81730f3602843e240158012005448687c7003210a408e801b0cba197c437864f0b861a840c681d717162d442c584b3096e12d404a8099012e034c27a8009121a1c2402681d512090066004867712050056004800b0f8e0054191890b0852104c00e8433031a0ad426781b1090a198c33083e109de13d42d98599006a051c00b882f016615940e788f0802f121426782b5036e)) (q (ReplayFast.packedGroup 3 0x42001c007007a002c080800d001201240e780b30006004c02540038016073c00680230aa2000400180cb05a60ab401c4013857606bc33f86170c3217c42e181f3187605646528038800f07140058049001a00240a98281007e185c30c81cf0be202cc003804b042226e40794007804a04040038194801701240068023009a05cc30d85990c321a842fd85c30c2e17fc005802d02a618f401f8021002600e40ed803d0032005c00e804100e6010a00bccbf09ea191400b8cae80330a840698079023200a40254013801a008c024804d02e61864350800b005a18f40108153007e108c30d85990bd2170c30b80090036) (q (ReplayFast.packedGroup 2 0xb4c1c98493007a108403a40078092012c15d8003005a002c150800d00120afc30b8619171e170c2fd81cf000e02cc008803d0aa2032c118842b1846003c01f8239090a133c015803909ea041c05f824300ba33ea008c2a1082e30ec08c803901a60112003c0090092008c010825f140a162c01c84f501a6) (ReplayFast.packedGroup 1 0x28003005a002c00680090046001c0db81cf0002154411a80bb0142032c01c8015004e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20301 : (runProg 6 (evenMask 217) (s20301,get4 s20301 0) p20301).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h40 h56 h64 h72 h76 h79 h80 h92 h103 h108 h120 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u96 := (R u80 (R u79 (R u76 Z809 76) 79) 80)
  have u112 := (R u80 (R u79 (R u76 Z810 76) 79) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u127 (R u93 (R u79 Z1595 79) 93) 127)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u79 Z2424 79) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u123 := (R (R u127 (R (R (R Z3260 u95 95) u111 111) u125 125) 127) u128 128)
  have u119 := (R (R u127 (R (R (R Z3261 u95 95) u111 111) u125 125) 127) u128 128)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u115 := (R u123 (R u119 (R u113 Z2612 113) 119) 123)
  have u55 := (R u119 Z2787 119)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s20301 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4874 u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u119 Z1181 119),(R (R Z6971 u24 24) u92 92),(R u119 Z1181 119),(R u119 Z1181 119)⟩,(R u45 (R Z2312 u13 13) 45),Z3574⟩,⟨⟨(R u76 Z181 76),Z5444,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u29 Z1468 29),(R Z7524 u108 108),(R u29 Z1468 29),(R u29 Z1468 29)⟩,Z2574,Z3827⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5598 u96 96),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u39 Z1770 39),(R (R Z7712 u92 92) u108 108),(R u39 Z1770 39),(R u39 Z1770 39)⟩,Z2961,(R Z4403 u112 112)⟩,⟨⟨Z993,(R Z5741 u96 96),Z993,Z993⟩,(R u39 Z1990 39),(R Z3209 u125 125),Z4668⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5329 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1281 93),(R Z7109 u24 24),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 Z2361 109),Z3619⟩,⟨⟨(R u14 Z267 14),(R Z5489 u112 112),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z7579 u92 92),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,Z2674,Z3874⟩,⟨⟨(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111),Z5623,(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111),(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111)⟩,⟨Z1828,(R Z7770 u40 40),Z1828,Z1828⟩,Z2983,Z4458⟩,⟨⟨Z1034,(R Z5838 u112 112),Z1034,Z1034⟩,(R u109 Z2115 109),Z3341,(R (R Z4794 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5368 u96 96) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1329,(R (R (R Z7271 u40 40) u64 64) u128 128),Z1329,Z1329⟩,(R u49 Z2499 49),Z3679⟩,⟨⟨Z354,Z5526,Z354,Z354⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z7637 u24 24) u92 92),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,Z2759,(R Z4022 u72 72)⟩,⟨⟨Z908,Z5669,Z908,Z908⟩,⟨(R Z1868 u108 108),(R (R Z7847 u64 64) u128 128),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u127 (R u123 Z3026 123) 127),(R Z4525 u96 96)⟩,⟨⟨(R u93 Z1088 93),(R (R Z6730 u64 64) u128 128),(R u93 Z1088 93),(R u93 Z1088 93)⟩,(R Z2184 u108 108),Z3451,(R Z4823 u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5422,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1383 u59 59),(R (R (R Z7382 u64 64) u108 108) u128 128),(R Z1383 u59 59),(R Z1383 u59 59)⟩,(R u49 Z2526 49),Z3760⟩,⟨⟨(R u76 Z489 76),(R Z5567 u112 112),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1734,(R (R Z7668 u24 24) u108 108),Z1734,Z1734⟩,(R (R u56 (R (R (R Z2864 u24 24) u40 40) u55 55) 56) u64 64),Z4292⟩,⟨⟨Z953,(R Z5710 u96 96),Z953,Z953⟩,Z1951,(R (R Z3075 u59 59) u64 64),Z4584⟩,⟨⟨Z1138,(R (R Z6831 u40 40) u92 92),Z1138,Z1138⟩,Z2248,Z3506,(R (R Z4844 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4889 u72 72) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1195 u95 95),(R (R (R Z6981 u24 24) u64 64) u128 128),(R Z1195 u95 95),(R Z1195 u95 95)⟩,(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z3585⟩,⟨⟨(R u1 Z195 1),Z5452,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1474 29),(R (R Z7538 u64 64) u128 128),(R u29 Z1474 29),(R u29 Z1474 29)⟩,Z2628,Z3832⟩,⟨⟨(R u79 Z555 79),(R (R Z5603 u96 96) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1789,(R (R (R Z7731 u64 64) u92 92) u128 128),Z1789,Z1789⟩,Z2965,(R Z4425 u96 96)⟩,⟨⟨Z1003,Z5759,Z1003,Z1003⟩,(R (R (R u39 Z2001 39) u40 40) u55 55),Z3320,(R Z4697 u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5335 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1293 93),(R (R Z7120 u40 40) u92 92),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u45 (R u39 Z2384 39) 45),Z3635⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z5500 u112 112),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u29 Z1507 29),(R (R (R Z7587 u64 64) u92 92) u128 128),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R Z2678 u115 115),Z3878⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5641,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1843 u40 40),(R (R (R Z7781 u64 64) u108 108) u128 128),(R Z1843 u40 40),(R Z1843 u40 40)⟩,Z2987,Z4486⟩,⟨⟨(R Z1040 u92 92),(R Z5854 u112 112),(R Z1040 u92 92),(R Z1040 u92 92)⟩,Z2133,Z3357,(R (R Z4802 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5379,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1343,(R Z7309 u92 92),Z1343,Z1343⟩,(R u113 Z2508 113),Z3708⟩,⟨⟨(R u1 Z408 1),(R Z5532 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z7644 u24 24) u40 40),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,Z2777,(R (R Z4032 u72 72) u112 112)⟩,⟨⟨Z923,Z5677,Z923,Z923⟩,(R u45 (R u39 Z1873 39) 45),(R u127 (R u123 Z3032 123) 127),(R Z4532 u96 96)⟩,⟨⟨(R Z1116 u24 24),(R Z6795 u92 92),(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R Z2188 u108 108),Z3456,(R Z4828 u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5428,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1414,Z7495,Z1414,Z1414⟩,(R u49 Z2531 49),Z3764⟩,⟨⟨Z505,Z5575,Z505,Z505⟩,⟨Z1749,(R (R (R Z7681 u24 24) u64 64) u128 128),Z1749,Z1749⟩,(R Z2916 u59 59),(R Z4296 u112 112)⟩,⟨⟨Z962,(R Z5715 u96 96),Z962,Z962⟩,Z1961,(R (R (R Z3104 u92 92) u108 108) u128 128),(R Z4602 u112 112)⟩,⟨⟨Z1145,(R (R Z6847 u64 64) u128 128),Z1145,Z1145⟩,Z2256,Z3528,(R (R Z4850 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4896 u72 72) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z1251 u72 72) u96 96) u120 120),(R (R Z7000 u64 64) u128 128),(R (R (R Z1251 u72 72) u96 96) u120 120),(R (R (R Z1251 u72 72) u96 96) u120 120)⟩,(R u45 Z2332 45),Z3595⟩,⟨⟨(R u65 Z233 65),(R Z5458 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z7560 u64 64) u128 128),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,(R u56 Z2645 56),Z3848⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z5610,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R Z1815 u115 115),(R Z7742 u40 40),(R Z1815 u115 115),(R Z1815 u115 115)⟩,Z2970,Z4442⟩,⟨⟨Z1016,Z5786,Z1016,Z1016⟩,(R (R (R Z2079 u72 72) u103 103) u120 120),Z3325,(R Z4702 u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5342,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1310,(R (R (R Z7157 u64 64) u108 108) u128 128),Z1310,Z1310⟩,(R (R Z2458 u16 16) u64 64),Z3642⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z5515,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u93 Z1531 93),(R (R (R Z7611 u40 40) u64 64) u128 128),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u119 (R u113 Z2719 113) 119),Z3947⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5653 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1850,(R (R Z7798 u40 40) u108 108),Z1850,Z1850⟩,Z2991,(R Z4496 u112 112)⟩,⟨⟨(R u29 Z1056 29),(R (R Z6027 u64 64) u128 128),(R u29 Z1056 29),(R u29 Z1056 29)⟩,Z2151,Z3393,(R (R Z4808 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5398 u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1357 u92 92),(R (R Z7335 u24 24) u40 40),(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R u113 Z2516 113),Z3726⟩,⟨⟨(R Z455 u77 77),(R (R Z5537 u96 96) u112 112),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7653 u24 24) u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z2781 u120 120),(R Z4044 u72 72)⟩,⟨⟨Z927,Z5691,Z927,Z927⟩,(R u109 Z1917 109),(R u127 (R u123 Z3044 123) 127),(R (R Z4536 u96 96) u112 112)⟩,⟨⟨(R Z1121 u24 24),Z6812,(R Z1121 u24 24),(R Z1121 u24 24)⟩,(R Z2212 u59 59),Z3491,(R (R Z4833 u72 72) u112 112)⟩⟩,⟨⟨⟨Z141,Z5433,Z141,Z141⟩,⟨Z1420,(R Z7507 u24 24),Z1420,Z1420⟩,(R u113 Z2551 113),Z3773⟩,⟨⟨(R (R Z533 u12 12) u15 15),(R Z5587 u96 96),(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨Z1755,(R (R (R Z7696 u64 64) u92 92) u128 128),Z1755,Z1755⟩,(R u123 (R u113 Z2933 113) 123),(R Z4326 u96 96)⟩,⟨⟨Z983,(R Z5722 u96 96),Z983,Z983⟩,Z1967,(R Z3180 u64 64),Z4616⟩,⟨⟨Z1160,(R (R (R Z6862 u40 40) u64 64) u128 128),Z1160,Z1160⟩,(R Z2268 u12 12),Z3536,(R (R Z4856 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5317,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 Z1255 29),(R Z7010 u40 40),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u45 Z2337 45),Z3615⟩,⟨⟨(R u14 Z258 14),(R Z5468 u112 112),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),(R (R Z7570 u24 24) u40 40),(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125)⟩,Z2652,Z3861⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z5618,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1821,(R (R (R Z7753 u64 64) u108 108) u128 128),Z1821,Z1821⟩,Z2976,(R Z4449 u112 112)⟩,⟨⟨Z1025,Z5804,Z1025,Z1025⟩,Z2083,Z3333,Z4724⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5353,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1322,(R Z7239 u92 92),Z1322,Z1322⟩,(R u49 Z2490 49),Z3656⟩,⟨⟨(R u39 Z310 39),(R Z5521 u96 96),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u29 Z1554 29),(R (R Z7633 u24 24) u92 92),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u56 Z2748 56),(R Z4002 u72 72)⟩,⟨⟨Z904,(R Z5660 u96 96),Z904,Z904⟩,⟨Z1860,(R (R (R Z7816 u40 40) u64 64) u128 128),Z1860,Z1860⟩,Z2995,(R Z4515 u96 96)⟩,⟨⟨(R u93 Z1076 93),(R (R Z6451 u24 24) u92 92),(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2159,Z3401,(R (R Z4815 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5410 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1362,(R (R Z7361 u64 64) u128 128),Z1362,Z1362⟩,(R (R u113 Z2521 113) u115 115),Z3739⟩,⟨⟨(R u14 Z476 14),Z5548,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z7660 u24 24) u40 40) u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2786 u120 120),(R Z4270 u96 96)⟩,⟨⟨Z936,(R Z5699 u112 112),Z936,Z936⟩,Z1943,Z3067,Z4564⟩,⟨⟨Z1133,(R Z6824 u24 24),Z1133,Z1133⟩,Z2243,Z3498,(R Z4839 u72 72)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z5438 u112 112),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1428,(R (R Z7515 u92 92) u108 108),Z1428,Z1428⟩,(R u113 Z2555 113),Z3811⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z5592,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1761,(R (R (R Z7704 u64 64) u92 92) u128 128),Z1761,Z1761⟩,Z2952,(R Z4352 u112 112)⟩,⟨⟨(R Z988 u115 115),(R Z5735 u96 96),(R Z988 u115 115),(R Z988 u115 115)⟩,Z1973,(R (R Z3205 u125 125) u128 128),(R Z4656 u112 112)⟩,⟨⟨(R (R Z1172 u24 24) u55 55),(R Z6893 u40 40),(R (R Z1172 u24 24) u55 55),(R (R Z1172 u24 24) u55 55)⟩,(R u45 Z2300 45),Z3543,(R Z4865 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4883 u72 72),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u119 Z1184 119),(R Z6972 u24 24),(R u119 Z1184 119),(R u119 Z1184 119)⟩,(R u109 Z2314 109),Z3575⟩,⟨⟨(R u76 Z182 76),Z5447,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u29 Z1469 29),Z7526,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u49 Z2578 49),Z3829⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z5599 u96 96),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u39 Z1782 39),(R (R (R (R Z7717 u64 64) u92 92) u108 108) u128 128),(R u39 Z1782 39),(R u39 Z1782 39)⟩,Z2962,(R Z4404 u112 112)⟩,⟨⟨Z997,(R (R Z5744 u96 96) u112 112),Z997,Z997⟩,(R u39 Z1995 39),Z3317,(R Z4676 u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5331,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1286 93),(R (R Z7110 u24 24) u40 40),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2363 109),Z3620⟩,⟨⟨Z270,Z5491,Z270,Z270⟩,⟨(R u29 Z1504 29),(R (R Z7581 u92 92) u108 108),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R (R Z2675 u115 115) u120 120),Z3875⟩,⟨⟨Z830,(R Z5633 u112 112),Z830,Z830⟩,⟨Z1832,(R Z7773 u40 40),Z1832,Z1832⟩,Z2984,Z4462⟩,⟨⟨(R Z1036 u92 92),(R Z5844 u112 112),(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R u109 Z2116 109),Z3351,(R Z4796 u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5371 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1330,(R Z7275 u108 108),Z1330,Z1330⟩,(R u49 Z2502 49),Z3680⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R Z5527 u112 112),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z7638 u24 24) u92 92),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z2768,(R Z4024 u72 72)⟩,⟨⟨Z920,Z5670,Z920,Z920⟩,(R Z1869 u108 108),(R u123 Z3028 123),(R Z4526 u96 96)⟩,⟨⟨Z1091,(R (R Z6763 u64 64) u128 128),Z1091,Z1091⟩,(R Z2185 u108 108),Z3452,(R Z4824 u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5424,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u123 Z1402 123),(R (R Z7396 u64 64) u128 128),(R u123 Z1402 123),(R u123 Z1402 123)⟩,(R u49 Z2528 49),Z3761⟩,⟨⟨(R u76 Z499 76),Z5569,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1735,(R (R Z7670 u24 24) u108 108),Z1735,Z1735⟩,(R (R u56 (R (R (R Z2865 u24 24) u40 40) u55 55) 56) u64 64),(R Z4293 u112 112)⟩,⟨⟨Z954,(R Z5711 u96 96),Z954,Z954⟩,Z1953,(R (R Z3077 u59 59) u64 64),Z4596⟩,⟨⟨Z1142,(R Z6833 u92 92),Z1142,Z1142⟩,Z2250,Z3517,(R Z4846 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4891 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1228,(R (R Z6984 u40 40) u92 92),Z1228,Z1228⟩,Z2329,Z3589⟩,⟨⟨(R u1 Z200 1),(R Z5454 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u29 Z1476 29),(R (R (R Z7545 u40 40) u64 64) u128 128),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u56 Z2633 56),Z3840⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z5605 u96 96),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R (R Z1812 u103 103) u115 115),(R Z7733 u40 40),(R (R Z1812 u103 103) u115 115),(R (R Z1812 u103 103) u115 115)⟩,Z2967,(R Z4426 u96 96)⟩,⟨⟨Z1004,(R Z5769 u112 112),Z1004,Z1004⟩,(R (R (R u39 Z2002 39) u40 40) u55 55),Z3321,(R Z4699 u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5337,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1304,(R (R (R Z7127 u64 64) u92 92) u128 128),Z1304,Z1304⟩,(R u45 (R u39 Z2393 39) 45),Z3637⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z5501 u112 112),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z7596 u64 64) u128 128),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,(R u49 Z2688 49),Z3879⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5644 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1845,(R (R Z7790 u64 64) u128 128),Z1845,Z1845⟩,Z2988,Z4488⟩,⟨⟨(R Z1041 u92 92),(R Z5855 u112 112),(R Z1041 u92 92),(R Z1041 u92 92)⟩,Z2136,Z3359,(R Z4804 u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5380,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1354 u92 92),(R Z7321 u92 92),(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R u113 Z2509 113),Z3710⟩,⟨⟨(R Z429 u13 13),(R Z5533 u96 96),(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1659,(R Z7647 u24 24),Z1659,Z1659⟩,Z2778,(R Z4038 u72 72)⟩,⟨⟨Z924,Z5678,Z924,Z924⟩,(R u45 (R u39 Z1885 39) 45),(R u123 Z3035 123),(R (R Z4533 u96 96) u112 112)⟩,⟨⟨(R Z1117 u24 24),Z6800,(R Z1117 u24 24),(R Z1117 u24 24)⟩,Z2189,Z3458,(R Z4829 u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5429,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1415,(R (R Z7500 u64 64) u128 128),Z1415,Z1415⟩,(R u49 Z2532 49),Z3765⟩,⟨⟨(R Z510 u78 78),(R Z5578 u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1750,(R (R (R Z7686 u24 24) u64 64) u128 128),Z1750,Z1750⟩,(R u123 (R u113 Z2921 113) 123),Z4306⟩,⟨⟨Z967,(R Z5718 u96 96),Z967,Z967⟩,Z1962,(R u45 (R u29 Z3115 29) 45),(R Z4603 u112 112)⟩,⟨⟨Z1146,(R Z6848 u40 40),Z1146,Z1146⟩,Z2259,Z3531,(R (R Z4852 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4901 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1252 u72 72) u96 96) u120 120),(R Z7001 u40 40),(R (R (R Z1252 u72 72) u96 96) u120 120),(R (R (R Z1252 u72 72) u96 96) u120 120)⟩,(R u45 (R u14 Z2333 14) 45),Z3596⟩,⟨⟨(R Z244 u77 77),(R (R Z5459 u96 96) u112 112),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 Z1485 93),(R (R Z7565 u64 64) u128 128),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u56 Z2646 56),Z3849⟩,⟨⟨(R u14 Z688 14),(R Z5612 u112 112),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R (R Z1817 u103 103) u115 115),(R (R (R Z7747 u40 40) u64 64) u128 128),(R (R Z1817 u103 103) u115 115),(R (R Z1817 u103 103) u115 115)⟩,Z2972,Z4444⟩,⟨⟨Z1019,(R Z5797 u112 112),Z1019,Z1019⟩,(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120),Z3326,(R Z4703 u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5343,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1315,Z7210,Z1315,Z1315⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3644⟩,⟨⟨Z300,(R Z5516 u112 112),Z300,Z300⟩,⟨(R u93 Z1533 93),(R (R (R Z7617 u64 64) u108 108) u128 128),(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2734,(R Z3954 u112 112)⟩,⟨⟨Z883,(R Z5656 u96 96),Z883,Z883⟩,⟨Z1851,(R (R (R (R Z7802 u40 40) u64 64) u108 108) u128 128),Z1851,Z1851⟩,Z2992,Z4506⟩,⟨⟨(R u29 Z1057 29),(R Z6055 u24 24),(R u29 Z1057 29),(R u29 Z1057 29)⟩,Z2152,Z3395,(R Z4811 u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5400,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1358,(R (R (R Z7342 u24 24) u64 64) u128 128),Z1358,Z1358⟩,(R u113 Z2517 113),Z3729⟩,⟨⟨Z459,(R Z5539 u96 96),Z459,Z459⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7655 u24 24),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2782 u120 120),Z4254⟩,⟨⟨Z929,(R Z5693 u112 112),Z929,Z929⟩,(R Z1920 u103 103),(R u123 (R Z3049 u115 115) 123),(R Z4544 u96 96)⟩,⟨⟨Z1124,(R (R Z6817 u64 64) u128 128),Z1124,Z1124⟩,(R Z2214 u59 59),Z3493,(R Z4835 u72 72)⟩⟩,⟨⟨⟨Z160,Z5434,Z160,Z160⟩,⟨Z1422,(R (R (R Z7511 u24 24) u64 64) u128 128),Z1422,Z1422⟩,(R u113 Z2552 113),Z3774⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z5588,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨Z1756,(R (R Z7698 u92 92) u108 108),Z1756,Z1756⟩,(R u123 (R u113 Z2934 113) 123),Z4342⟩,⟨⟨(R Z984 u115 115),(R Z5723 u96 96),(R Z984 u115 115),(R Z984 u115 115)⟩,Z1968,(R Z3181 u64 64),Z4650⟩,⟨⟨(R Z1169 u24 24),(R (R (R Z6868 u64 64) u108 108) u128 128),(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R u45 Z2297 45),Z3538,(R (R Z4857 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5321,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u29 Z1266 29),(R (R (R Z7021 u64 64) u108 108) u128 128),(R u29 Z1266 29),(R u29 Z1266 29)⟩,(R u45 (R u14 Z2338 14) 45),Z3616⟩,⟨⟨(R u14 Z261 14),Z5475,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1500,(R Z7572 u24 24),Z1500,Z1500⟩,Z2668,Z3866⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z5619,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1822,(R (R Z7762 u64 64) u128 128),Z1822,Z1822⟩,Z2978,(R Z4450 u112 112)⟩,⟨⟨Z1027,(R Z5808 u112 112),Z1027,Z1027⟩,(R u45 Z2084 45),Z3335,(R Z4786 u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5358 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1323,(R (R (R Z7247 u64 64) u92 92) u128 128),Z1323,Z1323⟩,(R u49 Z2492 49),Z3672⟩,⟨⟨(R u79 Z340 79),Z5522,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u29 Z1555 29),(R (R Z7634 u24 24) u92 92),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u56 Z2749 56),(R (R Z4006 u72 72) u96 96)⟩,⟨⟨Z905,(R Z5661 u96 96),Z905,Z905⟩,⟨Z1863,(R (R (R Z7826 u64 64) u108 108) u128 128),Z1863,Z1863⟩,Z2996,(R Z4516 u96 96)⟩,⟨⟨(R u93 Z1077 93),(R (R (R Z6531 u64 64) u92 92) u128 128),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2171,Z3417,(R Z4817 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5418,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1365,(R Z7363 u108 108),Z1365,Z1365⟩,Z2522,Z3756⟩,⟨⟨(R u14 Z478 14),Z5553,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1712,(R (R Z7664 u24 24) u40 40),Z1712,Z1712⟩,(R u127 (R u119 Z2828 119) 127),Z4280⟩,⟨⟨Z941,(R Z5700 u112 112),Z941,Z941⟩,(R Z1945 u40 40),Z3068,Z4568⟩,⟨⟨Z1134,(R Z6826 u24 24),Z1134,Z1134⟩,Z2244,Z3500,(R Z4840 u72 72)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z5440,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1431,(R Z7516 u92 92),Z1431,Z1431⟩,(R u113 Z2556 113),Z3813⟩,⟨⟨(R u76 Z541 76),(R Z5593 u112 112),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1762,(R (R (R Z7705 u40 40) u92 92) u108 108),Z1762,Z1762⟩,Z2953,Z4362⟩,⟨⟨Z989,(R Z5736 u96 96),Z989,Z989⟩,Z1974,(R (R Z3206 u125 125) u128 128),Z4662⟩,⟨⟨(R (R Z1173 u24 24) u55 55),(R Z6909 u40 40),(R (R Z1173 u24 24) u55 55),(R (R Z1173 u24 24) u55 55)⟩,(R u45 Z2302 45),Z3564,(R Z4870 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4884 u72 72) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1186,(R (R Z6974 u24 24) u40 40),Z1186,Z1186⟩,(R u109 Z2315 109),Z3581⟩,⟨⟨(R u76 Z187 76),Z5448,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u29 Z1470 29),(R (R Z7530 u64 64) u128 128),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u49 Z2579 49),Z3830⟩,⟨⟨(R u76 Z546 76),(R Z5601 u96 96),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u39 Z1783 39),(R (R (R Z7722 u64 64) u92 92) u128 128),(R u39 Z1783 39),(R u39 Z1783 39)⟩,Z2963,Z4421⟩,⟨⟨Z998,(R (R Z5745 u96 96) u112 112),Z998,Z998⟩,(R (R (R u39 Z1998 39) u40 40) u55 55),Z3318,Z4686⟩⟩,⟨⟨⟨Z35,Z5333,Z35,Z35⟩,⟨(R u93 Z1287 93),(R (R (R Z7117 u24 24) u64 64) u128 128),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R (R Z2381 u78 78) u112 112),Z3632⟩,⟨⟨Z283,Z5496,Z283,Z283⟩,⟨(R u29 Z1505 29),(R Z7582 u92 92),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R (R Z2676 u115 115) u120 120),Z3876⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5636,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1833,(R (R (R Z7775 u40 40) u64 64) u128 128),Z1833,Z1833⟩,Z2985,Z4464⟩,⟨⟨(R Z1037 u92 92),(R Z5845 u112 112),(R Z1037 u92 92),(R Z1037 u92 92)⟩,(R u109 Z2122 109),Z3352,(R Z4799 u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5373,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1341,(R (R (R Z7277 u64 64) u108 108) u128 128),Z1341,Z1341⟩,(R u49 Z2505 49),Z3686⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z5529,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z7640 u24 24) u92 92),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,Z2769,(R (R Z4030 u72 72) u112 112)⟩,⟨⟨Z921,Z5674,Z921,Z921⟩,(R Z1870 u108 108),(R u123 Z3029 123),(R Z4528 u96 96)⟩,⟨⟨Z1095,(R (R Z6778 u64 64) u128 128),Z1095,Z1095⟩,(R Z2186 u108 108),Z3454,(R Z4826 u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5425,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u123 Z1406 123),(R Z7489 u24 24),(R u123 Z1406 123),(R u123 Z1406 123)⟩,(R u49 Z2529 49),Z3762⟩,⟨⟨(R u76 Z500 76),(R Z5572 u112 112),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1736,(R (R (R (R Z7672 u24 24) u64 64) u108 108) u128 128),Z1736,Z1736⟩,(R u49 Z2901 49),(R Z4294 u112 112)⟩,⟨⟨Z959,(R (R Z5712 u96 96) u112 112),Z959,Z959⟩,Z1956,(R Z3078 u64 64),Z4600⟩,⟨⟨Z1143,(R (R (R Z6838 u64 64) u92 92) u128 128),Z1143,Z1143⟩,Z2253,Z3521,(R Z4847 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4892 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1248 u72 72) u96 96),(R (R (R Z6991 u64 64) u92 92) u128 128),(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,(R u45 Z2330 45),Z3591⟩,⟨⟨(R u65 Z221 65),(R Z5455 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1477 29),(R Z7547 u108 108),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u56 Z2634 56),Z3843⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z5606 u96 96),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R Z1813 u103 103),(R (R Z7740 u64 64) u128 128),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2968,Z4430⟩,⟨⟨Z1005,Z5771,Z1005,Z1005⟩,(R (R (R Z2077 u103 103) u112 112) u120 120),Z3323,(R Z4700 u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5338,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1307,(R (R Z7144 u64 64) u128 128),Z1307,Z1307⟩,(R (R Z2456 u40 40) u64 64),Z3639⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z5509,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u29 Z1509 29),(R Z7598 u108 108),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u119 (R u113 Z2708 113) 119),Z3881⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5645 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1847,(R (R Z7795 u64 64) u128 128),Z1847,Z1847⟩,Z2989,Z4492⟩,⟨⟨Z1042,Z5860,Z1042,Z1042⟩,Z2145,Z3373,(R Z4806 u72 72)⟩⟩,⟨⟨⟨Z88,(R Z5385 u112 112),Z88,Z88⟩,⟨(R Z1355 u92 92),(R (R Z7331 u64 64) u128 128),(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u113 Z2510 113),Z3715⟩,⟨⟨(R u65 Z446 65),(R Z5535 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z7651 u24 24) u64 64) u128 128),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2779,(R Z4040 u72 72)⟩,⟨⟨Z925,(R Z5688 u112 112),Z925,Z925⟩,(R u109 Z1905 109),(R u127 (R u123 Z3037 123) 127),(R (R Z4534 u96 96) u112 112)⟩,⟨⟨(R Z1118 u24 24),(R (R Z6805 u64 64) u128 128),(R Z1118 u24 24),(R Z1118 u24 24)⟩,Z2198,Z3488,(R Z4831 u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5431,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1417,(R (R Z7501 u24 24) u92 92),Z1417,Z1417⟩,(R u113 Z2549 113),Z3767⟩,⟨⟨Z512,(R Z5579 u112 112),Z512,Z512⟩,⟨Z1752,(R (R Z7689 u40 40) u92 92),Z1752,Z1752⟩,(R u113 Z2927 113),Z4318⟩,⟨⟨Z970,(R Z5719 u96 96),Z970,Z970⟩,Z1963,(R u45 (R u29 Z3124 29) 45),(R Z4604 u112 112)⟩,⟨⟨Z1147,(R (R Z6855 u64 64) u128 128),Z1147,Z1147⟩,(R Z2266 u12 12),Z3533,(R (R Z4853 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5313,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z1253 u72 72) u96 96) u120 120),(R (R Z7008 u64 64) u128 128),(R (R (R Z1253 u72 72) u96 96) u120 120),(R (R (R Z1253 u72 72) u96 96) u120 120)⟩,(R u45 Z2335 45),Z3613⟩,⟨⟨Z247,(R Z5461 u96 96),Z247,Z247⟩,⟨(R u93 Z1486 93),(R (R Z7567 u24 24) u92 92),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u56 Z2647 56),Z3854⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z5614,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1818,(R Z7749 u108 108),Z1818,Z1818⟩,Z2973,Z4446⟩,⟨⟨Z1021,Z5799,Z1021,Z1021⟩,(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120),Z3327,(R Z4704 u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5347 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1317,(R Z7216 u92 92),Z1317,Z1317⟩,(R (R (R Z2460 u16 16) u40 40) u64 64),Z3647⟩,⟨⟨(R u39 Z304 39),Z5518,(R u39 Z304 39),(R u39 Z304 39)⟩,⟨(R u93 Z1535 93),(R (R Z7626 u64 64) u128 128),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u56 Z2736 56),(R Z3986 u72 72)⟩,⟨⟨Z894,(R Z5657 u96 96),Z894,Z894⟩,⟨Z1854,(R (R (R Z7807 u40 40) u64 64) u128 128),Z1854,Z1854⟩,Z2993,Z4508⟩,⟨⟨Z1065,(R Z6071 u40 40),Z1065,Z1065⟩,Z2156,Z3397,(R Z4813 u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5403 u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1359 u92 92),(R Z7347 u92 92),(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u113 Z2518 113),Z3733⟩,⟨⟨(R u14 Z465 14),(R Z5540 u96 96),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7657 u24 24),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2783 u120 120),Z4262⟩,⟨⟨Z932,Z5695,Z932,Z932⟩,Z1924,Z3052,(R Z4546 u96 96)⟩,⟨⟨Z1125,(R (R Z6818 u24 24) u92 92),Z1125,Z1125⟩,(R u123 Z2235 123),Z3495,(R Z4836 u72 72)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5436,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1424,(R Z7512 u92 92),Z1424,Z1424⟩,(R u113 Z2553 113),Z3793⟩,⟨⟨(R (R Z535 u12 12) u15 15),Z5589,(R (R Z535 u12 12) u15 15),(R (R Z535 u12 12) u15 15)⟩,⟨Z1758,(R Z7699 u92 92),Z1758,Z1758⟩,Z2946,Z4344⟩,⟨⟨(R Z985 u115 115),(R Z5732 u96 96),(R Z985 u115 115),(R Z985 u115 115)⟩,Z1971,(R Z3182 u64 64),Z4652⟩,⟨⟨(R (R Z1170 u24 24) u55 55),(R (R Z6877 u64 64) u128 128),(R (R Z1170 u24 24) u55 55),(R (R Z1170 u24 24) u55 55)⟩,(R u45 Z2298 45),Z3540,(R Z4861 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5322 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u29 Z1267 29),(R Z7056 u24 24),(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R u45 (R u14 Z2339 14) 45),Z3617⟩,⟨⟨(R u14 Z262 14),(R Z5476 u112 112),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u29 Z1501 29),(R Z7573 u24 24),(R u29 Z1501 29),(R u29 Z1501 29)⟩,Z2669,Z3868⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z5620 u112 112),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1826,(R (R Z7767 u64 64) u128 128),Z1826,Z1826⟩,Z2979,(R Z4451 u112 112)⟩,⟨⟨Z1028,(R Z5809 u112 112),Z1028,Z1028⟩,(R u45 Z2095 45),Z3337,(R (R Z4788 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5363 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1327,(R Z7258 u108 108),Z1327,Z1327⟩,(R u49 Z2494 49),Z3675⟩,⟨⟨(R u79 Z343 79),Z5523,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u29 Z1564 29),(R (R (R Z7635 u24 24) u40 40) u92 92),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u56 Z2750 56),(R (R Z4008 u72 72) u96 96)⟩,⟨⟨Z906,Z5666,Z906,Z906⟩,⟨(R Z1865 u108 108),(R (R (R Z7831 u64 64) u108 108) u128 128),(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2997,(R Z4518 u96 96)⟩,⟨⟨(R u93 Z1082 93),(R (R (R Z6651 u64 64) u108 108) u128 128),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2180,Z3424,(R Z4820 u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5419,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1368,(R (R Z7369 u64 64) u128 128),Z1368,Z1368⟩,(R u49 Z2523 49),Z3758⟩,⟨⟨(R Z483 u12 12),(R Z5554 u112 112),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1723,(R (R (R (R Z7666 u24 24) u40 40) u64 64) u128 128),Z1723,Z1723⟩,(R (R u119 (R (R Z2836 u103 103) u115 115) 119) u120 120),Z4286⟩,⟨⟨Z944,Z5705,Z944,Z944⟩,(R Z1946 u40 40),(R (R Z3073 u59 59) u64 64),(R Z4572 u112 112)⟩,⟨⟨Z1135,(R (R (R Z6828 u24 24) u64 64) u128 128),Z1135,Z1135⟩,Z2245,Z3503,(R Z4842 u72 72)⟩⟩,⟨⟨⟨(R u76 Z175 76),Z5441,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1437 u12 12),(R Z7519 u92 92),(R Z1437 u12 12),(R Z1437 u12 12)⟩,(R u113 Z2557 113),Z3817⟩,⟨⟨(R u76 Z542 76),Z5595,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1763,(R (R Z7706 u40 40) u92 92),Z1763,Z1763⟩,Z2958,Z4394⟩,⟨⟨Z991,(R (R Z5738 u96 96) u112 112),Z991,Z991⟩,Z1975,(R (R Z3207 u125 125) u128 128),Z4664⟩,⟨⟨Z1177,Z6954,Z1177,Z1177⟩,(R u45 Z2303 45),Z3566,(R (R Z4871 u72 72) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4886 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u119 Z1193 119),(R Z6979 u24 24),(R u119 Z1193 119),(R u119 Z1193 119)⟩,(R u109 Z2322 109),Z3582⟩,⟨⟨(R Z190 u72 72),(R Z5449 u112 112),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u29 Z1472 29),(R Z7532 u108 108),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u49 Z2591 49),Z3831⟩,⟨⟨(R u79 Z550 79),(R Z5602 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u39 Z1784 39),(R (R (R Z7726 u64 64) u92 92) u128 128),(R u39 Z1784 39),(R u39 Z1784 39)⟩,Z2964,Z4422⟩,⟨⟨Z999,(R Z5750 u96 96),Z999,Z999⟩,(R (R u39 Z1999 39) u40 40),Z3319,Z4688⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5334,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1292 93),(R Z7119 u92 92),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u45 Z2383 45),Z3633⟩,⟨⟨Z292,Z5497,Z292,Z292⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z7585 u92 92),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,(R (R Z2677 u115 115) u120 120),Z3877⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5638 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1840 u40 40),(R Z7776 u108 108),(R Z1840 u40 40),(R Z1840 u40 40)⟩,Z2986,(R Z4470 u96 96)⟩,⟨⟨(R Z1039 u92 92),Z5850,(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u109 Z2128 109),Z3355,(R Z4800 u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5375,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1342,(R (R Z7291 u64 64) u128 128),Z1342,Z1342⟩,(R u113 Z2507 113),Z3688⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z5530,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R (R Z7642 u24 24) u64 64) u92 92) u128 128),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,Z2770,(R (R Z4031 u72 72) u112 112)⟩,⟨⟨Z922,(R Z5675 u112 112),Z922,Z922⟩,Z1871,(R u127 (R u123 Z3031 123) 127),(R Z4529 u96 96)⟩,⟨⟨Z1114,Z6793,Z1114,Z1114⟩,Z2187,Z3455,(R (R Z4827 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5426 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1407 u92 92) u95 95),(R Z7490 u92 92),(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,(R u49 Z2530 49),Z3763⟩,⟨⟨(R u76 Z501 76),Z5574,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1737,(R (R (R Z7677 u24 24) u64 64) u128 128),Z1737,Z1737⟩,(R u49 Z2902 49),(R Z4295 u112 112)⟩,⟨⟨Z960,(R Z5714 u96 96),Z960,Z960⟩,Z1960,(R u123 Z3080 123),(R Z4601 u112 112)⟩,⟨⟨Z1144,(R Z6840 u40 40),Z1144,Z1144⟩,Z2254,Z3527,(R (R Z4849 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4895 u72 72) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z6993 u40 40),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,(R u45 Z2331 45),Z3594⟩,⟨⟨(R u65 Z232 65),(R Z5457 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1481 29),(R (R (R Z7551 u64 64) u108 108) u128 128),(R u29 Z1481 29),(R u29 Z1481 29)⟩,(R u56 Z2639 56),Z3847⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z5608,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R (R Z1814 u103 103) u115 115),(R (R Z7741 u40 40) u108 108),(R (R Z1814 u103 103) u115 115),(R (R Z1814 u103 103) u115 115)⟩,Z2969,Z4432⟩,⟨⟨Z1009,(R Z5781 u112 112),Z1009,Z1009⟩,(R (R (R Z2078 u72 72) u103 103) u112 112),Z3324,(R Z4701 u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5341 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1309,(R (R Z7145 u40 40) u108 108),Z1309,Z1309⟩,(R (R Z2457 u16 16) u40 40),Z3641⟩,⟨⟨(R Z298 u78 78),(R Z5510 u96 96),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z7604 u64 64) u128 128),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,(R u113 Z2714 113),Z3946⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5650,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1848,(R (R Z7797 u40 40) u108 108),Z1848,Z1848⟩,Z2990,(R Z4494 u112 112)⟩,⟨⟨(R u29 Z1044 29),(R Z5866 u112 112),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2150,Z3375,(R Z4807 u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5387,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1356 u92 92),(R (R Z7332 u24 24) u92 92),(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u113 Z2515 113),Z3716⟩,⟨⟨(R u65 Z447 65),(R Z5536 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7652 u24 24) u40 40),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2780,(R Z4042 u72 72)⟩,⟨⟨Z926,Z5690,Z926,Z926⟩,(R u109 Z1906 109),(R u127 (R u123 Z3038 123) 127),(R (R Z4535 u96 96) u112 112)⟩,⟨⟨(R Z1119 u24 24),(R Z6807 u92 92),(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R Z2210 u59 59),Z3489,(R Z4832 u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5432 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1418,(R Z7506 u24 24),Z1418,Z1418⟩,(R u113 Z2550 113),Z3769⟩,⟨⟨Z528,Z5584,Z528,Z528⟩,⟨Z1753,(R (R Z7690 u92 92) u108 108),Z1753,Z1753⟩,(R u113 Z2928 113),Z4322⟩,⟨⟨Z979,(R (R Z5720 u96 96) u112 112),Z979,Z979⟩,Z1965,Z3158,Z4612⟩,⟨⟨Z1148,(R (R Z6856 u40 40) u108 108),Z1148,Z1148⟩,(R Z2267 u12 12),Z3534,(R (R (R Z4854 u72 72) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5314,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1254,(R (R Z7009 u40 40) u108 108),Z1254,Z1254⟩,(R u45 (R u14 Z2336 14) 45),Z3614⟩,⟨⟨(R u14 Z249 14),(R Z5462 u96 96),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u93 Z1493 93),(R Z7568 u24 24),(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2648,Z3860⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z5615,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1820,(R Z7751 u108 108),Z1820,Z1820⟩,Z2975,Z4448⟩,⟨⟨Z1022,(R Z5802 u112 112),Z1022,Z1022⟩,(R (R (R Z2082 u72 72) u112 112) u120 120),Z3328,Z4722⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5349,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1321,(R (R Z7227 u24 24) u92 92),Z1321,Z1321⟩,(R (R (R Z2461 u16 16) u40 40) u64 64),Z3649⟩,⟨⟨(R u39 Z307 39),Z5519,(R u39 Z307 39),(R u39 Z307 39)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z7631 u64 64) u128 128),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,(R u56 Z2745 56),(R Z3998 u72 72)⟩,⟨⟨Z895,(R (R Z5658 u96 96) u112 112),Z895,Z895⟩,⟨Z1856,(R (R (R Z7811 u40 40) u64 64) u128 128),Z1856,Z1856⟩,Z2994,(R Z4513 u96 96)⟩,⟨⟨(R u93 Z1070 93),(R Z6187 u24 24),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2157,Z3399,(R Z4814 u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5409 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1360,(R (R (R Z7352 u64 64) u92 92) u128 128),Z1360,Z1360⟩,(R u113 Z2519 113),Z3735⟩,⟨⟨(R u14 Z466 14),(R Z5546 u112 112),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z7659 u24 24) u64 64) u128 128),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2784 u120 120),Z4266⟩,⟨⟨Z933,Z5696,Z933,Z933⟩,Z1930,Z3066,(R Z4548 u96 96)⟩,⟨⟨Z1132,(R Z6819 u24 24),Z1132,Z1132⟩,(R (R Z2237 u108 108) u111 111),Z3496,(R (R Z4838 u72 72) u96 96)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5437,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1426,(R Z7513 u92 92),Z1426,Z1426⟩,(R u113 Z2554 113),Z3799⟩,⟨⟨(R (R Z537 u12 12) u15 15),Z5591,(R (R Z537 u12 12) u15 15),(R (R Z537 u12 12) u15 15)⟩,⟨Z1760,(R Z7702 u92 92),Z1760,Z1760⟩,Z2947,(R Z4350 u112 112)⟩,⟨⟨(R Z986 u115 115),(R (R Z5733 u96 96) u112 112),(R Z986 u115 115),(R Z986 u115 115)⟩,Z1972,Z3201,(R Z4654 u112 112)⟩,⟨⟨(R (R Z1171 u24 24) u55 55),(R (R Z6882 u64 64) u128 128),(R (R Z1171 u24 24) u55 55),(R (R Z1171 u24 24) u55 55)⟩,(R u45 Z2299 45),Z3542,(R (R Z4863 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5328,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u29 Z1273 29),(R (R Z7107 u24 24) u92 92),(R u29 Z1273 29),(R u29 Z1273 29)⟩,(R u109 Z2360 109),Z3618⟩,⟨⟨Z263,Z5488,Z263,Z263⟩,⟨(R u29 Z1502 29),(R (R (R Z7577 u24 24) u64 64) u128 128),(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2670,Z3873⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z5622,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨Z1827,(R (R Z7769 u40 40) u108 108),Z1827,Z1827⟩,Z2982,(R Z4452 u112 112)⟩,⟨⟨Z1031,Z5814,Z1031,Z1031⟩,(R u109 Z2110 109),Z3339,(R Z4793 u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5367 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1328,(R (R Z7264 u64 64) u128 128),Z1328,Z1328⟩,(R u49 Z2496 49),Z3677⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5525,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R (R Z7636 u24 24) u92 92) u108 108),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,Z2754,(R Z4016 u72 72)⟩,⟨⟨Z907,(R Z5667 u112 112),Z907,Z907⟩,⟨(R Z1866 u108 108),(R (R Z7841 u64 64) u128 128),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2998,(R Z4520 u96 96)⟩,⟨⟨(R u93 Z1083 93),(R Z6723 u40 40),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R Z2183 u108 108),Z3427,(R (R Z4821 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5420 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1382 u59 59),(R (R (R Z7376 u40 40) u64 64) u128 128),(R Z1382 u59 59),(R Z1382 u59 59)⟩,(R u49 Z2525 49),Z3759⟩,⟨⟨(R u76 Z488 76),Z5556,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1733,(R (R Z7667 u24 24) u108 108),Z1733,Z1733⟩,(R (R u56 (R (R Z2862 u24 24) u55 55) 56) u64 64),Z4288⟩,⟨⟨Z945,(R Z5708 u96 96),Z945,Z945⟩,(R Z1948 u40 40),(R (R Z3074 u59 59) u64 64),Z4580⟩,⟨⟨Z1136,(R Z6830 u92 92),Z1136,Z1136⟩,Z2247,Z3505,(R Z4843 u72 72)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z5443 u96 96),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R Z1439 u12 12),(R (R (R Z7521 u64 64) u92 92) u128 128),(R Z1439 u12 12),(R Z1439 u12 12)⟩,(R u113 Z2558 113),Z3823⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z5596,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1765,(R (R (R (R Z7711 u40 40) u64 64) u92 92) u128 128),Z1765,Z1765⟩,Z2959,Z4396⟩,⟨⟨Z992,(R Z5740 u96 96),Z992,Z992⟩,Z1976,(R (R Z3208 u125 125) u128 128),Z4666⟩,⟨⟨(R u119 Z1178 119),(R Z6963 u40 40),(R u119 Z1178 119),(R u119 Z1178 119)⟩,(R u45 Z2306 45),Z3572,(R Z4873 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20301 ok20301)
