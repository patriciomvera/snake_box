import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s23195 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11543273516) (lf 57349) (lf 57349)) (node (lf 86441664369572064459407374) (lf 7084333445201925619756) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953559221) (lf 140750777180230) (lf 12953559221) (lf 12953559221)) (lf 15906676901)) (node (node (lf 79791760605869320014209028) (lf 783705505234534416) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57727112224777) (lf 117659824472116) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436416069) (lf 8781695088973470040072) (lf 5436416069) (lf 5436416069)) (lf 16577880243)) (node (node (lf 783713206178758790) (lf 711654508132024348) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3154452497) (lf 14227996756) (lf 3154452497) (lf 3154452497)) (node (lf 16309215443) (lf 17181212708) (lf 16309215443) (lf 16309215443)) (lf 3522845)) (node (node (lf 84023517546404981246148614) (lf 8264961087021922041886) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107859607) (lf 936833944576983060) (lf 101717107859607) (lf 101717107859607)) (node (lf 1663131) (lf 936849882932084792) (lf 1663131) (lf 1663131)) (lf 3408225))) (node (node (node (lf 1597587) (lf 105564055928896) (lf 1597587) (lf 1597587)) (node (lf 88255274414894044227608610) (lf 11543314476) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4228243487) (lf 78074452492296) (lf 4228243487) (lf 4228243487)) (lf 16577847527)) (node (node (lf 5033271307) (lf 9664299024) (lf 5033271307) (lf 5033271307)) (node (lf 1044936279962468516) (lf 12885491776) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 59928820162573) (lf 81373390077966) (lf 59928820162573) (lf 59928820162573)) (lf 1112522164304265398)) (node (node (lf 114358941237388) (lf 7896026204447548293148) (lf 114358941237388) (lf 114358941237388)) (node (lf 11216124835161132302352) (lf 10402988040) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 134155184283796) (lf 13288128580) (lf 134155184283796) (lf 134155184283796)) (lf 3178801)) (node (node (lf 7895918115861830975622) (lf 954849989938020382) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737953558569) (lf 1269828) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510338127) (lf 1098987168514752580) (lf 6510338127) (lf 6510338127)) (lf 3449251))) (node (node (node (lf 11074117765) (lf 15033172035) (lf 11074117765) (lf 11074117765)) (node (lf 88858040197222780681601030) (lf 819750794927980590) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 140750441906360) (lf 114358336749576) (lf 140750441906360) (lf 140750441906360)) (lf 15638233256)) (node (node (lf 95117487743115) (lf 8264898033328603856920) (lf 95117487743115) (lf 95117487743115)) (node (lf 7315234829) (lf 12885819456) (lf 7315234829) (lf 7315234829)) (node (lf 44535523156041) (lf 8781587005880947834894) (lf 44535523156041) (lf 44535523156041)) (lf 140753327849660)) (node (node (lf 46731190542357) (lf 7896161312436369653788) (lf 46731190542357) (lf 46731190542357)) (node (lf 93091568025198314593337364) (lf 10403020812) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568553853078) (lf 135253889826896) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3506497)) (node (node (lf 84122774184073) (lf 783718699374067752) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107974313) (lf 1062939682415673380) (lf 101717107974313) (lf 101717107974313)) (node (lf 843877) (lf 9076870049835984470086) (lf 843877) (lf 843877)) (lf 878297595318222876))) (node (node (node (lf 13355786375) (lf 86871082516496) (lf 13355786375) (lf 13355786375)) (node (lf 8486322024707295297670) (lf 116559910174766) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821732469624815622) (lf 8560117987306438590472) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16040935654)) (node (node (lf 43433863536651) (lf 105563317338136) (lf 43433863536651) (lf 43433863536651)) (node (lf 61026049777679) (lf 1008922871206674508) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750363153) (lf 114359276273686) (lf 53331750363153) (lf 53331750363153)) (lf 3326217)) (node (node (lf 117108525670533) (lf 756691606333358110) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002839869819446395028) (lf 747682759824424974) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 794697) (lf 891802890871013412) (lf 794697) (lf 794697)) (lf 3539277)) (node (node (lf 1269899) (lf 963862685005971496) (lf 1269899) (lf 1269899)) (node (lf 94905178124558540946620442) (lf 1044936279022436408) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1990851) (lf 107213658587176)))) (node (node (node (node (lf 1106053) (lf 95668450983982) (lf 1106053) (lf 1106053)) (node (lf 999903581552459926) (lf 95669054717996) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12685058221) (lf 1098992668690514000) (lf 12685058221) (lf 12685058221)) (lf 7986815079)) (node (node (lf 84122371432581) (lf 819734301850910736) (lf 84122371432581) (lf 84122371432581)) (node (lf 57728185999369) (lf 8265006136212335362102) (lf 57728185999369) (lf 57728185999369)) (node (lf 4899512329) (lf 78074720927756) (lf 4899512329) (lf 4899512329)) (lf 7852433461)) (node (node (lf 1140973577) (lf 7822176177757792567324) (lf 1140973577) (lf 1140973577)) (node (lf 7583686673) (lf 15033303136) (lf 7583686673) (lf 7583686673)) (node (lf 1744981) (lf 127554489745446) (lf 1744981) (lf 1744981)) (lf 3473695)) (node (node (lf 87421443301511) (lf 7896071241543333707806) (lf 87421443301511) (lf 87421443301511)) (node (lf 135801968320663) (lf 738675561106538518) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321741) (lf 9076689898154307928120) (lf 6510321741) (lf 6510321741)) (lf 3162467))) (node (node (node (lf 1409359877) (lf 10939383880) (lf 1409359877) (lf 1409359877)) (node (lf 99517413531813) (lf 94565516804140) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819292335) (lf 5534689829625983565832) (lf 12819292335) (lf 12819292335)) (lf 16577781927)) (node (node (lf 13624254603) (lf 116557896908816) (lf 13624254603) (lf 13624254603)) (node (lf 1400875) (lf 954868679756595264) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947084) (lf 108861181181966) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 974953)) (node (node (lf 1543675923) (lf 7896071240443822080028) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 85221278515208) (lf 12148170899) (lf 12148170899)) (node (lf 7986667543) (lf 15972810820) (lf 7986667543) (lf 7986667543)) (lf 3326257)) (node (node (lf 7896026205551422750854) (lf 123155906297886) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3825655849) (lf 15570526312) (lf 3825655849) (lf 3825655849)) (node (lf 6375989279) (lf 1071971067906097220) (lf 6375989279) (lf 6375989279)) (lf 3383707))) (node (node (node (lf 1006706695) (lf 6420151563962208682000) (lf 1006706695) (lf 1006706695)) (node (lf 100617059377319) (lf 7822284274044454305838) (lf 100617059377319) (lf 100617059377319)) (node (lf 680003) (lf 17180983304) (lf 680003) (lf 680003)) (lf 15906726059)) (node (node (lf 95118293082253) (lf 783709902878392344) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739125901) (lf 116553870327880) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750412361) (lf 6789077440436839301140) (lf 53331750412361) (lf 53331750412361)) (lf 3162371)) (node (node (lf 99516071190675) (lf 963856089681149980) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702591025331) (lf 85221546950668) (lf 134702591025331) (lf 134702591025331)) (node (lf 5839167513) (lf 135255500439656) (lf 5839167513) (lf 5839167513)) (lf 3195205)) (node (node (lf 828746454143238280) (lf 783718701655769128) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101717107875993) (lf 91269867536422) (lf 101717107875993) (lf 101717107875993)) (node (lf 1892581) (lf 9076870068527682142312) (lf 1892581) (lf 1892581)) (lf 10469531676))) (node (node (node (lf 11208417415) (lf 92368640737296) (lf 11208417415) (lf 11208417415)) (node (lf 57727112241189) (lf 123156980039726) (lf 57727112241189) (lf 57727112241189)) (node (lf 126457193447558) (lf 1062924286098440200) (lf 126457193447558) (lf 126457193447558)) (lf 16040902830)) (node (node (lf 87420906365067) (lf 83570400493592) (lf 87420906365067) (lf 87420906365067)) (node (lf 131403384938639) (lf 14362001484) (lf 131403384938639) (lf 131403384938639)) (node (lf 101553901350691461164236816) (lf 7305739397988488773654) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 3293453)) (node (node (lf 7822230220957885309074) (lf 7084324430306089467934) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 31339772796967) (lf 936833944174329870) (lf 31339772796967) (lf 31339772796967)) (node (lf 12691792315561036808216) (lf 7674674288259443916838) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 3539279)) (node (node (lf 10478164998020038606860) (lf 92366493564968) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1548443) (lf 127553751547972) (lf 1548443) (lf 1548443)) (lf 7315726437) (lf 783720904101576748)))) (node (node (node (node (lf 1597573) (lf 95665028186147) (lf 1597573) (lf 1597573)) (node (lf 319523) (lf 810742498443296812) (lf 319523) (lf 319523)) (node (lf 1548461) (lf 1099005862830047336) (lf 1548461) (lf 1548461)) (lf 7449927719)) (node (node (lf 6198790635083801870468) (lf 105562780467216) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716168335497) (lf 1008906378532192310) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729796874249) (lf 135249326424076) (lf 57729796874249) (lf 57729796874249)) (lf 16443416757)) (node (node (lf 5435957257) (lf 774704902915325980) (lf 5435957257) (lf 5435957257)) (node (lf 7583834157) (lf 90170356359204) (lf 7583834157) (lf 7583834157)) (node (lf 7852433429) (lf 12348588088) (lf 7852433429) (lf 7852433429)) (lf 3227941)) (node (node (lf 118207768879239) (lf 86866519457822) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076626847213796245654) (lf 936833944711200790) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241755165) (lf 9076734934150581715000) (lf 6241755165) (lf 6241755165)) (lf 3342697))) (node (node (node (lf 4630618117) (lf 1597512) (lf 4630618117) (lf 4630618117)) (node (lf 125906229502117) (lf 116559775957036) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581121) (lf 6789077433839769534472) (lf 1581121) (lf 1581121)) (lf 62129453998121)) (node (node (lf 7453250302387237781643) (lf 9664593936) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11745452171) (lf 7896161332227578953792) (lf 11745452171) (lf 11745452171)) (node (lf 61028197556295) (lf 135249460641806) (lf 61028197556295) (lf 61028197556295)) (lf 958521)) (node (node (lf 14161191059) (lf 10469572636) (lf 14161191059) (lf 14161191059)) (node (lf 16308920467) (lf 1062934733338279944) (lf 16308920467) (lf 16308920467)) (node (lf 135804116164807) (lf 114362497499206) (lf 135804116164807) (lf 135804116164807)) (lf 3408183)) (node (node (lf 1677910037) (lf 774711499985092648) (lf 1677910037) (lf 1677910037)) (node (lf 4362543157) (lf 16510050422) (lf 4362543157) (lf 4362543157)) (node (lf 1843297) (lf 1108016358136594500) (lf 1843297) (lf 1843297)) (lf 10939924496))) (node (node (node (lf 2617368583) (lf 83572547584016) (lf 2617368583) (lf 2617368583)) (node (lf 127005875314855) (lf 963865983540854830) (lf 127005875314855) (lf 127005875314855)) (node (lf 46734412161093) (lf 747672309497905160) (lf 46734412161093) (lf 46734412161093)) (lf 62129722712141)) (node (node (lf 774698310208405636) (lf 7084360455804573614104) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1062944631225090188) (lf 116555749425224) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62127843434513) (lf 127553281785876) (lf 62127843434513) (lf 62127843434513)) (lf 3293443)) (node (node (lf 117110136283283) (lf 10469900316) (lf 117110136283283) (lf 117110136283283)) (node (lf 103916265447573) (lf 1062934733606715404) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839069209) (lf 17181818990) (lf 5839069209) (lf 5839069209)) (lf 3162439)) (node (node (lf 101165338624136) (lf 7822230227550390878248) (lf 101165338624136) (lf 101165338624136)) (node (lf 106115288604825) (lf 1062940781927301158) (lf 106115288604825) (lf 106115288604825)) (lf 1876131) (lf 10940039198))) (node (node (node (lf 1122313) (lf 774698305577123856) (lf 1122313) (lf 1122313)) (node (lf 31338833174537) (lf 8264961099116549947444) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259987013) (lf 8707754990291166740488) (lf 57729259987013) (lf 57729259987013)) (lf 7584194665)) (node (node (lf 96217938927759) (lf 10201186328) (lf 96217938927759) (lf 96217938927759)) (node (lf 1071961176664260750) (lf 14227767374) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15034097808) (lf 9076843001849941131286) (lf 15034097808) (lf 15034097808)) (lf 3375377)) (node (node (lf 1237015) (lf 7084333437505344225310) (lf 1237015) (lf 1237015)) (node (lf 65424633159703) (lf 1107970730014720014) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810643) (lf 1071947978161815590) (lf 1810643) (lf 1810643)) (lf 3211609)) (node (node (lf 990895282651873428) (lf 116559507521576) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1466539) (lf 135250333057092) (lf 1466539) (lf 1466539)) (lf 7315693605) (lf 107213927022636)))) (node (node (node (node (lf 1597575) (lf 11677491246) (lf 1597575) (lf 1597575)) (node (lf 1466531) (lf 7822284272944942678060) (lf 1466531) (lf 1466531)) (node (lf 4362592303) (lf 1108016360619688046) (lf 4362592303) (lf 4362592303)) (lf 16040927463)) (node (node (lf 756688309946753158) (lf 79172353982480) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 128105521160357) (lf 117659958689846) (lf 128105521160357) (lf 128105521160357)) (node (lf 128656485138570) (lf 1071933684510654476) (lf 128656485138570) (lf 128656485138570)) (lf 135805928259766)) (node (node (lf 114908697059465) (lf 8264925057125391384604) (lf 114908697059465) (lf 114908697059465)) (node (lf 7583637521) (lf 135250333098102) (lf 7583637521) (lf 7583637521)) (node (lf 120960574963860) (lf 129754720993336) (lf 120960574963860) (lf 120960574963860)) (lf 3211559)) (node (node (lf 100615985488007) (lf 963857187447881758) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953558581) (lf 1107970730551590934) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810645) (lf 936857579513495620) (lf 1810645) (lf 1810645)) (lf 3309933))) (node (node (node (lf 9463472261) (lf 1335374) (lf 9463472261) (lf 9463472261)) (node (lf 8412526037914533249156) (lf 123156845821996) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1153027620231151800) (lf 91268592222216) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 128108541542568)) (node (node (lf 42334217707533) (lf 6715371531134182948888) (lf 42334217707533) (lf 42334217707533)) (node (lf 3020251173) (lf 963875880890449984) (lf 3020251173) (lf 3020251173)) (node (lf 61028197523471) (lf 936826793187901454) (lf 61028197523471) (lf 61028197523471)) (lf 17248985325)) (node (node (lf 7748434236364146507923) (lf 85769423781916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325255864357) (lf 140747891343368) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108007568553951430) (lf 135253218738246) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3473723)) (node (node (lf 31337759285257) (lf 8264916056523206393896) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362543145) (lf 828752501791981604) (lf 4362543145) (lf 4362543145)) (node (lf 123709958095056) (lf 9002947965552190685254) (lf 123709958095056) (lf 123709958095056)) (lf 10201096216))) (node (node (node (lf 4765048839) (lf 6198817656675055681552) (lf 4765048839) (lf 4765048839)) (node (lf 6715398561535624495238) (lf 1008901980485697582) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 97926681115943859833552900) (lf 8781397851398063046664) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15906676909)) (node (node (lf 1171471) (lf 864774696573861912) (lf 1171471) (lf 1171471)) (node (lf 3154436111) (lf 917576) (lf 3154436111) (lf 3154436111)) (node (lf 62128917192781) (lf 7674674278363839266836) (lf 62128917192781) (lf 62128917192781)) (lf 3178761)) (node (node (lf 99516071190661) (lf 756691604051656734) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702322458773) (lf 698139315632504846) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510256153) (lf 6789149506826970382372) (lf 6510256153) (lf 6510256153)) (lf 3342663)) (node (node (lf 221203) (lf 100066832859176) (lf 221203) (lf 221203)) (node (lf 833265998702641304) (lf 140748629696550) (lf 833265998702641304) (lf 833265998702641304)) (lf 1892515) (lf 783718705078321192))) (node (node (node (lf 79791760533807327459983364) (lf 94567664025616) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 2751766537) (lf 12080185396) (lf 2751766537) (lf 2751766537)) (node (lf 44535120453641) (lf 8707800026287440527368) (lf 44535120453641) (lf 44535120453641)) (lf 7986913395)) (node (node (lf 711647915559436422) (lf 117657945423896) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 4362461229) (lf 917582) (lf 4362461229) (lf 4362461229)) (node (lf 5704933395) (lf 114360215797796) (lf 5704933395) (lf 5704933395)) (lf 3375389)) (node (node (lf 30238650327059) (lf 783713204097630238) (lf 30238650327059) (lf 30238650327059)) (node (lf 101717107957911) (lf 747682760227078164) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827019) (lf 8707800042780114944038) (lf 1827019) (lf 1827019)) (lf 3490139)) (node (node (lf 10551816850382935736334) (lf 1008898683024703528) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362575925) (lf 1062958374113345606) (lf 4362575925) (lf 4362575925)) (lf 15906709733) (lf 107213927071788))))) (node (node (node (node (node (lf 90117) (lf 819750800632234030) (lf 90117) (lf 90117)) (node (lf 105014031999119) (lf 783720898263105580) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953559213) (lf 1044949473161969744) (lf 12953559213) (lf 12953559213)) (lf 16443547813)) (node (node (lf 84122371432583) (lf 783705507516235792) (lf 84122371432583) (lf 84122371432583)) (node (lf 3825541129) (lf 123157382692916) (lf 3825541129) (lf 3825541129)) (node (lf 57729796874309) (lf 8781713103371979554824) (lf 57729796874309) (lf 57729796874309)) (lf 16309182643)) (node (node (lf 1187857) (lf 8264852999531353325596) (lf 1187857) (lf 1187857)) (node (lf 7583686697) (lf 1008923971792142422) (lf 7583686697) (lf 7583686697)) (node (lf 14430134419) (lf 101166210285606) (lf 14430134419) (lf 14430134419)) (lf 3359007)) (node (node (lf 87421443301523) (lf 819742001116659742) (lf 87421443301523) (lf 87421443301523)) (node (lf 135802102669479) (lf 1044920335634071572) (lf 135802102669479) (lf 135802102669479)) (node (lf 999920077649821850) (lf 1044936275599589432) (lf 999920077649821850) (lf 999920077649821850)) (lf 3490145))) (node (node (node (lf 7158066364012550996100) (lf 12886237248) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 94563235102764) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575607) (lf 6051171642093026263048) (lf 12953575607) (lf 12953575607)) (lf 16040911047)) (node (node (lf 80396297311661228071944203) (lf 954842291477528592) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1044928033423917192) (lf 954868679756578880) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 51132458639373) (lf 91268994875406) (lf 51132458639373) (lf 51132458639373)) (lf 7986913385)) (node (node (lf 114358941237384) (lf 8264961085922410414108) (lf 114358941237384) (lf 114358941237384)) (node (lf 1466419) (lf 738675560167014408) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 13959299140) (lf 1761367) (lf 1761367)) (lf 3211569)) (node (node (lf 7896026205551489900690) (lf 116558836432926) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 35737953558553) (lf 1007684) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510338079) (lf 140750776483908) (lf 6510338079) (lf 6510338079)) (lf 3187075))) (node (node (node (lf 11074183301) (lf 1335408) (lf 11074183301) (lf 11074183301)) (node (lf 88859811084653856798556166) (lf 7896026214343152943150) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 565315) (lf 127552476479496) (lf 565315) (lf 565315)) (lf 7449976939)) (node (node (lf 95118293049483) (lf 774702703892070424) (lf 95118293049483) (lf 95118293049483)) (node (lf 59926403915789) (lf 5235114056) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750412365) (lf 1153035863346249742) (lf 53331750412365) (lf 53331750412365)) (lf 134156258083004)) (node (node (lf 46732801155093) (lf 8265096193911231774748) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568007182266614972436) (lf 738675560435449868) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9076798001593970114710) (lf 17181573200) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3522881)) (node (node (lf 101715094462613) (lf 7822203205952626606120) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107974297) (lf 1071946881670430756) (lf 101717107974297) (lf 101717107974297)) (node (lf 843843) (lf 9076843033735778336848) (lf 843843) (lf 843843)) (lf 89620667285532))) (node (node (node (lf 10134610055) (lf 6346436645261274316816) (lf 10134610055) (lf 10134610055)) (node (lf 1384489) (lf 963865985285799982) (lf 1384489) (lf 1384489)) (node (lf 127008023044231) (lf 891787497708224520) (lf 127008023044231) (lf 127008023044231)) (lf 131407344877742)) (node (node (lf 43433863667727) (lf 83568118792216) (lf 43433863667727) (lf 43433863667727)) (node (lf 131403384971431) (lf 14227767372) (lf 131403384971431) (lf 131403384971431)) (node (lf 62127843385361) (lf 135249997512726) (lf 62127843385361) (lf 62127843385361)) (lf 3457291)) (node (node (lf 117110136348821) (lf 92369580261406) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857884217955877012) (lf 828747553117241358) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510157849) (lf 1062939679261229092) (lf 6510157849) (lf 6510157849)) (lf 3359055)) (node (node (lf 1286173) (lf 11274879016) (lf 1286173) (lf 1286173)) (node (lf 1564861) (lf 1071957876786708536) (lf 1564861) (lf 1564861)) (lf 1990819) (lf 107213658619944)))) (node (node (node (node (lf 1138821) (lf 107214061273134) (lf 1138821) (lf 1138821)) (node (lf 999903581552459918) (lf 810742496027377708) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12685058205) (lf 1107999867945271376) (lf 12685058205) (lf 12685058205)) (lf 7047274567)) (node (node (lf 92918464454789) (lf 819734302119346192) (lf 92918464454789) (lf 92918464454789)) (node (lf 101716168335525) (lf 105565330604086) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259970569) (lf 90169349013516) (lf 57729259970569) (lf 57729259970569)) (lf 16443662549)) (node (node (lf 5435957263) (lf 8264898035527627112476) (lf 5435957263) (lf 5435957263)) (node (lf 3020234769) (lf 85221278965768) (lf 3020234769) (lf 3020234769)) (node (lf 46734814781461) (lf 130853024677926) (lf 46734814781461) (lf 46734814781461)) (lf 3522847)) (node (node (lf 100615985504407) (lf 8265006123018195828766) (lf 100615985504407) (lf 100615985504407)) (node (lf 7010591510958326464662) (lf 747682760361295894) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321693) (lf 8560226100085774745656) (lf 6510321693) (lf 6510321693)) (lf 3178857))) (node (node (node (lf 2483101701) (lf 13086867528) (lf 2483101701) (lf 2483101701)) (node (lf 95119098552453) (lf 11543347244) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819292319) (lf 81372987424776) (lf 12819292319) (lf 12819292319)) (lf 15503777959)) (node (node (lf 11476787339) (lf 117657408552976) (lf 11476787339) (lf 11476787339)) (node (lf 11745468587) (lf 963875879145553984) (lf 11745468587) (lf 11745468587)) (node (lf 61028331806791) (lf 114358739402766) (lf 61028331806791) (lf 61028331806791)) (lf 974905)) (node (node (lf 82814444134824463330082835) (lf 8265006121918684200988) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16308936883) (lf 891797947497889800) (lf 16308936883) (lf 16308936883)) (node (lf 47834326425623) (lf 16375513156) (lf 47834326425623) (lf 47834326425623)) (lf 3391797)) (node (node (lf 1253401) (lf 10604118046) (lf 1253401) (lf 1253401)) (node (lf 3825655833) (lf 15838961772) (lf 3825655833) (lf 3825655833)) (node (lf 15101321431) (lf 1098992666072973380) (lf 15101321431) (lf 15101321431)) (lf 878296495001272336))) (node (node (node (lf 1543577607) (lf 7084234350616960499728) (lf 1543577607) (lf 1543577607)) (node (lf 96218610196615) (lf 8265006131814288850990) (lf 96218610196615) (lf 96218610196615)) (node (lf 1630403) (lf 7305649318299359805448) (lf 1630403) (lf 1630403)) (lf 15772246187)) (node (node (lf 95118293049477) (lf 7822203197156533583896) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739076749) (lf 7516831816) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843434569) (lf 101165002326036) (lf 62127843434569) (lf 62127843434569)) (lf 3187075)) (node (node (lf 117108257235091) (lf 117658213859356) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702322573477) (lf 891797947766325260) (lf 134702322573477) (lf 134702322573477)) (node (lf 794711) (lf 17181769832) (lf 794711) (lf 794711)) (lf 3227973)) (node (node (lf 84122707067016) (lf 95668786282536) (lf 84122707067016) (lf 84122707067016)) (node (lf 106115288703145) (lf 891803996086911014) (lf 106115288703145) (lf 106115288703145)) (node (lf 1925349) (lf 1153052362060709992) (lf 1925349) (lf 1925349)) (lf 878296495940796446))) (node (node (node (lf 13355901063) (lf 6420241635954756255760) (lf 13355901063) (lf 13355901063)) (node (lf 3825541159) (lf 11677859886) (lf 3825541159) (lf 3825541159)) (node (lf 1035945575395639430) (lf 1098953083654275080) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7584211053)) (node (node (lf 96216999387275) (lf 10201137176) (lf 96216999387275) (lf 96216999387275)) (node (lf 855780147877691534) (lf 123152819290188) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1835217) (lf 9076626829067826954262) (lf 1835217) (lf 1835217)) (lf 3162383)) (node (node (lf 7822230218758660702340) (lf 774706002426953758) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339772698647) (lf 1044920335231418382) (lf 31339772698647) (lf 31339772698647)) (node (lf 1007711) (lf 8560118003799113007142) (lf 1007711) (lf 1007711)) (lf 3178833)) (node (node (lf 85837127663780156267462668) (lf 11274928168) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564851) (lf 129752774836292) (lf 1564851) (lf 1564851)) (lf 7047258181) (lf 878297596391964716)))) (node (node (node (node (lf 1138823) (lf 95668451278894) (lf 1138823) (lf 1138823)) (node (lf 1351843) (lf 819749695282135084) (lf 1351843) (lf 1351843)) (node (lf 1548445) (lf 1108013062084804712) (lf 1548445) (lf 1548445)) (lf 7986798663)) (node (node (lf 684626317392527492) (lf 79169938063376) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 128105521160359) (lf 12214452278) (lf 128105521160359) (lf 128105521160359)) (node (lf 7047028745) (lf 17181016076) (lf 7047028745) (lf 7047028745)) (lf 1103514964915290292)) (node (node (lf 10035389073414974177288) (lf 7895981168451274506268) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 7583670289) (lf 108862054031430) (lf 7583670289) (lf 7583670289)) (node (lf 64327135043605) (lf 108863999754296) (lf 64327135043605) (lf 64327135043605)) (lf 3309861)) (node (node (lf 118209782161559) (lf 86866653675550) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651826838) (lf 1044920335768289302) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305045) (lf 9003056044246666379320) (lf 15101305045) (lf 15101305045)) (lf 3178861))) (node (node (node (lf 2483200005) (lf 10939662412) (lf 2483200005) (lf 2483200005)) (node (lf 6641602578041397330052) (lf 963864885774172204) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1441187619047702584) (lf 7305586267904576503816) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7047028777)) (node (node (lf 1155085) (lf 7084252369413516525592) (lf 1155085) (lf 1155085)) (node (lf 15772016811) (lf 8265096213702441074752) (lf 15772016811) (lf 15772016811)) (node (lf 43435743043599) (lf 17181032462) (lf 43435743043599) (lf 43435743043599)) (lf 860217)) (node (node (lf 12013723795) (lf 85767142080540) (lf 12013723795) (lf 12013723795)) (node (lf 8929043885775664726162) (lf 1071941932593037320) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 118211661586583) (lf 127556637229126) (lf 118211661586583) (lf 118211661586583)) (lf 3424567)) (node (node (lf 31337759301641) (lf 774711500119310376) (lf 31337759301641) (lf 31337759301641)) (node (lf 31339638497305) (lf 16509788278) (lf 31339638497305) (lf 31339638497305)) (node (lf 1585320401457348688) (lf 140753461166148) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 9664225296))) (node (node (node (lf 4764852231) (lf 6346382602065745772560) (lf 4764852231) (lf 4764852231)) (node (lf 127004935774343) (lf 11677532206) (lf 127004935774343) (lf 127004935774343)) (node (lf 55531042086981) (lf 7305658325498614562824) (lf 55531042086981) (lf 55531042086981)) (lf 62129722466349)) (node (node (lf 774704907479523466) (lf 7084369463003828371480) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1062952877763674252) (lf 14227767368) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53331750395977) (lf 134150351650836) (lf 53331750395977) (lf 53331750395977)) (lf 3350935)) (node (node (lf 86321931657349) (lf 6346436652957855711262) (lf 86321931657349) (lf 86321931657349)) (node (lf 101716973625493) (lf 1071941932861472780) (lf 101716973625493) (lf 101716973625493)) (node (lf 712729) (lf 135256305746036) (lf 712729) (lf 712729)) (lf 3211591)) (node (node (lf 1269787) (lf 98967321215016) (lf 1269787) (lf 1269787)) (node (lf 7084382990303170461848) (lf 1071947981182058534) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 1925351) (lf 10603749406))) (node (node (node (lf 22541666230281) (lf 774698305845559312) (lf 22541666230281) (lf 22541666230281)) (node (lf 57728185999399) (lf 100067638165556) (lf 57728185999399) (lf 57728185999399)) (node (lf 40136939708425) (lf 9002902895471056437256) (lf 40136939708425) (lf 40136939708425)) (lf 7584194641)) (node (node (lf 96217938911371) (lf 7896161310237346398232) (lf 96217938911371) (lf 96217938911371)) (node (lf 1071961176664227982) (lf 14362001486) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15034097808) (lf 9076870023447705403414) (lf 15034097808) (lf 15034097808)) (lf 3408145)) (node (node (lf 30238650343447) (lf 783713201815928862) (lf 30238650343447) (lf 30238650343447)) (node (lf 93694038668630720082395158) (lf 698140415546802196) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810635) (lf 7674737338654227218470) (lf 1810635) (lf 1810635)) (lf 3359067)) (node (node (lf 990895282651873420) (lf 8265105207707556298792) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1466523) (lf 17181139012) (lf 1466523) (lf 1466523)) (lf 7852564549) (lf 94563100622883)))) (node (node (node (node (lf 1204363) (lf 864791194952532022) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 8265006130714777223212) (lf 1351717) (lf 1351717)) (node (lf 4362592287) (lf 140753461534830) (lf 4362592287) (lf 4362592287)) (lf 16577798375)) (node (node (lf 756688309946753156) (lf 9664266256) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 128104447385737) (lf 123157516910646) (lf 128104447385737) (lf 128104447385737)) (node (lf 42336231399437) (lf 1107962482066489356) (lf 42336231399437) (lf 42336231399437)) (lf 135805928128694)) (node (node (lf 114908697043081) (lf 783712104586002460) (lf 114908697043081) (lf 114908697043081)) (node (lf 7583834129) (lf 698134917183275016) (lf 7583834129) (lf 7583834129)) (node (lf 1098999269653364884) (lf 134152767569976) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3227943)) (node (node (lf 118208171532423) (lf 1008893184392675358) (lf 118208171532423) (lf 118208171532423)) (node (lf 31339772813353) (lf 11007123492) (lf 31339772813353) (lf 31339772813353)) (node (lf 14832803997) (lf 1044943972181000260) (lf 14832803997) (lf 14832803997)) (lf 3342701))) (node (node (node (lf 10000343173) (lf 639043) (lf 10000343173) (lf 10000343173)) (node (lf 8412526040113556504708) (lf 11543642156) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027620231151800) (lf 101164197019656) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 128108541542568)) (node (node (lf 42334217805837) (lf 7084306412609045069848) (lf 42334217805837) (lf 42334217805837)) (node (lf 4094009381) (lf 117660629778496) (lf 4094009381) (lf 4094009381)) (node (lf 100948774286038799349235726) (lf 1071934784022282254) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 17248919773)) (node (node (lf 1220629) (lf 10469605404) (lf 1220629) (lf 1220629)) (node (lf 64324987297813) (lf 698136016963354636) (lf 64324987297813) (lf 64324987297813)) (node (lf 999917328870719638) (lf 17181491270) (lf 999917328870719638) (lf 999917328870719638)) (lf 3350935)) (node (node (lf 1677893641) (lf 774711502401011752) (lf 1677893641) (lf 1677893641)) (node (lf 4362543129) (lf 90170355908644) (lf 4362543129) (lf 4362543129)) (node (lf 140752589668572) (lf 9076734941847163109446) (lf 140752589668572) (lf 140752589668572)) (lf 734173611149213724))) (node (node (node (lf 9597689991) (lf 6715326490739862650896) (lf 9597689991) (lf 9597689991)) (node (lf 8486322024707362447522) (lf 11677581358) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1630279) (lf 1153012773199069192) (lf 1630279) (lf 1630279)) (lf 130307833233580)) (node (node (lf 25840603766799) (lf 7822284261949826400280) (lf 25840603766799) (lf 25840603766799)) (node (lf 7449468967) (lf 123151745400908) (lf 7449468967) (lf 7449468967)) (node (lf 53331750395921) (lf 9076870022348193775636) (lf 53331750395921) (lf 53331750395921)) (lf 3211529)) (node (node (lf 117108257235077) (lf 7822176178857304195102) (lf 117108257235077) (lf 117108257235077)) (node (lf 6936804533563976614036) (lf 698140415144149006) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 696393) (lf 8560036937906308562980) (lf 696393) (lf 696393)) (lf 3375437)) (node (node (lf 1286299) (lf 8265006128515753967656) (lf 1286299) (lf 1286299)) (node (lf 864792845495894168) (lf 101165472186424) (lf 864792845495894168) (lf 864792845495894168)) (lf 1990891) (lf 819747494782369827))) (node (node (node (lf 79791760605864921497911300) (lf 7084333429808762830864) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7046766629) (lf 12080218164) (lf 7046766629) (lf 7046766629)) (node (lf 7047028807) (lf 8781587002582412951560) (lf 7047028807) (lf 7047028807)) (lf 16577896691)) (node (node (lf 783705509597364358) (lf 1008889886931681304) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3154485265) (lf 117661971955796) (lf 3154485265) (lf 3154485265)) (node (lf 14430150867) (lf 127554355527716) (lf 14430150867) (lf 14430150867)) (lf 3391773)) (node (node (lf 47830836371475) (lf 95668115193886) (lf 47830836371475) (lf 47830836371475)) (node (lf 135802102669491) (lf 828747553519894548) (lf 135802102669491) (lf 135802102669491)) (node (lf 1826971) (lf 8781587019075087368230) (lf 1826971) (lf 1826971)) (lf 3539291)) (node (node (lf 10551960965571011592206) (lf 123156577386536) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362575901) (lf 1071965573368102982) (lf 4362575901) (lf 4362575901)) (lf 16443580645) (lf 94568939651116))))) (node (node (node (node (node (lf 90119) (lf 864786796906020910) (lf 90119) (lf 90119)) (node (lf 855771350710796430) (lf 783720898397323308) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953559197) (lf 1062963871671484496) (lf 12953559197) (lf 12953559197)) (lf 1892455)) (node (node (lf 92918464454791) (lf 95667175669776) (lf 92918464454791) (lf 92918464454791)) (node (lf 7046897705) (lf 12080513076) (lf 7046897705) (lf 7046897705)) (node (lf 44535120437257) (lf 9003074032256896827400) (lf 44535120437257) (lf 44535120437257)) (lf 1108019665060905138)) (node (node (lf 9346855575561) (lf 86871887822876) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362461201) (lf 123159664394326) (lf 4362461201) (lf 4362461201)) (node (lf 16309182611) (lf 11140628518) (lf 16309182611) (lf 16309182611)) (lf 3408159)) (node (node (lf 100615582834835) (lf 100066161770526) (lf 100615582834835) (lf 100615582834835)) (node (lf 100617327796375) (lf 1071941933398343700) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810525) (lf 1071957873766465592) (lf 1810525) (lf 1810525)) (lf 3514795))) (node (node (node (lf 1089541) (lf 12885450816) (lf 1089541) (lf 1089541)) (node (lf 88255274414891845003001860) (lf 954857684640301100) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575599) (lf 8707502788712033533960) (lf 12953575599) (lf 12953575599)) (lf 16040911015)) (node (node (lf 9597722763) (lf 1008885487811280912) (lf 9597722763) (lf 9597722763)) (node (lf 1044936279962468488) (lf 1008911876090331200) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 59928551661581) (lf 101164599672846) (lf 59928551661581) (lf 59928551661581)) (lf 974965)) (node (node (lf 114358941221000) (lf 100066027552796) (lf 114358941221000) (lf 114358941221000)) (node (lf 3691421747) (lf 747682759421771784) (lf 3691421747) (lf 3691421747)) (node (lf 7986667591) (lf 15570108484) (lf 7986667591) (lf 7986667591)) (lf 3244337)) (node (node (lf 7896026202252887867526) (lf 963857189192777758) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362543159) (lf 13288824902) (lf 4362543159) (lf 4362543159)) (node (lf 6376054863) (lf 1044949469739221060) (lf 6376054863) (lf 6376054863)) (lf 3219847))) (node (node (node (lf 738671712145571973) (lf 917571) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 88859811120682653817520134) (lf 8264961095818015064110) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 581699) (lf 134149546344456) (lf 581699) (lf 581699)) (lf 16040960235)) (node (node (lf 86321394720901) (lf 94568200896536) (lf 86321394720901) (lf 86321394720901)) (node (lf 95119232770189) (lf 7516815432) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843434573) (lf 1153049057485979662) (lf 62127843434573) (lf 62127843434573)) (lf 17248821441)) (node (node (lf 46732801187861) (lf 954848890426392604) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973740197) (lf 747682759690207244) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510272597) (lf 130857453863016) (lf 6510272597) (lf 6510272597)) (lf 3547567)) (node (node (lf 101715094462601) (lf 7895990182247599030312) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288719529) (lf 1098968479434702884) (lf 106115288719529) (lf 106115288719529)) (node (lf 843811) (lf 8781713142954398154832) (lf 843811) (lf 843811)) (lf 89620667564060))) (node (node (node (lf 11208351879) (lf 6420223621556246741008) (lf 11208351879) (lf 11208351879)) (node (lf 2751782949) (lf 117659421818926) (lf 2751782949) (lf 2751782949)) (node (lf 126458200121538) (lf 936823494653018120) (lf 126458200121538) (lf 126458200121538)) (lf 131407344877742)) (node (node (lf 81604190059559036492267526) (lf 954846689523990552) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 105015105872015) (lf 1008923970718318668) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192721) (lf 17181098006) (lf 62128917192721) (lf 62128917192721)) (lf 3195149)) (node (node (lf 6641530511650192507012) (lf 6420241643651337650206) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002857885867424645268) (lf 85221681168398) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 794649) (lf 1071946878650187812) (lf 794649) (lf 794649)) (lf 3408207)) (node (node (lf 10478164980977407000588) (lf 1008898681950797864) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1548467) (lf 108862053597252) (lf 1548467) (lf 1548467)) (lf 8929278100447367282850) (lf 92369916395560)))) (node (node (node (node (lf 1204357) (lf 95668451000366) (lf 1204357) (lf 1204357)) (node (lf 8191210140077751713934) (lf 810742496161595436) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548469) (lf 1062977065811017832) (lf 1548469) (lf 1548469)) (lf 7047274535)) (node (node (lf 92919001325701) (lf 100065222246416) (lf 92919001325701) (lf 92919001325701)) (node (lf 92919941079177) (lf 12214403126) (lf 92919941079177) (lf 92919941079177)) (node (lf 7047094345) (lf 114358605185036) (lf 7047094345) (lf 7047094345)) (lf 16443662517)) (node (node (lf 1140957193) (lf 92369446043676) (lf 1140957193) (lf 1140957193)) (node (lf 7583670313) (lf 85221547401228) (lf 7583670313) (lf 7583670313)) (node (lf 7852433477) (lf 135251071254566) (lf 7852433477) (lf 7852433477)) (lf 3178789)) (node (node (lf 118208171548823) (lf 864777997390446622) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076653869361651925158) (lf 85222218039318) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241820749) (lf 8707800052675719594040) (lf 6241820749) (lf 6241820749)) (lf 3211625))) (node (node (node (lf 4630585349) (lf 1335368) (lf 4630585349) (lf 4630585349)) (node (lf 99517145063557) (lf 94565516820524) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819226783) (lf 82472499068936) (lf 12819226783) (lf 12819226783)) (lf 7584161865)) (node (node (lf 13624270987) (lf 1008885488885170192) (lf 13624270987) (lf 13624270987)) (node (lf 11611234443) (lf 1008911876090347584) (lf 11611234443) (lf 11611234443)) (node (lf 44535523106831) (lf 127552879132686) (lf 44535523106831) (lf 44535523106831)) (lf 958569)) (node (node (lf 10134659219) (lf 105563585773596) (lf 10134659219) (lf 10134659219)) (node (lf 12282388627) (lf 936833943771676680) (lf 12282388627) (lf 12282388627)) (node (lf 52232641372183) (lf 16509747268) (lf 52232641372183) (lf 52232641372183)) (lf 3424565)) (node (node (lf 13745439023113) (lf 6420241649148895789096) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953542185) (lf 15973179502) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101321375) (lf 1107999865461932100) (lf 15101321375) (lf 15101321375)) (lf 79169937760272))) (node (node (node (lf 2617319431) (lf 684626313029550096) (lf 2617319431) (lf 2617319431)) (node (lf 127005338443943) (lf 105564793733166) (lf 127005338443943) (lf 127005338443943)) (node (lf 1663171) (lf 8707601867903835865096) (lf 1663171) (lf 1663171)) (lf 1071986469458493610)) (node (node (lf 6346382602072256233604) (lf 95667712540696) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 846771849111306380) (lf 639048) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 62128917192783) (lf 9932668948) (lf 62128917192783) (lf 62128917192783)) (lf 3195139)) (node (node (lf 99516339626131) (lf 1008892085954936860) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702322573461) (lf 936833944040112140) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510272537) (lf 135255768875116) (lf 6510272537) (lf 6510272537)) (lf 3293509)) (node (node (lf 101165338640532) (lf 6715425583125804515368) (lf 101165338640532) (lf 101165338640532)) (node (lf 106115288703129) (lf 936839992360697894) (lf 106115288703129) (lf 106115288703129)) (node (lf 1990885) (lf 9076897090125446414440) (lf 1990885) (lf 1990885)) (lf 783715955963707422))) (node (node (node (lf 13356032135) (lf 6641602564839673528336) (lf 13356032135) (lf 13356032135)) (node (lf 2751782921) (lf 7084369478396991160372) (lf 2751782921) (lf 2751782921)) (node (lf 44535120453701) (lf 140746615717896) (lf 44535120453701) (lf 44535120453701)) (lf 7584211049)) (node (node (lf 87420906365063) (lf 1008889885857775640) (lf 87420906365063) (lf 87420906365063)) (node (lf 1071961176664260774) (lf 15033172044) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15034097808) (lf 936831191234412566) (lf 15034097808) (lf 15034097808)) (lf 3211535)) (node (node (lf 7822230220957683957892) (lf 774706004842872862) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 30239992635415) (lf 1071941932995690510) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608356753915930) (lf 891803990382641190) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3211601)) (node (node (lf 846763051944411276) (lf 7896161319033439420456) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564843) (lf 130852286480452) (lf 1564843) (lf 1564843)) (lf 7047258149) (lf 864785697394393132)))) (node (node (node (node (lf 1204359) (lf 95665028358190) (lf 1204359) (lf 1204359)) (node (lf 1368227) (lf 7896026213243641315372) (lf 1368227) (lf 1368227)) (node (lf 1564735) (lf 1071986464089030764) (lf 1564735) (lf 1564735)) (lf 7986798631)) (node (node (lf 756683911430455428) (lf 79170072281104) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 128104447402121) (lf 116560447045686) (lf 128104447402121) (lf 128104447402121)) (node (lf 5302231115) (lf 738667309266403340) (lf 5302231115) (lf 5302231115)) (lf 7986667575)) (node (node (lf 79724190736521) (lf 94568469331996) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362412049) (lf 114359612170320) (lf 4362412049) (lf 4362412049)) (node (lf 134704470319253) (lf 114361557975096) (lf 134704470319253) (lf 134704470319253)) (lf 3326245)) (node (node (lf 100615985488019) (lf 10603790366) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653868811560468630) (lf 1071941933532561430) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843421) (lf 9076843020541638803512) (lf 1843421) (lf 1843421)) (lf 3195245))) (node (node (node (lf 4630683653) (lf 1335372) (lf 4630683653) (lf 4630683653)) (node (lf 8412526040113757855906) (lf 117659287601196) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197744825) (lf 8707538817509052563464) (lf 141300197744825) (lf 141300197744825)) (lf 108807456308923179341512744)) (node (node (lf 24740957921293) (lf 702645112269930520) (lf 24740957921293) (lf 24740957921293)) (node (lf 8633859947400709554314) (lf 954868681635692608) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 61029271330887) (lf 6125057700878335901710) (lf 61029271330887) (lf 61029271330887)) (lf 1007731)) (node (node (lf 14161207443) (lf 954848888547278876) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 1098963530357309448) (lf 1482805) (lf 1482805)) (node (lf 135804653068487) (lf 129755660517446) (lf 135804653068487) (lf 135804653068487)) (lf 3359035)) (node (node (lf 1677910025) (lf 7822194198753371848744) (lf 1677910025) (lf 1677910025)) (node (lf 3825639449) (lf 2097307) (lf 3825639449) (lf 3825639449)) (node (lf 141302345490641) (lf 8707800060372300988486) (lf 141302345490641) (lf 141302345490641)) (lf 783715955561054232))) (node (node (node (lf 2617434119) (lf 702640711539064848) (lf 2617434119) (lf 2617434119)) (node (lf 100617059360903) (lf 11677564974) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681079912863791333380) (lf 7674593206973476683784) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 110016382146554406048989228)) (node (node (lf 774704907278172292) (lf 819738699897421848) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1062952877763625100) (lf 14362001480) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 62127843418185) (lf 135249863294996) (lf 62127843418185) (lf 62127843418185)) (lf 3482023)) (node (node (lf 99516339658901) (lf 6420223629252828135454) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702591025317) (lf 1098963530625744908) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510256201) (lf 17181868148) (lf 6510256201) (lf 6510256201)) (lf 3227975)) (node (node (lf 237595) (lf 7084369471799921393704) (lf 237595) (lf 237595)) (node (lf 864792845495992488) (lf 1098969578946330662) (lf 864792845495992488) (lf 864792845495992488)) (lf 1990887) (lf 774711505823563816))) (node (node (node (lf 40133852274697) (lf 774698305979777040) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727112241161) (lf 105565196386356) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436416071) (lf 1153030365385375752) (lf 5436416071) (lf 5436416071)) (lf 7584161873)) (node (node (lf 96217938911367) (lf 954846691403137048) (lf 96217938911367) (lf 96217938911367)) (node (lf 8781505959233624260750) (lf 123152819290190) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15034097808) (lf 91270471270436) (lf 15034097808) (lf 15034097808)) (lf 3522835)) (node (node (lf 47830836387863) (lf 7895990176750040891422) (lf 47830836387863) (lf 47830836387863)) (node (lf 93696104730989123407855638) (lf 10403086356) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810587) (lf 8560181054193896308774) (lf 1810587) (lf 1810587)) (lf 3391835)) (node (node (lf 8117414155484147122316) (lf 963862686750916648) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1400987) (lf 936857584546742342) (lf 1400987) (lf 1400987)) (lf 7852564517) (lf 94568939356204)))) (node (node (node (node (lf 1335435) (lf 12215148598) (lf 1335435) (lf 1335435)) (node (lf 29140078370853) (lf 105564659515436) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228309039) (lf 140753998405750) (lf 4228309039) (lf 4228309039)) (lf 15638257863)) (node (node (lf 1138699) (lf 1008885487811264528) (lf 1138699) (lf 1138699)) (node (lf 128105521160329) (lf 12214730806) (lf 128105521160329) (lf 128105521160329)) (node (lf 59928820162629) (lf 7674737324360576057356) (lf 59928820162629) (lf 59928820162629)) (lf 1112522164304265398)) (node (node (lf 79724123619464) (lf 95667980976156) (lf 79724123619464) (lf 79724123619464)) (node (lf 11216124825265393434640) (lf 698136016694919176) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 134154714497172) (lf 135252279214136) (lf 134154714497172) (lf 134154714497172)) (lf 3309863)) (node (node (lf 118209782210711) (lf 10603839518) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339772813337) (lf 11141341222) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810589) (lf 1062958370958917700) (lf 1810589) (lf 1810589)) (lf 3482023))) (node (node (node (lf 11074084997) (lf 14228414548) (lf 11074084997) (lf 11074084997)) (node (lf 1368103) (lf 810743597954924590) (lf 1368103) (lf 1368103)) (node (lf 140750441922748) (lf 9127362568) (lf 140750441922748) (lf 140750441922748)) (lf 128108541542568)) (node (node (lf 81000834017446539126980612) (lf 7822176175558769311768) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3020201997) (lf 1008911877164236864) (lf 3020201997) (lf 3020201997)) (node (lf 100949364644900102929465358) (lf 7674737325460087685134) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 140753864851644)) (node (node (lf 29139004465171) (lf 85769423798300) (lf 29139004465171) (lf 29139004465171)) (node (lf 93089501971846011145191444) (lf 698139315498287116) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1108007568553951382) (lf 127557308317776) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3375425)) (node (node (lf 3825410069) (lf 783718698971414568) (lf 3825410069) (lf 3825410069)) (node (lf 3825541145) (lf 891802896575283236) (lf 3825541145) (lf 3825541145)) (node (lf 140752589668560) (lf 9076843028238220197958) (lf 140752589668560) (lf 140752589668560)) (lf 878296495806578716))) (node (node (node (lf 10134560903) (lf 711647910793822224) (lf 10134560903) (lf 10134560903)) (node (lf 8486285992611741450374) (lf 8265096203806836424750) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 47834058006599) (lf 828737102790721544) (lf 47834058006599) (lf 47834058006599)) (lf 1957999)) (node (node (lf 43432789811215) (lf 8265006119719660945432) (lf 43432789811215) (lf 43432789811215)) (node (lf 7449468943) (lf 7516831820) (lf 7449468943) (lf 7449468943)) (node (lf 62127843418129) (lf 101165136543766) (lf 62127843418129) (lf 62127843418129)) (lf 3227913)) (node (node (lf 117110136316053) (lf 7895963155152276619294) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424759972) (lf 10403037198) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5704851481) (lf 1153012775078117412) (lf 5704851481) (lf 5704851481)) (lf 3391821)) (node (node (lf 1302683) (lf 92364077596712) (lf 1302683) (lf 1302683)) (node (lf 864792845361676440) (lf 891813891691561016) (lf 864792845361676440) (lf 864792845361676440)) (lf 1925315) (lf 819747502097350696))) (node (node (node (lf 79791760605869319544422404) (lf 783705504831881232) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 31338833158153) (lf 12080234548) (lf 31338833158153) (lf 31338833158153)) (node (lf 4899528713) (lf 9002947931467330224136) (lf 4899528713) (lf 4899528713)) (lf 16443662547)) (node (node (lf 783713206245908618) (lf 123155503644696) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 7583686701) (lf 1008922872280514644) (lf 7583686701) (lf 7583686701)) (node (lf 16309199059) (lf 129753378816036) (lf 16309199059) (lf 16309199059)) (lf 3440925)) (node (node (lf 47832446984211) (lf 98966650126366) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015777091751) (lf 85222083821588) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728715) (lf 9076870032243798425638) (lf 1728715) (lf 1728715)) (lf 3318163)) (node (node (lf 10551960982613777399830) (lf 11275206696) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4094074909) (lf 1098987171132375110) (lf 4094074909) (lf 4094074909)) (lf 15638241445) (lf 107213927350316))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 107214061240366) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 999886538786652302) (lf 7822203208151649861676) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1581245) (lf 1071971070926241872) (lf 1581245) (lf 1581245)) (lf 7449944167)) (node (node (lf 92919001325703) (lf 98965710602256) (lf 92919001325703) (lf 92919001325703)) (node (lf 7046766601) (lf 7822284278442500816950) (lf 7046766601) (lf 7046766601)) (node (lf 7047028805) (lf 9076870015751124008968) (lf 7047028805) (lf 7047028805)) (lf 2007157)) (node (node (lf 1140973581) (lf 6641584557038233780252) (lf 1140973581) (lf 1140973581)) (node (lf 7583834159) (lf 14362214486) (lf 7583834159) (lf 7583834159)) (node (lf 8929188018558074372242) (lf 114360350015526) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3440927)) (node (node (lf 118207768879251) (lf 7822284265248361283614) (lf 118207768879251) (lf 118207768879251)) (node (lf 135801968418967) (lf 10403102742) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510321749) (lf 7674737348549831868472) (lf 6510321749) (lf 6510321749)) (lf 3539297))) (node (node (node (lf 872488965) (lf 13086851144) (lf 872488965) (lf 872488965)) (node (lf 88255274414894044026257412) (lf 963864884029259820) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575583) (lf 9002650693891923230728) (lf 12953575583) (lf 12953575583)) (lf 16577781959)) (node (node (lf 11476770955) (lf 9664315408) (lf 11476770955) (lf 11476770955)) (node (lf 1044936279962452104) (lf 12885524544) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 100344237589254090412032012) (lf 9530015758) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 7986913337)) (node (node (lf 1204243) (lf 7822284264148849655836) (lf 1204243) (lf 1204243)) (node (lf 12282405043) (lf 828747552714588168) (lf 12282405043) (lf 12282405043)) (node (lf 5839052823) (lf 15838576708) (lf 5839052823) (lf 5839052823)) (lf 3309873)) (node (node (lf 7896026205551489900678) (lf 117658348077086) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 31339772715033) (lf 13959913552) (lf 31339772715033) (lf 31339772715033)) (node (lf 6376054815) (lf 1062963868517138500) (lf 6376054815) (lf 6376054815)) (lf 3416479))) (node (node (node (lf 1105927) (lf 6346364587667236257808) (lf 1105927) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 100067235512366) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 614467) (lf 135249057988616) (lf 614467) (lf 614467)) (lf 15906726091)) (node (node (lf 95117487743109) (lf 7084333434206809341976) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739125925) (lf 622664) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535523155985) (lf 82473304375316) (lf 44535523155985) (lf 44535523155985)) (lf 17248813248)) (node (node (lf 86321931657363) (lf 116558702215196) (lf 86321931657363) (lf 86321931657363)) (node (lf 101716973740181) (lf 828747552983023628) (lf 101716973740181) (lf 101716973740181)) (node (lf 712789) (lf 134155988795496) (lf 712789) (lf 712789)) (lf 3178821)) (node (node (lf 101715094446217) (lf 8264925063722461151272) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288719513) (lf 1107975678689460260) (lf 106115288719513) (lf 106115288719513)) (node (lf 106994141370981130044981282) (lf 9003074071839315427408) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 10940022812))) (node (node (node (lf 13355835527) (lf 756683907470262288) (lf 13355835527) (lf 13355835527)) (node (lf 22542605918217) (lf 1008901981559586862) (lf 22542605918217) (lf 22542605918217)) (node (lf 117661100425350) (lf 1044909887320522760) (lf 117661100425350) (lf 117661100425350)) (lf 16040935598)) (node (node (lf 81605370723237347941498886) (lf 963853888912949272) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 131404458746023) (lf 117655261069388) (lf 131404458746023) (lf 131404458746023)) (node (lf 101553901283135817486237712) (lf 7305658333195195957270) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3244301)) (node (node (lf 7822122132367603810436) (lf 6641602572536254922782) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1499191) (lf 891797947900542990) (lf 1499191) (lf 1499191)) (node (lf 598041) (lf 8781541981979301953572) (lf 598041) (lf 598041)) (lf 3457359)) (node (node (lf 10478164998020038606868) (lf 1008898681950814248) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1548459) (lf 114359611818052) (lf 1548459) (lf 1548459)) (lf 1876069) (lf 11275624488)))) (node (node (node (node (lf 1335429) (lf 107214061289518) (lf 1335429) (lf 1335429)) (node (lf 303139) (lf 7822230229749414133804) (lf 303139) (lf 303139)) (node (lf 12684992669) (lf 1071984265065775208) (lf 12684992669) (lf 12684992669)) (lf 7449927751)) (node (node (lf 92919001391241) (lf 864770300809052176) (lf 92919001391241) (lf 92919001391241)) (node (lf 128104447402149) (lf 963870381587398710) (lf 128104447402149) (lf 128104447402149)) (node (lf 5436416009) (lf 129751768203276) (lf 5436416009) (lf 5436416009)) (lf 16443547829)) (node (node (lf 5435957261) (lf 6641602571436743295004) (lf 5435957261) (lf 5435957261)) (node (lf 4362444817) (lf 85221681618958) (lf 4362444817) (lf 4362444817)) (node (lf 5704818709) (lf 17181229094) (lf 5704818709) (lf 5704818709)) (lf 3195173)) (node (node (lf 100615582834823) (lf 105563719991326) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076653869361651925142) (lf 891797948437413910) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241820701) (lf 8781587028970692018232) (lf 6241820701) (lf 6241820701)) (lf 3309929))) (node (node (node (lf 2483134469) (lf 589891) (lf 2483134469) (lf 2483134469)) (node (lf 99517413499013) (lf 11543363628) (lf 99517413499013) (lf 99517413499013)) (node (lf 864796144030826654) (lf 6124994647185017716744) (lf 864796144030826654) (lf 864796144030826654)) (lf 7584161833)) (node (node (lf 13624500363) (lf 123154966773776) (lf 13624500363) (lf 13624500363)) (node (lf 15772000427) (lf 12885540928) (lf 15772000427) (lf 15772000427)) (node (lf 61028331806735) (lf 130851414065166) (lf 61028331806735) (lf 61028331806735)) (lf 7852597305)) (node (node (lf 12013707411) (lf 85767007830044) (lf 12013707411) (lf 12013707411)) (node (lf 16308953267) (lf 1044920334828765192) (lf 16308953267) (lf 16308953267)) (node (lf 65426780905495) (lf 2097220) (lf 65426780905495) (lf 65426780905495)) (lf 3359031)) (node (node (lf 31337759301653) (lf 774711499716657192) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953542169) (lf 16509747227) (lf 35737953542169) (lf 35737953542169)) (node (lf 14967038111) (lf 1071984262045827140) (lf 14967038111) (lf 14967038111)) (lf 107212048007184))) (node (node (node (lf 4764803079) (lf 7822104113566684741648) (lf 4764803079) (lf 4764803079)) (node (lf 100616656707719) (lf 95662746697774) (lf 100616656707719) (lf 100616656707719)) (node (lf 1728707) (lf 1153011673687425032) (lf 1728707) (lf 1728707)) (lf 1941613)) (node (node (lf 702640716170477700) (lf 6715425574329711493144) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1062952877763674276) (lf 963886874261880904) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750412305) (lf 114359142055956) (lf 53331750412305) (lf 53331750412305)) (lf 3219847)) (node (node (lf 117108525670547) (lf 123155772080156) (lf 117108525670547) (lf 117108525670547)) (node (lf 103916265447589) (lf 1044920335097200652) (lf 103916265447589) (lf 103916265447589)) (node (lf 712777) (lf 135255903092846) (lf 712777) (lf 712777)) (lf 3342661)) (node (node (lf 101165338640520) (lf 7084360464600666636328) (lf 101165338640520) (lf 101165338640520)) (node (lf 101716973658265) (lf 1044926383417786406) (lf 101716973658265) (lf 101716973658265)) (node (lf 1876163) (lf 1153056760509939822) (lf 1876163) (lf 1876163)) (lf 819744752982736926))) (node (node (node (lf 7305658333200028598407) (lf 7084324422609508073488) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7046766631) (lf 7896026217641687826484) (lf 7046766631) (lf 7046766631)) (node (lf 4899528773) (lf 7674737322161552801800) (lf 4899528773) (lf 4899528773)) (lf 7584211025)) (node (node (lf 96216999387271) (lf 10201169944) (lf 96216999387271) (lf 96216999387271)) (node (lf 1071952929991475342) (lf 917580) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1712272) (lf 8560181045397803286550) (lf 1712272) (lf 1712272)) (lf 3244303)) (node (node (lf 7822230220957885309060) (lf 94568603549726) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 34638307581975) (lf 1071934784895041550) (lf 34638307581975) (lf 34638307581975)) (node (lf 1827037) (lf 936839987327434790) (lf 1827037) (lf 1827037)) (lf 3244369)) (node (node (lf 990878240020267148) (lf 8265096200508301541416) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564827) (lf 134150821412932) (lf 1564827) (lf 1564827)) (lf 7315693637) (lf 94568939323436)))) (node (node (node (node (lf 1335431) (lf 11678277678) (lf 1335431) (lf 1335431)) (node (lf 1400995) (lf 100067101294636) (lf 1400995) (lf 1400995)) (node (lf 4362592311) (lf 1099009161364930670) (lf 4362592311) (lf 4362592311)) (lf 6912794663)) (node (node (lf 756688309476966532) (lf 954842291477479440) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 101716168319113) (lf 8265105215404137693238) (lf 101716168319113) (lf 101716168319113)) (node (lf 5302214667) (lf 1062926485121695756) (lf 5302214667) (lf 5302214667)) (lf 135805928259798)) (node (node (lf 114908697059469) (lf 6715398554930970476572) (lf 114908697059469) (lf 114908697059469)) (node (lf 7583834153) (lf 130852286586990) (lf 7583834153) (lf 7583834153)) (node (lf 134155184283858) (lf 127555697705016) (lf 134155184283858) (lf 134155184283858)) (lf 3162407)) (node (node (lf 118208171532435) (lf 10603823134) (lf 118208171532435) (lf 118208171532435)) (node (lf 1515577) (lf 1098963531296833558) (lf 1515577) (lf 1515577)) (node (lf 15101304989) (lf 9076897063737167347768) (lf 15101304989) (lf 15101304989)) (lf 3244397))) (node (node (node (lf 4630814725) (lf 622659) (lf 4630814725) (lf 4630814725)) (node (lf 8412490009117514285188) (lf 1008900882047959084) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115624304824) (lf 90169080578056) (lf 106115624304824) (lf 106115624304824)) (lf 15638249700)) (node (node (lf 42333143965709) (lf 6641584554839210524696) (lf 42333143965709) (lf 42333143965709)) (node (lf 1417261) (lf 116561118134336) (lf 1417261) (lf 1417261)) (node (lf 52232104501263) (lf 7674593210272011567118) (lf 52232104501263) (lf 52232104501263)) (lf 1007723)) (node (node (lf 14161436819) (lf 963856087936237596) (lf 14161436819) (lf 14161436819)) (node (lf 31339638464533) (lf 1107970729612066824) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116066455) (lf 130855172161606) (lf 135804116066455) (lf 135804116066455)) (lf 3391803)) (node (node (lf 3825410071) (lf 7895981175048344272936) (lf 3825410071) (lf 3825410071)) (node (lf 35737953443865) (lf 747687708499165220) (lf 35737953443865) (lf 35737953443865)) (node (lf 141302345474257) (lf 8781587036667273412678) (lf 141302345474257) (lf 141302345474257)) (lf 10939990040))) (node (node (node (lf 4764917767) (lf 85771570872336) (lf 4764917767) (lf 4764917767)) (node (lf 127005338427527) (lf 963865983540903982) (lf 127005338427527) (lf 127005338427527)) (node (lf 97926681115941660810297348) (lf 8707610875103090622472) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15906726061)) (node (node (lf 774704907479523460) (lf 8264961083723387158552) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1433647) (lf 15033172040) (lf 1433647) (lf 1433647)) (node (lf 44535388905489) (lf 17181081620) (lf 44535388905489) (lf 44535388905489)) (lf 3547567)) (node (node (lf 117108525703317) (lf 756691603649003550) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702591025301) (lf 1107970729880502284) (lf 134702591025301) (lf 134702591025301)) (node (lf 794709) (lf 17181884534) (lf 794709) (lf 794709)) (lf 3293511)) (node (node (lf 253979) (lf 8264961092519480180776) (lf 253979) (lf 253979)) (node (lf 864792845495992472) (lf 1107976778201088038) (lf 864792845495992472) (lf 864792845495992472)) (lf 1892547) (lf 878296496611885096))) (node (node (node (lf 79790579942186610048679940) (lf 774698308261478416) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3825541157) (lf 954862082686779444) (lf 3825541157) (lf 3825541157)) (node (lf 57729796874311) (lf 8560226073697495678984) (lf 57729796874311) (lf 57729796874311)) (lf 1990771)) (node (node (lf 6420178585566483398790) (lf 963853890657894424) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3154485289) (lf 15033172046) (lf 3154485289) (lf 3154485289)) (node (lf 5839167571) (lf 11006410788) (lf 5839167571) (lf 5839167571)) (lf 3162391)) (node (node (lf 47832447000599) (lf 8264925058224903012382) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107957927) (lf 738675560972320788) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827027) (lf 8781541983078813581350) (lf 1827027) (lf 1827027)) (lf 3473755)) (node (node (lf 1302559) (lf 117659019165736) (lf 1302559) (lf 1302559)) (node (lf 855787295240175770) (lf 1044943975603830854) (lf 855787295240175770) (lf 855787295240175770)) (lf 6778560549) (lf 107213927055404)))) (node (node (node (node (lf 1335443) (lf 107215269232704) (lf 1335443) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 94563100852268) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228309023) (lf 76974940848136) (lf 4228309023) (lf 4228309023)) (lf 15638257831)) (node (node (lf 1006739467) (lf 79172354015248) (lf 1006739467) (lf 1006739467)) (node (lf 828755251310133384) (lf 954868679756546112) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 44535388872717) (lf 9076689873965052117004) (lf 44535388872717) (lf 44535388872717)) (lf 135805122822326)) (node (node (lf 936828446616682632) (lf 98966515908636) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11216124835161132335120) (lf 698139315229851656) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 1098999269653364884) (lf 17181376568) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3326247)) (node (node (lf 6715326495144419672198) (lf 8265096195010743402526) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3825655861) (lf 12349300792) (lf 3825655861) (lf 3825655861)) (node (lf 6510338135) (lf 1071965570347876420) (lf 6510338135) (lf 6510338135)) (lf 3252619))) (node (node (node (lf 10000375941) (lf 14362001475) (lf 10000375941) (lf 10000375941)) (node (lf 30239724216359) (lf 98967723868206) (lf 30239724216359) (lf 30239724216359)) (node (lf 140750441922744) (lf 108860778528776) (lf 140750441922744) (lf 140750441922744)) (lf 15638249640)) (node (node (lf 86321394720907) (lf 7895963151853741735960) (lf 86321394720907) (lf 86321394720907)) (node (lf 7315234853) (lf 123158187999296) (lf 7315234853) (lf 7315234853)) (node (lf 1712209) (lf 8707800029585975410702) (lf 1712209) (lf 1712209)) (lf 140753864720572)) (node (node (lf 29139004497941) (lf 10469621788) (lf 29139004497941) (lf 29139004497941)) (node (lf 93091568025198314593337380) (lf 698140415009931276) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108003719927611542) (lf 130855843250256) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3408193)) (node (node (lf 3825410057) (lf 783718699239850024) (lf 3825410057) (lf 3825410057)) (node (lf 106115288719541) (lf 1044925283906158628) (lf 106115288719541) (lf 106115288719541)) (node (lf 140752589652176) (lf 9003083073541012045894) (lf 140752589652176) (lf 140752589652176)) (lf 783715955829489692))) (node (node (node (lf 11208302727) (lf 711647911062257680) (lf 11208302727) (lf 11208302727)) (node (lf 8486322021408760414342) (lf 954858786031042606) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 98531217785703672605851654) (lf 7674674271766769500168) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 62129856700463)) (node (node (lf 43433863553039) (lf 864774698855563288) (lf 43433863553039) (lf 43433863553039)) (node (lf 25841409253391) (lf 639052) (lf 25841409253391) (lf 25841409253391)) (node (lf 62128917192777) (lf 108861718052886) (lf 62128917192777) (lf 62128917192777)) (lf 3293449)) (node (node (lf 99516339626117) (lf 8264898036627138740254) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857885867424759956) (lf 738675560569667598) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 696345) (lf 8560118002699601379364) (lf 696345) (lf 696345)) (lf 3457357)) (node (node (lf 1269907) (lf 92364211814440) (lf 1269907) (lf 1269907)) (node (lf 516157) (lf 936849887965347896) (lf 516157) (lf 516157)) (lf 1925283) (lf 92369916067880))) (node (node (node (lf 79791760605869320014209030) (lf 783705505100316688) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57728185999397) (lf 116560312827956) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259986953) (lf 9076734907762302648328) (lf 57729259986953) (lf 57729259986953)) (lf 16443662515)) (node (node (lf 783713206245908614) (lf 10201464856) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 4362461225) (lf 123159530176596) (lf 4362461225) (lf 4362461225)) (node (lf 14295916691) (lf 135250937036836) (lf 14295916691) (lf 14295916691)) (lf 3473693)) (node (node (lf 47832447049751) (lf 7084369466302363254814) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802505339063) (lf 891797948303196180) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728667) (lf 1153052357631524902) (lf 1728667) (lf 1728667)) (lf 3375457)) (node (node (lf 10551960982613777399822) (lf 6641611587432091074604) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4094009373) (lf 1107994370387132486) (lf 4094009373) (lf 4094009373)) (lf 16443613413) (lf 11544059948))))))
set_option maxRecDepth 524288 in
private def p23195 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b423447958f4a1e52375c7a30dd53c0616085ef094a3c0278cc71706393c5e01d80968e6b1ea439a83e09db708441368eda9e2b17e403f4f138c1e12e422f4f1186d63b72787c67b0d31148610a8e2c8a3b14742b885209e1b117c785c0e70dde1d52784c59b03dd1c8630d86388e2f1c8438b4f0787ce0baa782c63d0b9a1a5a781c42307160f9421b46f78f461bda1a8c36b04890d1e1a8834707ed3c0632186549dff0d5c0b44efd8bae17640114efb86f20fda77cc2d701f53bde22283710dbe3b7476aced50ead14c629885829deb187c31e4ef3809e184a778c67f07ed3bbe30e86368103085412f407f8c8a196a000c07f00020202776c38304bd3bae221802d08ad39760e18e5c9dd318643324ee78c3e18da772c6fb0e093a1615983f68e933a143a44ee3805a1502770c2110c2a0dc41224edf8cf61a5a76ec2110c2e091272fc61f1cbd3b6e16c82429db300fc06b4613888a184c29284609daf38bc3a94ed58efa1c72769c2db0485150622185f30a1a115a29fc53f0aee1502768c06d1c893b3e27d853c9d9b143c22b4ec386e23b0a36fc6130a5e11821c9c77d0dbd0e461c883eb07253b2e01c81150d3d3b262fd863c9cc7083c7314ec384223b0a38dc71b0ddf1e7c3774ec7801a00240cf4ec580120682761c60d00aa0912232c44b08c90d96033846886c30d941f283609d83164c75fc5ab0b7138b60368e2c9d7b06342d7853c834f06fc0dd8cca8347069c00a81a287370ecc1cd83ad11a53aee1de83b911a13ae675c8ccb036e331a75cc1bd0362337275bc12d02c90dfe322866284170fa41f185ad04150dee1bf837b07ed3ad6214838a9d6704b40d04eb18b92172c3314eaf89a2037c32f8cc095b7134427284dd15b51e4639d879085870d340b24223841e00bc16182229d5b04b40b5469f814a034234dc69b0baa1a7a755c14f1d55098610a862904c116fe2128e368b7b16fc2b785bc8e671e843994eab8b363752754c2cf05aa0ab40674ea78d321a5c1c4853a83e7076c0f94ea5814a033a751c1e103b6033a750c0a501f1302610b82ad00451a8e3518c089d03013c7404e9f884a10da74ec2d70cc93a6e30b845f888a117a6cbc6ad0d66365a74cc6230cc13a5e222805908c13a5619383f69d270fa41fa82cc9d23085431285e49aeb01340278d749d1f19a436c4e7988f239e2746c12101313a2e148862500be0972744c2d70ccd3a1e03d870f8e1e3a163d286da8e4b1e7c3924e838c6a090c73fc6690f151c863d187209cf339e473f807a9d03111422f875180f61d4473fc7a30db139f600a801b01f139ee15582ea9cf3111410887170ea2091434a84609cef186431c4e7587f610ca22ac44308a939ce3d1875099eb33d4684826519f533d613d826f19e939c610782229cdf0bac3324e6d84961992735c6190c6d39a610a86250bca006412f4bb197621aa45d44e67888617ac24184549ccb19f42c14e63866e17b4019822499133224087810719553226644810b1919398634886be81af04b40b340d381a6002c06b4ded885637b2367c1d7083e05cc0fe444183ae108407181fe84131e0c3c2874082df0774104416982d200340b7443f842600f43018355052e08e204dc44107c610fa04cc09b00120262366c0070d9e1b32235c06b089614dc313846a8c770a3c31d4e5f842a0e04149825e9b8717b4111432f865e0fda6c8cdc31b161aa46c84dc38d661aac6e14e5d825a069272dc2ab059939665b685829caf39543c6474d8efa1d3272ac7a50e1d394e19a83d687330e6445b4e518c3a3932727c50f11c91c5609783f68da71b4c38a40b183c202c2233c44b08cd393622584689c97188c724c62b05d939162258e449c7b08ac01146d78e1616cc36b87868e0738f438144bb89761c2636a87089c8f19143304e458c5611a2721c21504c13906096819e9bb3165c6ec4e3f881e07c271ec7a90efd38ee0b0814f004538e60a5815b004538de15582f083e3166c0f84e35889611aa719c44b0c5611aa718c2150c560982373c74b0f3e1b9a715c1db1c551d8e3d487628f2f1e7c3cb4e2f8f4a1d22716c62b04bd1d9e37d87808dab1b543b34e1f83b6387a715c40503e538a63a6877d0e25389e2018e048ee31d243d287709c4b1cb43d086fc9c3f167470f4e238e921e943c64e2183ba078407c4e1f882607ca70ec6210cc1386e15582ec9c33186c31b4e178b921a62320c6ad0d62345a31fc63f0b92190270acd1b0d66351a709c5d50bb61982708c5c90b961982707c6210d31383620184369c170f4421b4e09879a376a703c21704320fda702c2ab05a5380e1f382ec9c03016c04a800b01f137fe39f86fb8f4e1bea6fec22908120b32395c7a70e5537ee19283409bf30d146fa4df7864e37d6155840907ed225620581551ba9217644a80e310b937ce0f981ef081605aa6f8c32506e937be1e481ce9bdb07740c582088f1317ec31b47438e1a19a63d1871681ff038c07f46678cce174c33440ff8cbe32ba07ec0fd002603fa365c6d70e85171e36587890b8d37ae09680229bd307741054de789f6146a6f2c73d1bc71ea43814de1886e377e1f2838c9bbb0f2c6edc401086d376620781f29baf13342d085b283e3076c0ab81f09bab076c0f84dd383aa162c1fd81e69ba3075c2d1841b03f9193632683f50b05) (q (ReplayFast.packedGroup 6 0x3aca1b7c03d046d0db613b8f7c857701240848076857306e47bd870f0001028e10784450db61b6472a86691ce639c4731845f08c20aec15c836f06da05f41f086cd092e028a6f5c0631bd53f1630b82429f873df40868e869f8304bc1994f5580ca3d527dfc13102c93ef6015810d1d0e3e827ddcf5505d206740804fb9821a00027dbc60d0bda19d431a4fb580ce0b9a3a4c7490a8117ce28985f28e7338bc0268211005a17ac366845708aa125c2c684bd0dab1b5439c47a380ca1e8a2edc5db0d253ece20284369f6305e43664faf8db219a43be4fad80d614f27d5c02909123d827c7c0431f1d3cce2fb8f329f5316bc6f44fa78cfe0cca7d2c069070202027d1c0430c060d6411c4fa18bda3df278dc6251e353e7e305847f005617b47cc4f9d8bb6172c3494f9b8bda181c3368f691ef90416013804902093e663c8807a9f2f17ac7c94f958bee39c415b869e9f27115c22a858d09ee3e46254875f0e713b4e3088ed29f1f0a642fe8f8d86a608e27c5c6110ef117d619c85f49f1301ac7284f878bee11522fac5f504493c062fb8f009f0b18741b24f8380f63a3c121463d8c3a18f27c0c67508ee18d27bfc46d1c29277624f89dc9df3016c08a80a51df13df601782bd1ce13dee01a833704493de602a836b04893dde30182389eeb187c7644f738ade14f27b8c15d1bcd3dbe0c381389edb09bc16c89bc9ed701740e280969ed339543c686349ecf0af424f8a1e9ecb15dc2dc4f63806e17dc7b083370e9e1b4c1124f618a1e115a7afc27b090e3d762fb8e711c52115a7adc3ed05a53d6601b85ed0c6a1e3472a8e71056e3b2a799c03708ae08942848f329cff183473f4f578c1a09d4121471f8c2e016416d84ab0e3d3be630b80590cd23be41214f5585d23d4e3128e428f470ba43d14e239c46399a77bc3c7086d0ad6164864905691dae018849f09ce1db43b58e2f1ce63bda785c0531d360b747854f51864e0d6a7a7c62904b93d3616e8880856b029c15a4f4b884e10f247bc5650a9623da7a4cf2b1ccd1b9e2f7809f00620b0405e86e708a93d1e30c8f458bf218e27a1c2e307b53d061f381f29e7f0de40d2435180aa0d4270ac0511c2939fe76a86751cfd05460a881389ccf00c473345f38be6115a79ec17708c13cee2f587849e730b64121471b85b21c6a79bc4051ba93b7e21382049d170dac7454d5f865204e2520ca5702fe29026acc61b1dbd1e963d28d5f04de356279aced708c13cae3b7874a9e3f16b41034f1380c2119a788cbbd0b051b46368871c9e03127c22a4ef788aa170422f4e239c463a9a73fce7f1d4d3b6e75385eb006a1e3471784569dab014416c860d04853a9e2f586349d173764741ced51cc5399e24f8e668e3f1c7c6ec4e79817e008a70acf090c2e0b6438f4df39c2239aa6e1ce131e5d356e21587a98b5a37a23d3c6191c8d1c6e073871b04851c7e3ac871f04851e96142826b1ab51e8e312825c8f43185473c479f8c523a9a3cec1db1be51e163068e828f0717a478f46418c8238523bec0491e551dee3358f008ef3013476d477780b23bda36fc4450dbd1dd602c8f10858704bc1614773841e370a0f3c1d503cd07e60eb81f883ff075c0ff4221841e0882113c20f044d087e107821e844b083c11241e983aa07a20f5c1d503d507960ea81e488b3110c22c420183ae08020fec1d703f907ee0eb81fa848f0844123424184220902230c44508c1090e10882428e8b121c745412b8e8a04aa385c7450e151c063a287008deb1e1437a473b8f0a1e0a394c73b0e511b8639d86e08da31df436847578efa1d5a374c77d0dd1028e3ce80a28ebf1e743af472d8f421cb2371c7a70dc51b263d386c88ebb1e9c3ae47378f521cda397c7a90e5d1dbe3cf876e8dcb1e9437240078f46001a2b6c77b0ad91ce63bb856c8e6f1dcc2b646f58ef215b2371c7750ad90f8639c83e08d931cdc1f0412b8dea04aa051c6e30145001e36480068da31b440034f098c2e0164256845e9de7076c7844edd8c46119274dc0531e25398e02c8edc9c1b11f4779436588960d92111c5f10445376602c8e9a888316a4220427f84fe398a283c4251c1912660ed8dd88273077c09c42b5842e0ad212ec21504b91136226849883db076c0f641ef83b607ba0fac1db03e908ee109823a8473084c11c4235842608d211bc213046d096610a825886670864199444f889e141a119c2130465081e0ee8206841b0774106420583ba081272fc0691cbd38c60368e30996b014c02c8cb4871b0fc41f6838c9d9b13ec29c42d58306008a168c2d107ce0b52745c0351d993a0e1378e829bef0184173c6231c990b8e2148df684bf0a4402f82151d16189417182e704bd3cce19a816a8e3f1cec38f4f1f850a3c7a1a8c27306a1097e12f8f3186ee0fda797c6210d2d3a0e10882db0cda3a0a796c091001603ea12dc215070618a412d4eed842a3bb2766c4430bd63b32719c06d1c65115e2218456848b08441224351842218341a84105820a01ea716c2151c593b4e1088ed29c5b0e047164f2b8c1a3b6a794c0a90b053c9e0338e349e4b17ac303866d0c693c8e086807a9ddb18a477647918dc21e4431a4f218f221b8278fc6710c691d263a4807c830304a40d881809e2f071c78b45359d1e01da298c5350a613c7630e8469889601842344f1b8896) (ReplayFast.packedGroup 6 0x19563d583e907ea0b4c3c18bad0cd6190c83481e103ba1ef43e085f104461c443cb87250ef619543fc87cb20ea2d923e5c2dd020e0c723e0c1e103ba2eec2528a0313620b7404580f716bd1ef63de87cb17751ef6131827b04ca28ac2528be90f7a2f223c1c78317591ef630f825c8f071eac021803d07d20fd4169866b0f061f045a48b1b167a17bc3de8b4504ba181430f8b4f050e418a3dec26d0f791f0616087c10f97129451547c185822ca43e08bc904ba18ac30f8be517d211fc14389ae8f830b6c13689ac8f0719ac021803d004a098c11687c105821f2c5948b7d021a1e0c5e482db0c22013418e871704851e0e131828b051e2f6c5f481b90c0e124c3c18f211f711f2e16081db094a17bc3bd8a031222282c3cc82db0e9a115422c814516f22c7c147848b17051f06131866b008600f45a48b1b167a17bc3de8b45051e2d3c30390628f7b0b6c308804d04861c647178faa8f570fa41fa82d303be0fbc0f0907f0f56084c10d90810046112c3de87c105821fc45a98b4916962d1483582ed05b62d3c14d8b1b08e6201a3e0c44b07ea076c1f78b51182a2fac5fc87cb05da2f4416d880b01761f023e5c60f0062098c146828f166230340868473009e01ec3368f211d4d1ef65d583e907ea0b4c0f081df0f56084c011821b20fe0fbc3f882ed0f951eae83f83e907ea0b4c0ef83ef03c241a43fa87eb05e20bb410a80230f561ef45a9866b0ff91ef62528ba08f5741a40ed87bd16a22f045f580b7093e1eac8308c05181a0464836827916611fae83481df03c21fac84787cb182a2f0416d8bd1042a008c2eb906104ba3034131906c8f971fac0f081dd0202077c0f0908b042a1f2c011508f8fd607840ee8b53211b0b740808b3aa0d342348348b50a11b0af41608bc0a117422c16e82d917a5422e2c0857b0aea15fc5b082db1cb142260f081dd0201421e5e482d916c942060ef81e12101209e2368826a10b07840ee81011c420b5c0818f82a1073a3c03d5081846e084c2e78022a0ff077c0f0907d004641ce2eb9072a0fb17642ef86608fef106c21947f583be07843fa87f700451fe63fc84a1093a2d223fccb4d094a2f9a3e5c1dd0ff21fdc3e580e316ca129459d507ba0f6099413c8b24a0f72edc1368b22a0f341e413d826f176d41e65df8265179d41de08c8e20a0eb046407b50738bba1982836cbeb0bee0af4018844b17f21f5c14a8b3108e641b2830c44b17f241845f5507184f641be7b48772a0db013c7e147f18b9e112c83682c10fee12945dd8be5046e0a341478b2917d211fc3f8506d83be076c5a48b4b168617bc11b826305160a341478b4716362d3c016848b009e19c430586350f1a1e3c717839308ae01f428481ab0372059c59e506b96a62d442f483e907ea0b4c0ef83ef03c22d1417682db0fd60afc5a1821300462d242258b4b00b211c43c247eb83be07843f587e9004541a615f8b42a0cf08540ef81e120ce098c1438b1b007a008c2e78236a0cf07840ef8b490c0e085483180230896173c5a5823708e23a6c146863516762c6c3c7802d009e0e4c03d906582063882831cb49004a00f40218b1b167a122c76d86350a261e3c5aa83930c06418c0dc8b47051608d2831c1e103ba000415d810301f22cea830c4710fe139862cc840d1cc108d61aa8234a0bf02ec0f4505d842e0854175505b8b3641660568582a0af387c01f902c8337065c0cd8022a0ab0d6481c505385620bc2828c68d0d1e1792827c42b0b5e06740b7504d8baa1724349504b8856062c10250498b5e063410350478b5e06340b75045885606641025043899e168481fc58b207e1d9c2d950418afa15e429e503f87fe02d40f4424f849e0e4281ec085024540ee20986bea0271674809502d8b3a40b281cc603047540de2ce889485e7092c14f42ef85e60fb4177503582ae3bca812c40b204940ce732844ea06317f411d502f8b2e2252816c4131ba9407e2ca901ea0571094705443b880e1b1421d5029880e1b02813c06504b140960aa81eca047109470450218d8a1afc36085db8bfe176c32d501f8d8a1b0280ec24b04aa0f6280dc38100d2390280cc24905d9405e3108662a02b08d430186010d85404e20986c0a023104c0f844a9892a12a277bc4231ded403e1e28436a017031c805500d84520d6a805c0c100451cce114829e8e0f1ccc38350098b2e3752803c06505e13df62078f7ca00b13fc09c4f7d8b2e3df2801c2cd2003180411c4fff87a2021c0e74ffd84523fe47fdc6b9059d3fe6114835c9fef100c7ee4ff589f614ea7f9c0c91c3d3fc624a84bc9fdf05741af4fed80ca008a7f5c4ef0b793fa62d68dec9fcf101c7ee4fd3885a3f4a25dc62708c91176362843c840316a40bf845d09760802325c13f03cd02be16980af0c9611327f2c1631ba93f8e2ca86c51fae3f8656c854f160d3f7e22e8dc09fbb109421e4fdb8b2e3cda7ecc5770a2d3f5e2d585ba894f3f2c2534fd5828a07aa7e9c0f10f513f462c985ba9f9f0f4404d4fcd81e20bc27e5c75f0dfd3f26047811c9f8f189c2344fbf889a160a7bec0c903e53ace0218fbe9bb7108c1df8dda99cf1b1404d4c5384920baa619c59703e530be03584668877108c1e3843a80af339c619805900ae30ba619cce718a601546194ce7809601340278ce6892f17dc7be43e18382))) (q (ReplayFast.packedGroup 6 0x39cc3c68f250f2a3a9c3fc87930f3e013c3f9855300f91e7e3cf8bfc8ffb1ff4312862117ad1ff660c862917a51e4e3c986230c4e30623fcc04d04860c2403d479581421acc3d587f11c5e1e3479286a90d5a1814305860d0f291e7e2bd857f17fe2f2c33d879e8f2b02843c987948f5700b435486ad0bd61b6c1c98e2f0f1e115c79285470ff21814305860d0f2a112c3d547f987261e3c79287fd0db239cc3f987f90f291ff660d86b9182d1fe6311864508960e4c3c78f250db219a436d8e2f0f5601343face9d04851fce02784608f2715ec2bf81e11c6a1e4c5eb853d18322d5c7dd810516e11e4e2358e4716a61e4c5ca47f1850e00b42f5874508ae15042848b9f0ff204347dc807b03561fc402681db17aa3bfc5bc47f18ff2043403d804f1f7206d40d581df03c208543f9828b0fea2dfc02287f08feb076c0ee87f48ff3076c59e8b5506ae05a40d581c300fa012c59f47f383b607740868fb900f606ac0da804f0fe61fd680d816906ae2e5a3f9cb7f1c5a2dca3f8c44b00451eae771879b8f36391c60b479b8f361ae460e479b8bfe19ec35c8c1b17b21e663228e908f2b300435c8bfc8f2706d47dc4791845e0b32394c49f104d1c9e13881bf00f91ba60ef81e11df919361fa83ef03c2077430c861f05da0402321c5f90c6d17a6087849f10e502860508baa863f012c0d6807681430fa41fa82d30f56028418f8b210bd22e8401d82c1094a190c25282e7143e2dfc238864d1705190e1738a1f0c861b8e5d284711751195632a86dd811621cc0878ba68cab190c50f803d03b6244401289b120f21e8c32a88c3027e050422c874f0da618cc1138bbe8cab022464488728c8700f401d86550c32190c764465583b624441f4857507e615fc1b1851f14160514512464383b6244401d803d07d20fcc046829d11860d6c09f8a0a8bd3009458d803d00762d248348b430bd22d3c3218b3d16862d241f4857507e615fc5aa83630a3e1b722f4c5ef0ce209ec3b98e550f1a0b9c5a584710c1618d218fcb4101421eac01283e907ea0b4c08686550dc6013c18f85e916d642241748bcf04da185c84286e788e62fa22f4c04f0ce217a4143847f0c163e6218fc6e717d20434239831e8dcf19c42f4828708fe182c3c881048dc70b9c1608bf717ca12942458a1e8cef12447da8bf68cab0284326c3e90aea1b0c321c5fb1cd5142e0f081dd05d2040218fc4a50dcd088e1f9857f1dda1b8a050c7ab001e00441f483f505a616042bd83ef0aea0fcc2bf864d0caa0bb41118263063e09e414382830c8602845e18c0f0a162f8a321c3f30afe2d0c5a78b470a1717f430f8eed0e4d02862ba85810f5615ec2bf864d07ea0fbc32a82ed0446098c18f8279050e0a0c1788025001e00441f482d3021a142c5d480a1094a3e145f240a18c3e0b0443980a117762f942fe863c81430b040ee896b03b6244433581d30bde1dec3cc879b0dd21d34394845901423934589450b8a162fa42f7877b094a11cc3cc874d08a9142e30784450582190c30f850b17722f6c2fe85ef0ef612942f287930fe619dc2e3450b8c3e0fcc2bf8e5f1dda142c2fe87278bca1b8e11a86848a1715ec22d857f0a862eec5c48bc7094a14bc513431f8e4e2c6c1608b0b07d20fd416987ab07de19541788bad0cd600940e981db03c2077459485ef0ef612943cc879b122225ac374874d0e52116407c80a18b1e036416b8103017a0c7c51180a108360fec2d481ff0e0a1bec371850b03cd1c9e1f483f505a61eac1f7865505e22eb4335803d20d21c9c08c87f914511c9e0f081dd07ea0fbc32a80f905e11b76289833b141d088e1fa83ef0caa0bc416b87ab07d20b4c0f081dd0dba1c9c01287f10cd6088c58d803d169241a45a185ef063a39c4391ce550e45088e33582c1063a1c8c3ca8e550ef6088c594803d17751fc65a98b3305822fb425289b1011621ca36ec3f507de195417882d70f56009436e90690fe217c473887110e4a1fd418e86710cd6303c5a98f8517f6013c7e1847317d91fd61fa83ef20ca0bc236ec3f507de195417682f10f560fa416981e103ba1b74393c10301f11b7602182d7004a07743fa87fd0cd61b7440582c1063a1c8c393879507261dec03b8b7d035606b40dc8b8d17b6280e1c08ec690172d24239880a8dbb19ac03d86db0db21b747178e730e4a0c741608b49167a17bc2f98b5520ce2d3c1478f748ffb2d4c5f682c1094a26c411682490516282c509839f17c51fd6027880b0ffa1fd45fd480b8fea2d2a3fec66b05820c7439187950ef62f943fac62b06c91fc68348b4317860434335831d0e461e543bd8bba8f07077c0ee81ab037206b45dc8b890702067a32ac7830caa2e6a3e0cf2100f5195632a87830f82098c83d827904f6097430f8b2e8f831f043c18bad20d219ac11187110e4a1f2c0f081dd02022d723f5d08902391f0632a83e907ea0b4c3d58783175a41a42ba857b0b0215fc326802516862c6c2f882791ce21c3433487c10fd62d140268ed28fd7190c3358b430be2009413c8e711caa1e3438983930e1a083c007801107d20fcc3f58b4f0c3e0a4c5a38b4908861fc42e386770bca17ec5aa835d067228423f8c60f16963e1459d81bf05751fae303863509162d223e0c3e907ea0b4c0f081dd211a26b232ac65516811ef60f081dd20e9) (q (ReplayFast.packedGroup 6 0x1f8c722810f0142284404580bd10e9207e5fb8bbf181e2fa425582bd093e288a3f1cb4d17ce301c6018cf9090e3e6a002cba70022193443889c3042a02841fa81df07de07840ee8a1f0c0200f411c86e90046097404082f101f2040c6ed80051742127c5a0400588961f8c40f83170009287e008864d10e2270c1fa83e9059a391405e8a231366284c24f8b4304f62d3a509cbe904f62eea05ec0bd1426127c50f846d09062fda509cbe509562fb2508c1df03c2284401149c3856e27744e1887693bb00f484049c38fae270c2418b4f057a2efa4e1c9c31c8a1db24e1c7d708b626fc5a18b4f017a09ec4ef49bf821e0af424f8bbf17863d244e14877969a0af467c47d78fae2d22002cba716822e945d68ba10956127c00248718c9a187c00882951e8a0282394cb9b04ee2e7a326c7290fd61ca43268fb517491db62c0857b0aea15fc5a582bd1e211ca61fa8729174e02841f782eb10e21db484587ef10e621dc3ca87130e9a399c843487796d60b645e74873976e0b645af47ef8c8a3ba23b6c87107de0fd4175864d07d21ca4166876d0bb21fa415e8e4d17791db65d38871021e0fbc1fa82eb0c9a0fa439482cd0022077c0f088730eda008c3f7907910ee0af45dd8483177d21de435808b13591fbe2c0857b0aea15fc3f78e51137d21ce5d38871021e0fbc1fa82eb0c9a0fa439482cd0022077c0ed81e10eda008c43b8872937f26fc5e54877a0f216042bd85750afe394443b89bf84ca3c42439c855011626f2438c3ef07ea0bac3268729174e00445a58b4516762d0c132810b05b21fbc406c6e91c991fbe3f7887f1102130443e47ef811627044de84c1137d19363948ba700220fd40ef83ef03c2284c32682eb0fde2d1459d8b4304ca042c25682d913822034440808b00451fbe1f783f50c9a0bac1f48729059a2e9c43887ef093e21cc0878bb7196a2d7c30b84ad013e0b64786487188da1fbe5dd8b6517920af425682d91409193650983e907ea1ca41668ba700222d0432687ef08ee11b45f447efa0f2043c0ed87ef10aa022c4ee8ba090ab224c42a80bb10e11fbe0ef81e100461fbc15e8b9a8c9b02842fc864d0c6d1fae1fa83ef0fd5284e1f483f50e520b340508a118b9e177432d47d7857a2eea394cba703c2077c1098011007a008c3b68b4103c2077c109803d00461ca45d0476d88962e923b5c1df03c21f543eb80228dcb0b3432d40bd94222d2a002c46d0062139c3b5876d000a1b9405e4a1189562d4a507cbed16ca1e8c5e44a0b83762de24e4c5f91de9270e33784ab09cd223e0df8b7a910701ec7478ed28a6b013429a8ed290f7009c43d8bcd17922edc24b8e291e0121ee013804d00f61b6c36c8e550cd23b4c5e1849717d921de5e68bc91ece2eda439c2bd143d04f608e8864802304f40088ba890df0a0c5f0401181420fd41f485f900220b3431b86e9045618fa40acb4517a62f2c3d58b608fd70bb48444235804e00b45a44011846a21cc00880a10bf20fd41f787eb1dce0bb23f5c011014208d42fc886f0fd642241f483ef102a21f4777854090df422408e87938f2621dc43782fd111d21de17c830710ed1e4e435879311052056845861f04ba0a4c21b4793862221ea37bcb4317862ef408686a78c1e3a0211ac011163602845948b330bf20fd41f785750afe1bdc31d8b2505da0b6c3538299046a3e3c59a8b1f0a3e144c5038a5f061a270a353cb2716721ae459a86430c361a9c59b463b8c3e18ea37bcb330c862c8c302861f0c3a2c9483d8b2b05b6016424b8743048500464e480108a8311f42448be4830300ac0138b4280f309e424b4011814201e409e8b4f165e2fa4013810d002206045df84970bee1c4c1c985411f8604140268b6b0a162f3a2a0c47305ce2fda0c0cb2f002218043c98e470c0a188c3128d75179e01ec36c90850301088e0219054830319a43bc8b6a80231914131826d04f20a0c5e78bbf17c2085431286012102088c00885e480f3028409e83f507d20b343008793102a27245a78be9004e0434507826304da0a0c5058bcf17c2304c31287a301023e945b58367172601240da852900f21b6c36c8e2f0dee15040c08c111f462e0a507c6450c021e4c08680271c3a191460987511d322fda3a8c04f0ea23832505c26304da0a0c5e78eed17c127263d380a0902b04f405087a7165d1e4e17387931cd62cba3c9c79308e639ac5fb47939cd62fa209ec793027a0b9c40a848b08fe244248dc91b091612445f3491b965a120c594413d8f2604f448d848b08fe2d245f28bad10220a1c3368bbb16ca0af47d087230f95246e09e879316362ccc591866d057a09ec7d087110e4a1f2c58e8811102b2cac2388b28827b1e4c09e8487165104f60f081df04260a1c245847f16922fb45f2866d0896008c09e881187ea0fbc0f081dd020239241b2413d80862df4086802717da0fd40ed83ef05e22d9404f804905ba20544e4891b102208b451e813d027e1b3436d807692d73c9474d8b6492230b9c5f248c397ca202c5dd47c18f823a9a439c10d1681209e5a18b4b1017013c7cf47f980f6013c5d247f180b21e123d5c09f020e12e4785479f8c42391a3cac27b1f411e4e3c980a10d5a2fbc35c8bf28f2702843568795050e1e4a3cacb350d722ce23c9c0a10d521ab4359802d0f561fc43a38e2f0cd2) (ReplayFast.packedGroup 6 0x98c42381070dca04a4170800500da098c423810702520b8400288530dca019403483f50af60fbc2bf828717ee2e4c5b585c501ce1ca41788c0f0a86304c16e852e8b8b2fdc25c8c0f04b718947234129850e09e45df4107820e2c82073c645108e098c1f9857f0dca18944298fa5050e09e45fb8b6b17262efc222804f021218041708005169e00640048027013e3a4411c835306aa2e0c342812904b60b5c07386ed0dde1b343aa85c5100e2fa2429c28710dd211e131863e85c30104170472987ea0fbc12d90071dd90b8630082cb046d041e1708b9d00be041c131800510b21ca2170c10704d62e7a083c263020e0b8477689c917611c8671082f5822a0012170c107108e098c38b82e101121ba47a242e190a60252083c847038a098c02d805f00c21c5c2bd857f0a760fd41f783f30bf23d1c39082f5072a041c5ce886716ce2ffc5fd82e106e214a45214867975a07744338b710a4e0dc454c486785c212e45208972820f15ec1fa83ef05ea15fc29d8b5b17162e3c5ca8b990a4a0b84083485985962772423c84710ab0024429c039000917760ef81e10bba177c0114847908e098c429805f0c7e41e2429c263012d14be2978a56908f211c1318601046e0b2c002805b04c63a32423c8470236001402f82630c7e1c5a423c2630131207e16b881e904f013c016807b1d021b6c36c84b7096638bc7398f930fe5207e334824282f305e436c463d853218f2408c26d05b206cc1b582bb1d1e0902407c3f507d2076c0f080cf01a60104167480788e6117a3f1c11b007202523f0c1df03c2085403680228b8717dc01b8e871ce1099e133807a82f3084437586690486090407285c302f2001a3efc2d910fd1f5e03390888cef11e433b47cb801204023e0cf2b08a91ef648d87c117cd1ebe6038ed317991e8e220876f9bca10ca3b5c9df137a038c4ab44af8e3612bc2568bfa8e4712bc5a9471b8b0215ec2ba857f16d239642558b668e2f2ea41378b9c8dcb09b41438bce8dc7077442c858107ea15ec1f785750afe0bc4433886501c62da472c908b095601b45b346dd904e2d3a351c723063919564a980e3136517a616d8f191da5041e25c8a56814300145a08107021a2d7402d8b2080a700dc2fb876f092d004621b8792800b0044050800500a6022c27740a183be078405085cf0ba2008a050c0a10022014c1fa81df07d207842f480230bba195414d86e48cab07840ef85e900461774050865b168207840ef85e90046112c37480a100220014029826307ea0fa41f782b7059a0a3432a86dd17ca2f2435182ed17da1ef416d86e316c919561fa83ef0caa112c5fb8bcf07ea0fbc1768c0f0f7a0b6c5b586e38972203a36ec44b07ea0fbc36e82ed0f7a422c403847117962d9c5fd8ed50cda1c5c3e546dd8dd21a8e1fa83ef0cab41dc175837e8c9b014438d45e981420fd41f482130bbe1b92029c0530c7e001400883f507d217a41098215059a41e43ea87d70c9a0af483b8215168a0fbc82e8b3b05b21f62326c5d90426393432a87de8bd319341f483f5002217a401e82cd00a618fc3518b4117420af43ca87110e4a26bc37182e710222eb45ae866d0f951a8e01e8b9a8c9b00442f4803d00a609ec5cd45e980a607840ef80230bd2173c008826f04f60a1432680968cab11c45de464d8dd22e6c5ce8b9f04720f0c04045e9889618fc3f083378dc62e82029c63f1751001600880a10c9a0014029833718060a547a343378022193410a805317ce077c0f083370bd200f4011844b17ea11c43f0828517be3bb421f86a3181517a60298005066e00445f380a10c8a15d41fa83e90afe0b3443b8cf904f61dac4d8803b135e114432d89b50bfe147a19bc0110c9a08540298b4d0142001432283f503be0fa40f08291051a0b3443b83370046173c32d433799f22f7c1f481db07e600ec0458b8106b61b7419b890f016e21b2029c0110c9a08541fa81df07d2076c1f981e11682043c0298263052a0a4414682cd0caa112c011803b011602341ad88550bd2120c3eb8b7d10a6211c09f886c8bd32fa45df82bd0bd1195632a8be9177e2fdc24f8031057a17dc738846d0edf38a422a46558b0215ec2ba857f0cea139c32a8e671c461d3c30586d30f2a3c4232acbe51776182c05ec7950bda3da2029c0bd0caa014c273c47709062f92029c655017a1934002862504ba0b5c5a0810f0cba08f42738be5141e182c029809f095a3c32273c1e103be193410a84e7004600143d18b41021e127c09087ae89cf195405e86750142193400880051e8e1e8c5a0810f07ea0fa401e82cd0fc6127c733874b0e9e1dbc36984e70f2a2d7c2568bbc8cab02f4050864d002208540028f4716820fd40ef83e903c2112c011803d059a19543f18e670e9e1b4c3ca8b9a8fc700f43eb8a13135d195633a84830fae284c4dd40bd814219340088215000a3d1c3d18b4107ea077c1f481e117d2127c05e844b004600f401d82cd177e2e0c15e85f70ca902f65b58be917ee11b42568ac2800b004432681df03b621c4002826305220a343f180bd16862d3c5a98b49168e00dc2f684831e4a1e347178e5508ae089413f8509066a2cf401d816c817b00443268871000a098c14687e307d20fd41668e45103e02f43eb876d090626fa05ec0110c9a0854438800507d20fd414682cd04c6)))) (q (q (ReplayFast.packedGroup 6 0x4f62f5844301ce074c027860b00f63a0436c83931ce61e3c23084b30d6a1adc588820f0b8d039600380e5020616042bd85750afe0424088813d02fa396424bcea3001238820bec60b01ce076c336817d1d46034c0128041056e2eec2f6906e82fb182c02780b301ce074c0ee802d1e4a1e343c58e2f1ce6117c23084b509623a8c7cb80091d422c3a09ec0e703b62fec75180d3004a01045f282b7177a3c9472b877281cb001c07381df03b60774072817d027a2fec5f28f250bd61e343c78e2f0726115c03d80010a12011c02581ab171e067c1c08bdd03723b645bf413d81ce2eac0ed81e1009e182c740807b0db61b641c98e2f1caa39cc3c78461092e12dc09e87730cab0adc06a44b38b4a182c2f58f810966115225bcb170b4a182c05980e703a601045f68bc30bd63e1c7c084b3892a3e4a24bc0e7175619b425c84ab1e4a202c24b80411185125e0ed81e10252033c06a8117059633e20bec0e71756076c0f08025005a00ac09e866d020a230a09ec1db03c204145e1412983b607840828b5e824b045c710410585960352072c0e5000e2eb402680e703b607843368ed30bd21c7415b839300f6009406a40e5800e039c5d581db03c22f2c5e9866d10162edc165804101a9001e07380050142011c376800700ca039436e8105168a009c03d83930f1e1712082c0e7000a001c03280e50dda1b740828235000a011c05080e700f61b643348f5705b6001402380e70c1a028403d86d90cd2091473986db07ea0fbc03282ed00c6036403881d303ba2fec5ca8b17088a3a0423085a50a5605f407e8125097e1ce45f64105800a011c0508b4f179e303c013888281cb1bb436e800717561914002806300ca1bb402380a101ce04a40728b4b17962e3c013807b0db219a47ab8ec305ae405c5ff40e581ce028400280470dda001c0328063175619140828129027a1e7c072413d8c160364073802700f63a0436d86d90cd239cc09e8b8b1d123d5a09ec60b08c2169422284bf1756191432e80e703a61b7c295813d1eae398c16b817d202e2c6439c8bf0827b19745d587fd1c8d04a65fb8b4f179e2e4c01386170eee01ec60986d9103e405a082cbab0c8a0014003806300ca1bb40738129027a04145fb8bcf17261ddc80b8c12820b1bb40038129000a011c05080e7092e039c3768007025204f45d58645000a018c032837f202e04145e58b8f1d862ffa082c005000e018c03280470142039c0828675179a2e443bb8c0a827b0014032804705ae03bc09e8bf7179612cc7ab413d800a011c050813d169e2f3c01386171f0504f60028047014204f433a88988967001402380a1092f1c741c9823500f504f65a68bcd004e420c7ab41298cee300c23f8bf4820b039c0728027020a04f45e78b930eee304a082c60508fe01ec36c83931ce61e3c753810517162e443d08b98820b1b7c5f840e5969e2cfc5a28b5708fe1dda003c6ed000e2fdc5b380e716962eac32a81050db219a476a8bcb04b62d2c5b38bfb0caa039c08283930f1e3c945f24007800e1bb400280470142039c072847f0c16125c094802700f63a0436c83931ce61e3c25b84b312d62db2259c06916b6197425944b7800a01a45d584b90966096c5ca44b38c16011c23085230dbe08f43fe8bab0c02002400c83f30afe12dc259828b04720d5435786850f323062357cdc30e5112de3fe8bab0d5e1e6a259ce4717c504a6305847f01ce074c5868b3b02521b6c36c8e2f1ce6117c23084b3096e12b411a8f971691125e11a83ef07ea0bac002847f008e02840738bab0b0215ec2ba857f00f61b64334849716c23b4c72c875116e218841bf449788fe001402380a101ce01ec36c866907de0fd417580e708fe3b54333881481cb001402380a101ce2d3c5b58027027a01ec36c866901ca2e4c0348bcf0303185c3bc40e596d62d3c00286ed00e205c4072806e82f70b5c1bf40e5827a1eac607862500ff391c5d540078dda001402380a101ce0fd41f781dd1d26060436e807b0db61b6472a8e73092e111403f82d705d60954034824b000e2efc5a78b6b1726083c7e182bd013e1b342e0895302f61182003c4450142001402380e7030201ec36c86eb1ce6182c23086e716be2d0c5c4809f01ca05ec0bf87db000d1b9e0508005008e17b4073880b0c16074c7de8675161a2cec4138b48892f2fdc3b68773177901fe002807f00e20a8c12980a1008e039c0c086ed0dba01ec36c8e73092e1b9c3aa880b1f7a19b45a946e786fe2eaa24bc0050142011c07381810dda1b7403d86db1caa2efc5a7849717d11b7609e8bf70cab122c5f2407f9d261bb407381dd00fe04f43b68b670caa26b209ec47f0dcd01fe07380a10dda060403f85810af601c47498005008e15d42bf807b0db239cc37b813d0dba1d5478846dd81420014023818100f61b6c72a86dd0cbe0bf43b98c0e8dbb3a4c00280470142077436e8fbd057a19545b5475596be3a6c5e146f7830226cc4e086f7057a0bf436e46ef89723a0203fce931756191433285c900fd1bb61f7800500ce0fd403682eb008e2eac08380e70a5e1bb45b68b6b16c23cec5b246ed82521b641c986690f1e17143be8f8b181d17165e78bd31e4a2f22297c49309122fa20bccb6917222d345e68129004e027c16c8178825304145a041078c8a188c33240e79756) (q (ReplayFast.packedGroup 6 0xfbc1c581dd03a62f245c58b610886127c04f87ad10be3ec444541d385c2074c5c6827f16b50c7e00280a101ce2eac14c8f470dc50b865ed8b6304ff127c3ef41d387de0fcc1cb836b10220e2c5b2849f111505e6023801917ea1f84035806702f101fe03f823500fe00ac0168bbb175603940ed81e1020905f6015802d03b607840be823480ff013c07280e71756076c0f084b300fe074c751811701aa040c15b82cb00f61b6473987550b862d9474d8bec83a701fc259804f08b6039400080e717560c7c17081d305d201ec36c8e7304fe1c6c2578e9b180d09fe02780e700f6076c0f0865504fd074e5d582e10166039c0ee80651d42040c255804f01ce01ec36c8e730db638bc0e98c07162a2f9c67c860f1f0e17dc7408461092a12d47c942e1851e0b8218fc04f07ea0fbc0ee82ed063e03f4081807b0db219a422f431f896e116c1748e810e3612bc18f8bcc85d30444174407f8002186403f450b8c3219141fa83ef1cde3d1c30c86451cda001225bc60f0c2e2f4a259cbab00021e9c02780e7014201ec36c86690bf212cc773845b102a422c7e244b3809e028403d86d90cd20014032845f975a3b4c5ce43218c1e0c8213fc6db0db23954739845f0b82183c7388bc281cb2eac000827f01c912ae5d6838389561a9a13fc61f0c85039613f80e51756000407387a700122f245e58473004a2f4c3f5860f16c20c8608486ee84ff03945d5800101ce09fc15c87a7047a009400487eb063e2d9c5b4871f16d90c7e026823d021201ec36c86691ce63b4c3d78f0917f50ae600480050bf20ae213fc009000a17e413f82b98c86174c32d80c709dd09fe13f8473090a2fd213fcbe508f22f9a09ec1bb1c9d04a62fb8f7a824b187432140e580123944000c52f0001001e1098041004500065d4800700e22eac072844b027a039400380010252049422d89108253001c0728001024a112c07381290fc200fc0208bed0cda09fc08181091c422d92094c00701ca04a4000812501ce2f2418f804d16ca042403d908b064104960738009008e01b40338ea3020601ec5e48faf16c90006072800701ce2eac1fa81db07de078400081250012011c03382eb020e3a8c06a8103056e0b2c03d85c310e60c82092c001025203940038bab057204945e6804d070504961fa83ef020e049417543838c1a039c5d583f507de041c84282ea857300042f58129000e039c18f908b05720124190833b821201ea190c6d9072619a43c78f570b890ae65b082b9009a1e1218fc07101b2388415c8103022e181c3368bcd009a1ef2000c12901ca112c003806d0fc200fc000810302120c7c7108b58863f3c6c03680e702120ae4303866d0a1e3b6a174c10916d1000600380e508961f84020803f0c5617ac0738bab063e00047928e471709000607380010db638bc3a240018376000215cc5810af615d42bf8e59024a301a094c0e5000e039c1748129001200fc02084b3022219d419d850b04fe17ac18f8f251d4e2f0c5c28609057230645f1838304c20b5c3a2874b0e9e1c9437086d30642000411284310356394a18fc00903ba1e343c78e2f1caa0e4c22b807b0002012c0d5831f16e6280c447431f8d0a1e0a13fc1dd17762df42f68bed0c0e18d43c6878f1caa0e4c13f8001063e2f6c0d58a0317190cee33a8111008200fc22580e7175619dc5dd8b7d16ca17b4024807b0db60e4c72a878f044a18d419d86090c0e2fbc5f884b717d919de33a8111008200fc25f844b00e2039c5d581db0d5e048c06982b70d6a1b6c1c98e550f1e1dcc7928ea716ee18242f986768d6b01ec0248b5c8d5f07743a78e2f0dc21e3403d80011d4e012402581ab0c122d6c5b883891d8d1a160a182248cef2f0c5e38bc5096f191433d85ff1d2112ce0888007025200fc17480e7096601ec000804d141512ce0038129008200fc00782e901ca039c1c9878f096612dc1c9878f0db638bc22580e717562f242e28b790cea191431185f31d4e2f5430485ff17ae19ec2f244b781ce0e4c3c78fb689672eec5db85eb0cea183431a412981ca112c3f082e9000e039c0ed81e101aa3a8c15b810302521dcc389839300f612c60268b9c82533a8c0818bab03c2076c06a82cb08961f840738bb7009a01ec36c86690efa04a47ab42e981ca112c0038071175604f6012802d005600a43f0813c825304a416b87d6827b2eec5be860105c20b2c11d8353054903960038bab01ca04f4012802d0056076c0f0817d81aa0b2c5dd413d83b607840be813d0206033a09ec2e902fa12c4073804f00f61b6c72a8e2f175602cc0ed81e101aa0adc1658773027a2eea258c0e71756076c0f08bf51d46045c06a8b67056e0b2c0248bbd00f61c3c3b942e982fa039c08882e90db61fe2174c1110166039c5d5858103b615ec2ba857f03c238bc72a8ba101aa0adc1658773027a3c420becbab0c8a05f4020803f0012039c15b80c705d239543b98b9a85d30ba40ef81dd0db61d4c03d807d021206ac5d2860b08c2148c71081a116b206b45ad42e983c20774027804d00922f2c5b382e901ed05f6020803f0166039c0ed81dd01a6040c0be86db00f60004027804d009606ac5f28b7f177a2f2c5c785eb0572280c5ee417d81ce2eac72a817d16fa2eec2f682250cb60cec2ff8bee82fb38bc5d5813d16fe17cc5fe85ff0cb5) (ReplayFast.packedGroup 6 0x3cb2405c40900ba0244117880a90a701740d2484780720b32415c00d034920a602f8080904f10946ee481f80be3d4a40ac0cb059920460048258901b0f6c68f480b80760d6a403c807076e0e8c4eb480791ae0e8446047fd8dba2bd23fcc22905a11fd636e8af68fc3137457246e98fc21e0c36386e90dd91fce77282b88fc31f841e786a68fc31f843f5c6c71a3d1f8e18d8b088fc30e9454d47df82b20d6a3edc3fb05711f5e02d806303951ef620d86ee8f5f0abc1fb42d583120b523d6c05b01291eae0c190048f4f10840ff47a183be0ca46fa477981ea1de2391cde9014a1c8a3cfc3bb074a235a1dcc3b9077623023cdc19b02dd1e0e182831b14cd1df61f883e706b91de607980228eef0524011476d8ebe1b74556475585da1d5417842699a7a33e41348d068ed7106c20b89808e9710643a5475580ca02023a8c1f31baa00fc34f474b882e291239cc32b07ed1ca64a182b915c11c9e1fb8e07055e1792373c4090dcd1c8e0b78de900c603ea390c01b03491c6e18a8305138d1c3e02f82588def0aac20480011bf20b32377c0dd0b5207fa376c31b061e28da375c22f05a11ba65da82e28dcf0b3c371c34507ed1b7e204830506361a9c53382290d5d117e2cd845e8dbb131c25446d389fa145a35bc42b07ed142e205850a8d6b102411482e906c51abe15582ce8d4f0c544fd4201883e0802342c2791f8509fe238827e827b122409e453584da14d233bc04d102119560ed905a8c9701343934643806e3d7a305c60b1f0118ee2418e228c1f120c73f460981de40f2303c3fd0c9517ce2048ff88bbb00dc7ae4035806a3d822e2c1331e7d07660288f388257076409544ad87fe12b22e1c0610fc5170601b8f868b0301647e2454189123b8a297c0350be50f8602e83e08a17166c7f244e784de3b5225cc4270f5112de3548d96869b10140f8423b8c0208ea11ac34d046912d6203901e8967167481d44b1884e411a257c58909b216ca256c59120bd12ae2c884331bfe417a23bc1f320ae034222fcdd503e6029471d416182c207d21f9c2491d690ae62c882b886ff10a4629431f892a16342b642f5831610ac1c542e987e20f9411482ce85c30bb417880a51fd90ae605b81e884770104165823a84ff00b42f5860b04fe01f436d86d91c5e39cc22b85470fe509fe305802d0bd6157c2a98f3508ad08d60978fa683a701347ab417d9c5e39547994179806e17dc22b411f80ba04b40e081a4800f077c0f08006820b17ac243878480ff0f4414f404780b60bd2000c1050002018442a880c802305cc5c3400180022c840238855002201fc08f8ba5174e05e4256872116b905e60ef81e1105220ac011411f89ce2fd42388be680ff004402380e707ea0fbc0ee805f00b60bac08f8bf516ce042c273807e823f016c5ae80e7008e00441f7805f07ea016c175885503b607840ee811f0ed601fc04280cf0141047e238847717cd01fe3b5808500f3217443e401190aa011c00883f507de047c03c800500be016c175807f00b62d7203fc05f066e2e747b682d9010a21f2023c0111751006630b80590cd21fd2008cbab0bf23b9c5d585f91cd6039c1fa83ef05da01fc082805b21160064008817901420fd41f4886b10ca0a6c166401181420fa41f782b70c7e021414e8010803301fc004810503b6078400c82b702f2033200cc07f0012011c082811f00b600640bcc0850c7d006607381791756076c0f080cd059600620bcc5810af615d42bf8bd317da301c5fd8f7f1cb1006684583f507de0bb400c817902fa039438686691da61ebc0858b6082fb2f9c0858b6482f333e40858b5e823f046c751410580022c82072c0370bee39c203fc0e700022eac00280e500720ae403f40e5975617e4374863680ff2cac5968b3316522c94236871e8033077407e8881095e1c6c25c8bf480030064000854080f3040c75180a080e30b6c40b4001975604940004019975600042fc8eef17560004072801902fa01fc0738be500e20014050804700f61b64334827f0af601fc2ba85810afe2eac00080e500322f940388b4b02fa02840738005008e01ec36d8e5500f23c4436c86690bf2142c5fd8ed30c762f2a038c0e71756076c0f08ea3022e03540818b67059601240388bbc803301fc00c8ba480e3076c0f0811e8033006407280e708961f8408280711c42040c2588ba108961f840f081df0046084c0e9802d00f61b643348ed31f6a05e20e9c1d3179101c622580e50fc201c4026804916c101c61f7844b01ca1f841fa82eb03c2077c08280230426177400c80010c3a039c332807083a7076c0f0811f176d041600c80011756112c07287e101ce0fd40ed83ef03c2011c03382eb03a6041403841d38c3a0dfa038c2e902f201c45f387af005a420a0bcc1db03c22f0c5f6811f8caa170a038c1db03c219bc32a85e9176e170c5e4401980fe03945d5800100e2039c1fa83ef000a028400c8179046a1f8403381d305d6047c7498f15211621ec4408723167508d607380e500fe00140508179008e2eac00080711696009c03d86d90cd208d413fc06517963b4c3d38bfa846b02841fa83ef16ce047c2858bfb095e0bc47a641d381ce039403f8005014205e40238019000201c41fa83ef0fc201ac03382eb023e08d403d86db063e074c5a28b3f167620445a341d387e6))) (q (q (ReplayFast.packedGroup 6 0x1cbe2ac88968e43004c39041f98842075c0fc4373883626a216fc689101507e66f1872f0e6a07e416f837286ef0fdc1bb82ea941707c43494a038b3607ca4a6c063034103de07b86e6902b08ac40a41538196054c0f64387870e25323c1c00b0f052776005800901f103de00d801501ed272619983f6929b04cc340c68106651c1e20f870690e30ff42c78fd483ab07540eb89028f3706144a6462f8b5e1e6a010cb09004227ec317863f1a9505862cd840f019605823f1c1f51f460b3233fc61919e9008613187e3004117fe02182cc85eb387c82b84770d3e414a11ac41f153500864ee8abf05ea404c25984130b3a01cc08186d10cae25cc4e485ff03b610941558e0700420fdc33f82350bca07d4126823b1c360bac30c887093bb0bd44ee8abe93bf40b482b816a93bb104c7a549b185160b323f9c7f30ddd008601088c388220fda405c3fd111e23723fac01d002e03da3afc01b002a03ea1bac39d06e91bfe1fe813f1186181a17ac2f50c431f8c55f42f593921b444fd80731506253c1fe82f50c422bb415c880b0df10cf6341850306650bd64e486d113f6100c21280731506253c1fe82ab03ba0bd481583f7136223f4191813f15da164405b82b90dfe1bf43af872d067a086c357864f0fe921c616688710545178612484291c3500862f080210665260600d800d019d1886201898085eb100c0ee842505560fdc7038249078a0dfc17a832d1c3603cc07a862120e6391c011822b0d5d272653483091611270e211900e8ec71d8c25e49bf875e1ca430349bd8426085415044bd892a131c25e496b92d629a2447c145111d26ee2138e0a936b0cb41c749b3884e26be201843c8da326bc51c4445888a1b424d8c39f153526be1898b089303109480746dd8b221b724b9c423078a10e24b5c85d16110cfe343833e8d4f10ac35349578cf6413434c46d180b21b442c04953876210ca4a6c32d07e50bd612484271bc108c6825818b04620bd24a1c2cd121f18044874385870a0baa495c32d07ed246e02089118bfa08e2487c03d04710cfe10d833e91db17f416848dd87fa163c0a281e691af105c21948c38dfa1cb419e470782fe169c1ba870703f9223e71283408ffb0b4c16786ed80823dda139c695160901ce13980730dd909ce039827307961ff2415c7df10560342445c00902cd220e17882ed00ca3a823efc01300120342116c22d0fbd220620686910b321b0a3cfc8810f3e2a22440cabf074623f243fce411ba909ce139887788023a7a376c6ed14360c4c55e4875842e0854176487180b63a82405cde3153626a44058af6877b0ef417748678332065401148478f2201a4175480b883e1bba403c03f00820d823fec7fd13720c4c4fc47fd86160c6451b479185e20bac31280808f07002407d476d953627ec11f8a6887730ee425946e98a06160a35bc3270d6d06760ce88748dcf018c0cf46b5884e37a2353c5af033a083220ec41d153509ce13982fb14d10ef6314869884e701cc51c425d884e3822118c25d071d039e1398c3b1a0609d468b4073846201cc1de84b280e708c41dc840900e608a435386af0d7208c40ed82e301ce2afc374879f1a3d1a9e3c186e6877b039c36343b986ae40b2118c94f01ce1b7c35a86a70c9e01cc20482ab04520b3405983b9077a08c437f875f06362bac2c887fc8d6b1e0c1dcc6a70c9e039c1de8aa50b2202dc35a880b07721b7e3638e608d6b1db437f46a7820601cc36f822908121ad435387f88dbf039c36f892b0636253236fc8470dbe193c00082e30d721a4407383bd100e1e7c68f83491bea10543c848478d220ef40738783100f23742af8ab28dbf102403982290d5e1b7a3c8c3fb04621ca66ff84328dbf1b7c0738a4b06122af2353c03f1d510ee646e86a7125502462c7809084630fec1dc858f0e5101ce11883bd00e6039c3c8864f00023d0a3c8c23105560ef403980e7068a10a41ed47558b3a40b41ab86c28d4f050455943b987f61ca40f382b9028223b21d4c8070752276a141c58f07f602460a081e680e7039c081823100e60ef404886a705c62e7c59082830772276a353c103046201cc1de809101ce1a9c4ed88dd10ce2a22048c2ab01221c6e02d805f05d51b9e0738abe80e708c41f5842d08520ef435380e70206276c46e8a8900e6262a1dec0e70dd22afa118c0e704610d2e1f8834b059d0b1e1dc89db077a2372118c71b13b60c0452540e78812039c1e58437079610241f583ed1ffa026a073c9fb0eaa21dc21282ab068a195c32c864f077e039c6fa82c7065608c473b8e6919e908c63aa8877084a0aac1a2864f01ce1bdc1df83cd02060bb42df823100ca21c43c8434588121b9c167857506aa1b0a163c409068a0b1a3aac50710ed08c6155861f04621d52117c409045e211a118c4091cee3d1c11882ce87530ea41de88d68d7b102434786590d7921f60098258901702dc0f2407380e605cc1d38cdd101630ea43dc579018602c243bc9fb060229a23c8c79100e623f23c8cc431bea09ec1a28c36812310244388791012121d6193838a858f0b1c1fb487382de018c6f4487180720242437c05d033d21b61f882cc90d700e4049425d8c52019412e486780e60e9c61d485f80b6025400580f684e7217c13982711885217e68482891871217632f8af690b31cbc37c485580b6) (ReplayFast.packedGroup 6 0x236046822b053d227e3488f7089bf138426f889e85e30bc43cc82ea96b32f043c849d196b627445ac8c629783004c00480ce977f109c22e4bbd82fe0e7c34a841f1be11dbe3b781fc9667004c0048b3297770c9c1e1835e977334743548d16976f10b40788204975710b45d54b338b5a0b540768206897310142cb8c331baa2ccc5d484b896970aac5a54bb1855638dc5a5c2eb1c0a2d2c1664bad9bc637425d5c5ad0f52112c0b747299bc61102048c7290121115e1368ed2806300c422b4ba9814a00fc2254ba59bd22e861f181f2973f16542d684131baa30cc82b87a902de0294225433b80a23b4a024c04906752e6e03384668d3f16ac7664647822e1a7a054c64701521132225c44b1bd518be225862e8e4f112c393477788961dda433c44b10cd0b5622582d48ef3112c3bc445f8896117a170c44b05c11e6622587988337112c0cd4b99889638e25cbc44b20a12e562258e3a9727112c8054b91889630225c7c44b1d21179622585e48047112c0114b8d9c9a174c2264b8b968219025b1c1190f59283601e8b6293ff27fc61f846f187927fe244847d1a41259e4ff8a0d01c6259a1c7cf4f071e09620bec12d038200ec0be49f39f8e14ea4f7c61f052a20a2133c04d04cd27b633885ef006e0afc83848bf95e6299432f8b06888b111452948bd807601740e0809283cb13ec28b41418282079245bc44b05a60b3c0528e3c86b70fc41f3835a8ab3112c0628e788a9b337461d81ad199506ce0d988bb076222da0d9c3b50776273a0a1c143036515162a2855913de15344f645598ab215244f94545917a23042a288be9697112c3008798800f112c003800495bb00347624ac595ba2d2c5624acb89a6130c5a58aca906307441bc81ca84130ec4104444b889620c25c4c3fb11ad2e16078904a970710b47e64b7f8b5e2d5a5bdc4251c351e96201902a84ef1e9413b827b04ca35aa5bcc4051ded28965128cf884bf100c12f4b77878e141a5b9c40313752d5e0788b56913300043388ba884bf173c12f85069127226426c8892841308242194b71898616ca5b4cff316d112a626284a896db11446914b6b8796026a5b4c65b20252d9e2398c428e0f0c941cf86950e0d2d962cc851885d30ba42f94b63853608e25aac5ab0a75175e2138fa88b9f109473d444b889611ec5aa85d70b9e18dc692444b96aa112c6904b5588de121c2258b551a652cde2f88b3696c30afc0724b5f885a411a5aec56f1ba92d6e23e84930912366a5acc46f08f6319a5abc42d1bd12d562eb85cf0c6d2746240846f18dd242619384092019129e05b84a686fb0df479846498c8a192417849078b92174c32d4143828604fc48441b393a2241c0a088b680bf017c78b404b809606ca5a9c6691ce63cf412241b3805606cc13e807c96a307144294b178d222c5a24fc49f00a51f062f787c0969f2d3c66f85291a712d3e293852519c514462888ccd0a1a334a288c5110a1e34aa5a6cd410d5634525a5c4d9099a2b0a594c5f116512b7626984df09922b7223ac4751a7a11ec6984475891a11d46994b498b2616e25a3c407086d2c762ca8b1c96530afc13b8e708bd3013413685e884eb09d430681110cea2ca25a2c26d021a01347c147c180621f025a1c3670a46047a014c04f005206e403e4b4180863e32222cacd0cbe2b6204fc09f04220b641358444967f17ac2458eea965318d47908b28967b1c8c08745e98cd617a259dce83164d2ce630e82a48f83129422a46278c4e0d92274c49d0bde1f0427447438c2e09940ec874301c92c762038b1c966f0afc7384b358c321894151438587e20e1246bc3a511ad2cce2d6842702dd2cc601685ef08ad1bb61aa86ec965b2cb463a84891b452cb6237847d18d92cae02d8092804f009c1368f2284cf00ac1334b29809a09b403d4b278c2e3a5a591c3391b55089e01b822691f71014501489991f6226444fc4d3113d23ee27084db158923d647a88fb0aaa23a2449c4df09ca224a445c015111518be213862e963b1b1435f41f58b2e07d258dc5931bcd2c6677281fc88bb101c22e4b17864e0f0c7f74b1588063bda589c61d08c9254e1fc895296230ff40f3427f809e09fa307c26f0c1d1e6e1e4879a8f57052c3d54b0f87ea000432783e905a52c360158cf8814701640514b0b8b2a408243ac0371f290b8643a82e095cb10247fe4aa587f62a92570c419082e291a556c01300120352552c72903d1284e0a48a12953f168c2cf89a694bf106c73a47a781b61e9a522c42f07ed0336009800901991cbe2b2856111d5158e2b1872e8217042c61081111955290e69e82871881290620686c2947b0bec50e4a37860a0c3c5044a298262059a512c26504f23152511c213144521362ce86c2815702ac1fb415189fe054235bc1dd0d6d12ae1ff84aa8e5f1cbc4264a23842e0b3a2b1c5630aaa213a50fc8a109a6226a403c8070d3d286e32780009427140c509492f8ac224ba49ac59d0ea1161e2c585890b0e24d21a5c409069506a619481a882a30ca40a84a1386523dba085c10902163102393c4090e4d1dde01f877686c700ec1b146e380c200f404a434f869e1b8a087c10f191a0434620410f821e044460f4a1187e20f9c1b14a0f8baa113a44bc0610245202e16e82d91a151c0e2d9870303fd0346052803901a11cd62b08557153d)) (q (ReplayFast.packedGroup 6 0x34e405e8fb51a9d02f60828cb100f6311c13286110cde02f424f8c91007204547ac836d1a9102f60298d3900f6311c0308483017903460828cb1006e01ec62380531a7209947c28df71a92353c06887731caa1e342438f2481a30adc15e80d1192104160298d3900f6311c03080511bee353c72881051a9102f67288d4880fb37dc6a7407b80f63524696802b00a634e403e80a280f734b42fb804d00a634e4306848b13da01ec3c28d4d05ae041c6a740a59f0a34e2051cf85196101f616c826500fa2cdc6a6807b0146352203dc04d04ca183424581d30cd201ea051c053024a34e203ec71307261224024405380a611bc69640539a5a014c03e8c470a563504122845b04ca08f40be8d1d053a071404c407d80a6185c02c802b0146350403e8c9100fe04345a285f10cc60b5c6a687ef1a9d028e01580530c2e0164132871f0222353c13386190db61b6472a8669166e090c0bd8d4c80fb00ac1328d2d0bee01f436c870d009239c465882b70c8d01f630b80590cd23b4c1218e891a9d014e02c8d490bda028c0298c47005609d403f807d1a81014e6a485ed01461fc430b8265175e2ecc2958d41014a1e5405e870d0e2619a4739874d09ce376459385a51a5a014c0bc84a309362d6c27b86d48147028c6a440a59a9201f4051c4711a5901f664885ed0c2e01641328baf17660894623802b00f619a40c081d319620b5c08b80a501f6018c6718b53014601f203dc02b0bda1b64386878b00f639c41898634844b17b430b82650a5a1c343a3878b0c6a19c46a68d571a5a00dc0bc82250d121ae46a9452d8cd23be42738cb08a57099470a8cb10a56324401c8ef9022a1c3443a8d2c8a57099424f8d2c848b046c08c8c9119620af43a18d2c82fb199430b805902fa1c643a9824516862c9a1b6c2651e3a08f402e809501260a740e086651a3908f669c8265047a0a741b5c53f169e278211ecce30bee099411e8baf176634741c887751d160dac38c8b3b111238bc72a852b0a5a05e42e08b6106da131c5e446659ec63352331c2671d1e0a0a323c647022e415c069428d84c60a341658d0d1d960cec65846398d6634722f1c4131099177e1e3869a8bb3081c102856f1741174601684890e9106960068009034902f613d80bc8a6b077c5c98b0e88af10a482e842905560bac12a841108ae2e4c0ef892a88af104421482ab161e0cbc5d8440d87f61cf439f8de30df637440d881e6870b2b2c56241418b1e05021bbc3eb0709009e02680268507013422b4277978e2e7a116c40d162d017e148805e844f17dc11342198bfa2832051c2650145085e214837683c7101c58540ff881e1f8a06ac721105501fe017868480ef0f3c1164071899e13944f4401d8e521dfa00cc4110ff6085c10c88c3002f035400787b1002e1fa42158019050600740f1841507c6085c109807f059a02cc03b807080331f1c3d887e9001e3fcc03f40178f62003c1f180d500320a0c00b8429003a177c2e8883504ee1f1c2ce8ff301fe1ed432d86c70eaa1b0a13bc41507c6085c109801f095602cc16687fe803b09dc3df40178bbe17643308215002e0074080881706e3202c4164283801e208a13bc3970f6903fe3f283110fa901de18387c5003e20ca038c01f1011006610a8d0f0f62177c2ec80190fd2198c0388d508033003c06a82770f6a0e5c10a8d0f07c6208420a85df0bb2085c00b8213003a0064332807f0202354416680ff05b620240598805003f16445524019801e035413b87b5072e085468780191042176400b801f0bc610a434c83d7033e355c7308ce506e20a0c40d40198fa21ec406a81ab0bbe176410a80170426343c6808277011e0a8c624804d005601dc29a86d91aa200647288d3a84ef177c2ec85d10fca18e46a5866d0cc2354206ac213042a098c5e88cf4801f17642e88215042603543dd82630c72003c21a82768f77003c06a84350fce1ed62ec85d10c6e26f2007cbcd001d0356203843d01aa210c7f385df0bb2198c2118215102e207411f8d7f0cbe20e206acfe70bbe176433184230f7608546878d5105b6005c00f87cd10061f647e7819f01aa1ed2410c7b10bbe17445b447c389aa2db23d8c7d10f611d563aa87c307ad1fd636390128fa3208441187d1001e10945e647d18f761f443dd88170bbe176433181030fea085406d882d99460b6c65748218636210a3eec35707ad1f0e2e885e3205e282a3dfc3a50fb9113e2278fbe8f7707745e540ff8f8a1efc3dd80ff0f8514f60e2853c90270fec2c881e6833b10ac0ce41e58b2607923fdca1b14451f3e10a821700fe41f417647b79692164c7ec42c19786323c16082bf191510ce15e864281230fec04842838f9e1f1c1fd84330e7e1bec3db828310791f3e20d84170f9d1fb609d8b1a8fd3085410b842d179d0bde2ce81ee80ff01fc3f488050622204a03fc07f0fda0c1c3fd407f85f20bf4410400f801e10943ff881705ee0bec3f387b100fe1edc2b3882c80ff023c03f47a78b461e9a06ac17319c9003e5e3800f003a005c10b8219080e0fdc06a800497a317642e88638979f03c4175407f842a084c03f4bcd842e08642018a2314360fda5e5c427080e381a5e4c58d092a3e424dfc3fd137d2f1e0ed82170432104c1fb4bc58b4616a457b4bc385820af467e4375864a0dd25adc4c51fe1) (ReplayFast.packedGroup 6 0xa6e2d784fb0b36076c1038ba51e5202720b1c4fb0b361a440b1851e852316bc2eb84271c3e40b4094816e829b140c0cb814d1abd0a3e0c2818f020908163d5828901560812146c5d9051303b40748022850f10b4052820484270a14215859b040a37a40ca8579020a084c03d428581da411203dc07b1de5012e213804b1e6d06be420882f035e153c41f41af835e2094140c5ab0b2a1b142dd41af835e20da13ec5ab1d9d09ee313853a8223103c24c80c31baa032c08841af835e211213ac061012506be0d7831b06221ecc7be8800835f06bc13d87c90fa609dc216827484f71f4c13e87b31fa609d61838818835f20dc3e4844304ea2e8c2c883fb0836075c22484470dea1cdc13d87410df205c43fb81e7072e04ec0d781cd0f7109f626e827c84ff1a6c01a427d8886111c3ed8591094d09ee0eb8449088e15b438581fc84eb16a441d42718276072a133c2c5069d0916052820c8487159446c42418c0e21641ba423f8826167417a423d874a0eac1cf88d0844b344468b84711a2508562ca86c2842704147a080b082f3016423786131dae05e2108c5b30b46080e2ab89a283a7062c82581c901d203b403f41b9882624d20cdc5290a4a33a20c0c02302ca05ac0618a0282fb11146a8417b81e20bba095cce90a4a33aa028c2d900a20902007c00f0a6904a60078ba8824b003c5994111801e2eaa086c00f0971041e00788b6820b003c2ac40fb801e112a07bc00f0c5d0386007877681a3003c43340ab801e0b52052c00f0ef1028e007845e813b003c0cd407f801e2e6203ec00f172d01ee0078b9480c7003c5c9405f801e1792011c00f0045014e02a8ee0809b3bc435f404b8ade05ba024c27918b500661368c4e802f046c151400f801e006400b87ce806b1a540134031847e35f2014c42d1185009e0138d491a5a121c014402d96ba05ba014c0271a9218e401a8d39009a34b40138d4900be353401489ed19fd00a601a8d39009a34b40138d490bd6012c0148c4700a6354c0188e2f00be35343e08c9100c618d43c78393167e14240168355209a0122031c0271a92098c14482811a3a1bb467f405f814a014e0148c471a5a00c4717854080930d940248cb0809b009c6a4860d01a1012e0138d491aae1ab46a986b90ce2353201ac0271a9234b40148c47050e09fa018c78d0db634b40148c47005a009c6a482871e4a01246a78cb11f6a09fc69c4029804e35240148d0d00620a4431c4031806a012c0138d4900620dac7b586388097009c6a4804b04f633fa025c263006200a468680271a9200f41428d1d087e3dac02f8b4f0a3a144429f8ace806b009c6a48d2d007200ec01e8c9119aa33fc287843280630344014c0271a9209bc0298cff1a5a009c6a485eb0052353430080351a721fc46a78645009632c40188c910596196a018c5eb09ce0164306871d0eae118438c8e2f0a8e00c2025c0271a92014c67f80351a72012c6a0803d16c60a5c31c404b804e35243068d2d0bd6182c33a878b0c7614b4648403580a633fc01e80271a921834696804b19623ed401a8d4f009a2d8c3368c910c763502025cd2d004e35242f580510f0a01f201ac06100a633fc0148d4d007a009c6a4860d1a5a17ac7da8d4f0f0a19b479280550f1a1e2c6718e2f0cd20a34648863b1a82046401a807b012500a60298cff0426009c6a4860d1a5a17ac01486350f1a1e2c71786690f8232440258d39009a0a5c68e84e706a232c46718ba90e8a3352026c0271a9234b437185c3022a35043078cb0809734b40138d490c1a17ac01486350f1a38bc3e08c910a5a1e2a014c0270ce23522013c63f004e311c014810d1a19009e0148d0d1a5a013468e802708e634e40298cff0bfa18f2013c04d1a3a00a46868027009633fc2fe8299050639dc6a7402780523434083871d07261c6471780291a1a013468e8d2d1f1e0a6466a852f1aa61bb40138c90809b00a46868d2d005a018c026871d0726192a031c4891a5901360148d0d1a5a00b402680630e9d01360268d3900fe3e24671407f809a34e40148d0d1a5a00b47c28677196101360148d0d1a5a00b4026875900c71b84325404f80c602ac07b404d805234341388e6306d2160416b8775009633fc5938dd9009a35343f782831a9d01360268d2d005a08442f78b3108aa013c36d864a809f169467182131a5a110c5d78bb308a600d466a804f00861b3404e80e1089632c2027c4f902560c7a025c0fb005334b431f8295188e12240148cd51a5a18fc1478cff0bee0a54623802d052634741318215014634e4027807f1922012c36d8e55165203940928d4d056e35040888f150706353a025cd2d005a01240258104824b34b431f828f19fe17dc14a8c47014634e4027807f192200b41498d1d04c62ca40728d4d056e3c543238d4f064232c2051cd2d0c7e0a54623802d052634741478cff04c6028c36d8e55165217d46a680a5824a354a051cd2d0c7e0a54623802d04c6012405140299a5a18fc14a8c47005a0a4c68e828f19fe098c0dc81290e260e4c15d8cb1014a11cc014412984fa04a2088cd410222311a092c6b91aad043614d810780a633fa082cce3175232c207dc0531a1903467688d0c815703ec10180aa817b2cdc15f86a280f7070466a40539a5a01ec62381051962014c6a0811901a1014e0828cb100a6))))) (q (q (q (ReplayFast.packedGroup 6 0x42a2aac001014213d6327880e827b16c427a8893027913b606f895889c30d3c16644cf89f62d9221ac5f911d9099e5d3826504de33e469e85fd04ce08e207bc3f102722e42038c5b109da128c03880fd084e16bc07b8435167909ae21384b1209e0f6421b40718b6213b403840998b9a385a038c4a301ee155404c84031dee1c3c13584cf09c201c41808a4e84d732246558d0705b2272c135826504de345467c8d3d079a246a106c6a71022083221ac85f0962026207bc4a301ee100c21b842701fa16c426d84ed086915562d884df89da042a21ac613195502c615680b087071ae42ac42c980ba01847fa42c59da22ce4087c2a509be0a7a084c109194d03de2d884ed094610d41e880f70f0603f42d788730e46024c08741618912177207bc0f709460f4431c40f7894610d41e583c507a2076c2518403056e16c427a88930aaa14242cd81611d5637540f98181018603dc1c1868111860b2416286c319f23c3c691861b0c8634f21c1c0fd021622f41c145558aca15522f2ce270bca0b3a309c64b01b6184a325c99d01be25ea09ecd23199e04f462046478456396a322c2ab0806400c71341a7834e30ac0de8c3a8c7b175c251463b83be1c522aac5b10aaa0c2447a42619c62098429f4639821632245e0886a8aab232c2aa88c88c6b109420185bf0b9e18d47098e111d0a2e3a31ac42505561e442df8015093d18061698601059918be19e83f68c4f008c22180b08c27037452d45f78926121c63244a3894617da308c0e30a89007600e8dd68c1f166444f4227856e34041138d2e8c1b3b1c06b460b8ac2226a2fbc5b10d8e17c62d884f1143e350a035c4fb0a7201ac76745ef8b6213b426d8d428bdb0c6c1828a6a89bb15844c944a38b6213cc25184dc84f706342d7827b1d79137e2fe863680530aac01444a3899e137c25145eb885211fa2f2c0411d4911fe1eb823d1a3d11c623f85e508e22d9a2f2cd33091630fa23fcd211a4a11fc61e45d983be1ba22e3c6930cfa14e22e0c3d7047a1faa2b6c41b12a5156616982d100862e422a2c5a30e05150630182a2830f06440c3852c8a6b08f41eb8d1487773e742f1423d877608f429a43bb847a0eec1d888ce8a6b234c1da8a6c8a5f1df4166452d8886387a295c3330baa020227cc5711ee5139e5c880b0848b10b412244db89c2133c251c4db1585126e2b980b088c30aac23042f780760bda23bc01b0a063efa230c40f10290bce2ab8ae2810f0f3c114808705e5112e3c386cb12a50dd60c883748887030c27c44418aae2aa2104c3f9041216ca21ec32d118510ce18d89aa87730c14466423b8b5e10b46f4816f032e02920a9cb77204610940a982ab03b640b470f88c3028e08ea1c1c0610a7d0dd60c3802286db197c478436180ce008a024c0491ab906e61bc851f1fee0d842d8837911560db427881b886c30de428f8ff70a3e22ac1ba836086f3147c3628b050a3e0de41b084072056128c4554379893622aa1b0c56511f10d6e1ad8ffb06c10b861148dfd05a21ae43be402d85c2147c01688ab080e126c815846085c3147c0168b790a3e00b482b902d028e1674715889503b6101c455849b084a0aac1fb823b85c203567098fc0805b147c016823b080e3f7451a8b0705fa2992016c23b11561184455802d0a3e1b141b480d48477147c2038379047610f404d842307720f6211dc3790a3e415c816802d03b6101c45586c506da0a1c2128507055608ec6ed821706fa0fdc176812f03021c6c03384f11c222d0473b89d1144a27821bcc51f005a22ac1b4823b1fee110a11dc6c501ab0db406a8432837322ac22080fd1985035654f80d50efe378c4d388f90d9e2a6206ac4e70b6502e681c823b0bc500b628f80d5115604342ce8f3706da00b471581b90fbe13c405c8edf0d3639745a6436d86da1f8458140d5805a167428f84271c56076c20381b908ee3b7c05380d507ee0de421b402d8b3a147c2138f37021a076c45584f1089600b415585070a560d1c1c1444b88962c1a295c59d084e3cdc08681db0a56112c15585070632151446183cb025e277a295c8f71605147e5838abb063622aa13bc42d04ed02d605a8c9289f3032c01144e78b122ba226ec6c71a85017e32c865700bd12e632f8b5a894f10a480c44a3960e0c644fb449f9c260cca24dca6506122c1a230c461136e0c4c4fa446186320c2c519437596e60a1e1ba89c50632298a016c42d0556103c0a9802d050e0294055887b1bd100b60c181470059117e1fe81e888b72f047504153881e054a05cc4051bda02e482544558ac22942220c44112ea037c4cc40b98ade1d4205ac0b5017202dc48940b5944e02d449b44538b461b5c3d3444b95b6199c45f8d3e882f105c54c44498836269a088c597022106be0d785c687e70f144b983e507e5111e212840305563bec2834443934e03f433388bf195e110606d80dd14ad10ce54b869b075709cc0134383880a166c75581611baa0604052901d0b9d0dd618089f686db139426d8ae686d716845794259a04e09640348ede825340b40948e1e86d3108c1e28fb286a316a432f80e308821c245ad41af835e15844174321969616fa18fc3bf10ed05fe1fd817f0b4e1dba17ac13f076a37ea106c5af013a083216ac3f911ad08162fd85f90bc507c60f8903507ca0f8c06280bf0409) (q (ReplayFast.packedGroup 6 0x1904113c3dd07660f6a10cc2290bc20f5c3204151802e104415585950d8638141678789018222640a887fd0dda0ecc78788eb004e086431886ab1a2d086645d88b9074a2ee20a8c60304521a4c7ce8e130cf611342f08e6511d60f5c2da84d51b21005e7e982c30b92005c31f861f0c32386430e85e105de1a7c0d180ef00ae018c08b811502a214d44ff84c511c5015e13182ab082238141668dfd0d72086414c823d00ae346c68885d11875005e16185c91fa60aac2088595044e1ae40f2851d0a2e15dc27f837f0b72005c5c582cd00c6045c08d825700de115c0d14017855609342f582cb002d17ae1668dfd1d650dfe5cd85a0844f0aac208859511021b0c70287fd044e16e444c8ec10c1215dc23380630a3211d421e812d11ce1a6c5a742c38822165416186c30f1210442ca82c30d861a2c44082ab0ffa381411388991d821824233869700c611d4013843d11aa1a5447342278b2a089a161c6b90da6017a113c2ab082222043618e050ffa045c1bf83d7047a34643388d16809b0b0c7be83b91efa1654113804c8b7b236c18d884e887b0aac214843c85870b0c23fc6671aa20db61b688cc8587165402682c3044f0b5c2de8d510cda352c31f861f0c3a098c2f08d0f1a76160423f8719066a08a472a82268b7b18642778d4b0cea350a161cfd30b2a01341558bb508221afc2de85bb0aee16ac161904d0766068c34d8ce5004e14a4479855b11cd0b0e1558bb508221afc730851908fe10a422b88c3022e17fc161404d85562ed420886c10cae1afc02f807d0bd601322f2c4891b5d16863118ed105dd167e7bc8ce48773167c46383b91091167e18383091095166e221849885630ac40114563927e12b4517455582ee05d44bf452b87ce10e2079c0f30f250f7e4bc831112c90cfe167833f0d850ae61ef82b88a1705dc0ba885a845f130c117428b8516400227ac31b13f90bd617a8af289e718ec0b544e18d2a2762109c30d12c5047e103811f023907be0788847176d06561428213032a04143ce811d007607ba01ac03515150dae2cf836a899b18ec0b2449f899a24ca1ecc5d913bd0ece2148e94864318ec0c042b381d603bc011421787f6085c19087f70df206dc5d642179ba60fec19081bd0fed06ce10b892c82c70f7468f81b307663aea020ce1f084a3ecc0b183d9008210947d9849f203a021407782ef05d62cd4159866089bf13ac091449f880a23ec755810485e31e841a2864f0cb2000437b873900c603bc178449b8986111e26c893c86fb022c15142dd8b421d9c17a423b85ba036411d42db86fa0b7416d8cb684770b6411d441f9a7e0b6c683440d955a0472205c4eb1a850bee17d830914750eee2d082f486fb35ec16c8cc0841b184c106433d9722189a198c0090a5505fe20f817e8643162c20642f58b122dc205cc3fd05e9010602080b88373013c0dc42f785560dfa14dc50705561094587840309c10a3620d876e828706ac0a142698b422672133c3071355097e15682af089908ee0918d3f103e341a117c4210c21085e2568a1c83db199c2d886c71aa22abc32f8ac0829b02740b7407b8b5e13ec0a6865501da045c03d415f80c637f20a6c59b0b5e0a6c0628ba4819f16bc0a680cf018a02fc144809d040d033e2d7814d02be0a3404e8289019d057e205815f03d9054e05483ba81e728dc51e8a4c819f37a41f6849b1749015613a803980720bda027c4a3009e3fdc251804f00aa2ddc251804f00aa408c25884032056054c06789dd08b61912067c425080616fc2e78e111c261e645a5880f04bd0156251804f084a0154201823b019e21dc1df83cb0a1603cc15585b109e2287c5d3834f059a116c5ac40cf8946013c21282ab00aa100c2d880cf209e141c1e284f1143e2e9c10b837d13ba341c322826710d1033e079823b0946013c21282ab00aa100c2d884f1143e141c5d383f7045e006c00683311d5639f4067832084bf109415584031c4e26044e44247800213d4587423b80aa158a079c1dd01e6013a106c88510c2038c4534079a04e0832027c055009e128c11d84b110d203f42d8863f143e13cc6558d3d0c6601e211dc04f00aa128c12388550bae08ea123c04f00aa21a42d8863f143e13cc521420d8d4e21f4106404f809e01542f8404f809e015411dc8851162229c43083511141041e1028636809f413c2518427080610dc31e84a3084e16bc0ee8403079605bc4398197009e18bc083823b013a02b435d858284771e0c31e404f8b5e128c213816f096218f41f8840303ba013a02ac0550bdd04f65c882cc80e30f44152405580e204f42518b7700a904f625180710aaa015481184b1084a0aac20185b1205604f44ee8e7d0c8a220c24f85dc827b100c81585bf0b9e189441484de80ab04f425180710a0e0f146ed904f06ce155415582d708060adc2d884f109b60df412f837b088e2dec68389dd004e33847088e7700aa1854123823904d21c6467c8e5501ca348a09ec4a300e216c409e85070aaa1094155840309e2230c12f89dd1cfa08bc1a78347059a40b4752422f884a0aac20183d90666384c5bd8883136104f6038855501e7128c2eb80f3047616bc21285070556230c82b85e50c7213ec19e8347045e04f2295c00d045614aa2f2c2ab0806179231cc6bb0cae3efa2eec4250556230a12fc5bf04be) (ReplayFast.packedGroup 6 0x3fcc3cf822904c60cd415b8d1f1a0205cc3ee8cd70066087c38687130cd21d3469787451a960a7414987ef1892343c1418d5082e706ac730879f1aaa05cc66b8d2f0a262bfa0b9c1ab0c1a33940b98a8903f2248a120c8810d220b842f980630656021402f82530e6507f6544876b053502e604e8041032e376c05c419788ae0b8c077800e81af065c1d98a6705fe27e205cc0ed03561b1c29a809d1cc2010406b82c7129e065c1b98091017107e61b981a581222bfa0cbca4b157a0c0c4ed40d7976a398435e832708220adc1318229078234047a88d1f06ba1a3469780e50e1a19a406b83ed0e4e09441c6861b0541035e1318411059e0b3402f80c70c0a094406b859f1a1d058e4c58903133e0dcc04840b987662bf204eca83032e01047f9894f01da02e40b1809d084a01041558ff315da2a6c2a98591064a0aa45824197950603b402081631fe6027421282ab08ae03bc00788c30646104421e8063059a086c4a78aed076a164437f409d950603b416f80b9034a01040b18ff3082229a44a78aed153610742c881f903ba109c4d985af0bae09ac0b7887301d2065c04e806304560b4431c84fb048107e6192894f07fa26a430381730df2378c0fe81f8834b03b416f80411fe6199c34d81ab1612253c54d8b0502f604fc139817719b633cc0d28eb685bf058c020841113860752103c20713510aa607686070dfa1cb409f83fd0356010420886ff05be0d0410d8aff0d0e0b342cc80c7099a379a0b1c2a901da06ac2e0804101da06ac208845701d603bc363800f02c610f40318647004502be2c18639015d0ee612f858285532afc5768a69150610640768535067e253a14dc923003e2a42112c599044907ae047890e81db005c076804103de0ee45b981d593f62c241818a6881db03b400b804107722c240ea9023079a3824534809b075a157a0eac04113520a6c06080b31fe6253c5768591046a2c2454d81d508222a0c1fe8325073e116c57f859909521b0c57b8bc50ad629a40bd866701c612e43b286fb055207ac5b7813b0fae04022b5c2ab20561ff2254c0411fe6253c541839f01660c9422d8aff0b320ff457685911612193c57b84a90eba1d843988701177a07ac582813b066313ec28c429b80822c24198829b079a29a404d82e10abf0c0c4fd433180822c3c2088207055610948158645059a230c00683310666384c5bd420794d22bb4584835115ed03b602080170abe104477b8abe81c341245098288815702ac2b8856f02de081c1f580ed0512038409c455f88620ee229acff300810dde27d827a86d3168472640bb865a052c802404180822c2205cc39d0ba101e60478dee808328e42b580b90082109c6ee80bb07562dfc03c866702f606563b68d0a82f7217453440bb8172376c2b540b9808202e42b584b1080e3bdc1d540b9808215ac213840703ba14d474f8b7f16ae03c45db856f075606541bb838113863a140bd80bb202a19fc33040419472010429a856b080e40ac2de4041947226a42b585350082209c2de404186d215ac29a8aed150623f454d8173046a1c1c5828041129e12b42c880b8808323f402082418abe2bfa05cc6fd04821cb435280b88ba30ed4538436986d2174205dc9e5121602ec4f345d1929e2bb405d8af686d315ac1b485bd861a27ea2b5cabf16120c4451c43ab8d360eac54d453585fa29a219fc591137d09ee13d904885531cac36482a9067d1446074808f029207221dcc3b915d907be15581ee88ff030403183750106073a0f4c6c703d1021e509808688b70ff44388689111d07be5db8b85085a03c40c1818903de018c7e4408d84921e6c17b83c901190ef6041802287732c243638af7098a102a046c0ef01d60234011433f88220cfa043c2ab010d05260a48159004507a680985db0965057e2cc83fd08222c440f4813b0166146c35c8e04810f021c0af41fd8ad607f21d9c317060e271a1d6c3ed07d60f3c572417f874a05fa1d0c62d1b950e666d984871b9505362d7814c86ff0dfc1d0839886ff22e41d688ce86db0dfc232434b8b7e220c4ee86448177164432980bb095a3f2c254401791fa005c47f804d0d8a11fa026c6c51fcd005e00b88ff11c20c44462401791fe005c470831b10a1005e47f8f7d11de005c02642c3804e1a943548d4684af14ec29f85011c1e0ef2112c4110d8622043fe421986961ff20a8c4110cb217ec3614017802e086447584d50c5a34f40a8861f0c32107c4664219802e23ac1dc86670432054430f861d13fe04641b888cc843318b41b68d44833f36942448c7682a3104431b87890cb2085200bc01711d60aac0a8819f178221ac4ff86230c56392c177842d08b5067e2088e050d7213bc3e187b70b7905460a88bc110d639344ff415188220aac2ca86010c6e13bc2dc84750b56119202bce4d06ca225a00bcfd3055616540a885d3002e18fc30f86190c3a178417782ed01de0fbc0cf8057022a27fc475419f8346067c2d58476802f054400b8595043223ac11284710c460dfc1618ebe844b046c08a85a108e9086644c84110556381416686b904ae08646fe822b0c4605a41d9823d07ae144411288e48767115c21e82b282a31044155859502a2193c32c86570d72000431b866104ae086416688eb058616e430484750b5638d2161c11702360bbc768847084af))) (q (ReplayFast.packedGroup 6 0x2d42d1889b09b640fa064c0d3009e03241a68951069a0c4c42b404f809e023c06983d1016a03241a684070b322d1c4e18e9f082a07a40e981050366152c4a441d389f607441118516809f034c064804f080e166431f901503a6079c2b089e283cf08741868cfb0c662b6205ac0b503ce26aa0f4c08f054e0a7c30f8e4300ca10320f3c1e7016a0bf44bd41e781a6101c05a902b042626aa09dc24112f504162d181d1039e04ec0b88b19020906ce17e891c81a7034c80881b30e69064e0c98dee8367034c0d98589009e40440f381e90aae07c426984c3159107c620d85a3041107a62ab856114ed079e0699011016a080a0d9c0d320220bca0c5c547134503fe2108a4c8177061405d40d381a606cc55382dd155d034e06980ff03ce084420d856103162b1a0f3c04f03a7158453c40ff81a603fc0aac589127503fe11785a3125e03fc2d983bb088d034e05a815501a609a40e985b309ba130c264899083a71e040fe896e82ab162c2c4890081ff106c22540f183da0f7a069c905016b152c07f80f103a605541a684b101a60de405a41d381fe182a0aac0ff0945048e15f8d8c81ff03c41bb81230a9603fc54c8155157503fe07881f106ee152c09180ff009e2a3c5378a151242105c0c5c3b109550556825828503160f1c07480bb040e074a07fd04b050a062c07480bb00fe03fc0114123843e03c41bb85b103ce28d40aa8b0705fa048a0f3c21f01e2013c0f482d50e821cec1bb836b05ea2ba20aac15503cd087e1b3852304fd07a603b8b7f1501048e52684b114c903c62ab821f086203c402785b103d103c60c4855701e228c48218af081e3155c45480f10aae298451882fd160103c62ab804f16be0554078836b128e162c53f8123023a12fc05985b30ece117a117c04f123d087e55b8a31080e26ec580830d13e1085e34a8924830702ac10b41738a4605ca027c335009e1cbc0c185b120461b7a108c5611441060e0c1821e83fb1bec25689968313155c4a341838306155c1888b008307155c3979023156d05565db818903062e14078842d0112023c0aa41e781e2137a0d9c1b3154d072673e894c80df0214125806e82b300f41b1415585621e42082c3ff0b16079a027c54b033e01dc02789a7160e2ba41a88af2818b0c0c486404f833e04140ac80c500ee1624117872f080205540278ef70392136457c41c9884216c42a284eb04750556397860f206e05544a881c9095a28ea0e4c5890df61e0410884d30aae2b420aac72f206e162411785a3095e1e0437d8562820b05640cf80770e5e0f340828e0901360eb44d5830312c504164b782fd135503160ac872f0462067c0fe83cd018a183c2c38aef003a2b7a062ca1302aa409405f80c5020a0dd404181c883fb08c4397819f206e183c2c38557160207f400e88a2848702241de4241933a197c4d5423180ee265a10fc5571461085e24d8938840f022401141fd89ca114a0acc159160e067c0fe820702b20c1c55c89290b1600745554159840e07f40ac821f0462085c2ab85611602183c47442318aca155c45a860f1289087e183819e82b305642b2855711be183c55a4159833e081c0fe81590b160074121860f088105662b2855702b222ca103c077033e099c03b898e83fb40dc39741ed83da0c1c17c896c83db263417e8968833f28fc0cf854b08a9067e397860f0aae298203bc077033e1cbc51f825d1499067e0cf81ed0e5e2a1420389bb0606274a0fcc683066507b60cf807714e906963c18b2a833f1cbc03b825d03d9067634a888c82b3183c49340ed8cbe2aba03bc0ed00ee28fa076c077060e2a1203bc0ed00ee1cbc0ac8141032b1a6c0138a470d2a2992070c3a3148d01de03b80ec8157126c24f4077886216c439780ab02b21b1c0ca8951124a01dc4a5869b0d2a199c49f865f1b9d01de055895101c2411c333893f07d60f8c32f8077126218fc1d041958e5e05642c581410d36009c0ca8b0715322e243a0873b1bae2bca0cac695060e2a720b9c54b0aae25020b1ca350d2a285a0acc42b064e412c1e1818b04620a1428840ab912a409406280bf01550506070815901c2063407fc089039503b621884a2819315842ab8ad2813b00fc01d811c80fb06144da4041808217dc0cf4041890212342478c668067331c0da8c2a8017002c3e540298082104404e803303ba01f41558b8301e210b4014873916960bac3d080c700c61894125806900be091410c856f148101f6019809d01da06ac020807d136603246ed825912d6199c0ca40d7818e1baa03ec0d7013a1b1c730804100663fcc07681ab00fa1e7c07f841d129e069455f407d84520774208832708561adc1e087af0be601f4128819d071a356415040ff9496246452e874b012100ce04e8041082200cc10382ab10ee109417840c99fe6104411483cb05c20d6c06380b90652058a05cc3cb15ca0fb46ee4033817203b40d5879f0082027401986c701720aac06480ed0356398440682ab028237f2064c0c90b3a12cc6fe80fe82c709040b341418166058c0fe8bc50d9e1c146f186fb0e7a253c0a08a5f156500ce07681ab017200cc1d483db0fd500ce05c809d01da06ac020879f0d8e39847f9816301da010404e80b90d8e3fcc20880330d821fe42c280b3046a06ac3cf8abf154a253a019c0ed0356010404e80b90d8e) (q (ReplayFast.packedGroup 6 0x29e05383d1078e18fc44c80cb1eaa1c5c4fe40cb814e0f4431f889907ea10941768ad9014e0f4431f83c70a420cda053c42507d210da052d07b12221b94597826f16490076148801c809700840dc401d81ea029c76f842702de15bc715804b007e04cc2028751003a029415580d8803b0434213816f09e2101476f856f0ea238ac333801d0ebe032c1048207030e131469f40a7826600b401a8427080a076c0cc81290d6a15bc7158f37007e034405383f70b8a10da099c10d005103d6086821881b3109c20281db01b205bc09983f681b3109c202856f0c763cda065c183020613c406583970a0e062a065c4270886060c08184f10186032c0a680f51a2a036476f810b208a2d4207ac183020613c465580f50317199c00e8d3e83072b6c0c584c7030508be03981b8808b018c022802284470f94436421d88ca38cc59c4217890a085a101c4870e8a1dc4101401d803a25aa0bdc01d02f500a600e8028802f007400b4219803a0eaa10bc01d09d1084600e8234841b00744bb4209803a22b2103c01d1139080e00e85688403007447e41ff803a23020f8c01d137107be00e895e83ab00744eb418b803a2bd20c3c01d1149060e00e8aea82ff00744cd4157803a2c2205fc01d15d902ee81a8157017602fc14782430395026604c8e1882fb1a4405c417187c63d6a0a3c08f0236250a0a2c63f1e2611d203bc07706223f82046c01d129d01de00e8029028e01dc5408a85123e05144be817f14e602341838a3e811b023418b89d2828b2a1454081251fd207bc233869b14e628fc3338a7914fa1a5432f8fde80ef0fe420883b1030e051403b84491296269c5838af315d216a41a8856d003e0a34532873f016605c415586fb1c0a0b3440981eb04e101de0c3817d07620fe40c180770d36062c2d3828d0a52009a03bc0bb00ed062e2a7899483070ec41fc830712f6169c146819502e201e418b89ca82fb0ec41fc8af913561c1c54e80bb02fa01dc535417d88361e8a0a2c187076205f40c18afb1296269c0a2858f14be37fc5884183860e060c0c58547128d062e1d8818b0836169c0bf8a5f0a8e1cf46f181ff01b2115c54a418783de3f840c383070a9e294a0c3c30714c9060e2a38a6082fb2c1c2a38b0080ef115c15980ef0112003c03b4147946a153c5104137826e12dc6c986ab1b9904de34386a5096e1ac46ca40d5803a2b5a027c17d006a00b4258840f009e0aac212902b16f204dc21281db07ee0354816404f806a00b4027801d02fa00d40168187205a387c0a384431ffe07520bec035005a060c027c59709de3afa010c01d004100d681b8035202213bc53f8a7b150a1f0c53c4035809e00d40f8834d0d8a12d458e8ff70bb501f634d8026809f080402781f1006a09dc03e843310c101f63838a9d06362232027d011009e07c47f4818a809f08041d883f9009e22c43fb873d1bc61ef457c404f840205f401a81f10a46126403e8317009d08068088547156d01f621485e11b8601f20f8c01d0a4607c41d541fd803a27ea0fcc01d135107c65bc818283af007451c4183803a18840dc4035806a060c8178a3f030600d40eb834d205e151c53f41d7830600d40eb8305205e29d20ebc183205e00d44434183806a40dc0afc01d150501ce00e8072806b060c0eb810d006a057c526831b14d500d60af830503ae060c7f485230d36043401a41e986122b020f3c01d0c41075e0af8523003a00840eb86c682bf22140af81830372043444841e3803a037406d8a5883af2de41d541d3803a29a20dcc01d115d060e0c181b914d60c6c44241b983060c140af41b39f8229120c7c01d15ed060e0c1818f01fa08340d986c5196506ce00e866709e22c244578eaf14d1063e808818e833f007455f418f81fa16944c78a4d156e2a9c560820d0cce075c07684f70b1a125425c8b6f0da9060e0c18aaf069a0cd40f18189803a1b4445741838a8e38fc578401d803a1cba0bec31b062221e2027c4f510d1007600e804f0a9606e20b9c31912c5057e18388b082ab017c357407d879201f4221818f049d04de155834a81d7085c4a540c98d2a2a2a055cf1308ce019c08e408781c6021a00ec01d0e5d01de155842908ae230c07580ef00fe20c2018c18d0395007603b858b009e158400e82ab03de02ac2018b151fba408c21287a50c7e2b644ca8a79070a22642d185570b66230c569878101921bec0af401d8ac201dc2c5804f026e100c58a8a5315b200c44ca801d159900c65468a53096226ec33384450d362b5412c89e30d2a00c209bc5611542294c1838ad8818b199c0be40b98b32145a055c5b10d8e0e14205408795522a8c5438ab1092a080203bc04f1fe625440558087009e01dc7f981830cce2c542d8891d124a24fc1cf865f018a0f442758d8e8157021c0cf804f00ee3fcc48f8e0907d602e4062408780ee013c7f9818905561094201902b1fee408c58a8599044a193c35c8001118618d406480eb01de01fc28d4077809e3fcc496895100ee021c0aa80ab03e1021e04383071239021e02781ef120901de4a880771276021c0cf8351127d021e48f85b10d8e39840b9804f1296021c18b890c80ef013c03b8904817302e45b5410587e20862037c0ef00dd03fe20d80fe81a7077c21e40c9826e07e205ac1df08ed01de0f78076809f084402785610192) (ReplayFast.packedGroup 6 0x114024810501c600a420880a70a321a44005801f1efa089416982cf05320304063847100d611942338c2f06da12ec76e85d3002a11340b2858300f201dc04c80cb183101ae03585d308c602d4011406b9c9a0054035816503263c3a082c0290082012420886590c061b0416785b5014d038e01480e30b5603bc826835702fa06fa077c01f0c6e119423840e3809200a402280a701c6160c2dd84110d720b4c16780c106aa3e7422640e38092029c208801f07de003c58780010c9e0b3c1a286ed05324134349833708ca19ec7d64045837e0114024841101c619f40058ed104121a4c7ce810501dd082627d851502fb30bc0bbc1cb02ed041602481510a8103be768867d0afe15dc1ea83dd020a1ff41f680ef02fa30bc28a81ca81df15fc2be85310a660e52022c0410052012420880e30cfa15fc2bb801f0d220d241ab83550d1e0b3c16883ed055a0abc08b87270f5203bc31f847102fa118c05a804481df0f3c07780170066068c101c53313fd038e2bb8029009202b635c85ba815302a422680ad0239002e01480411efa01242088fe3009a2efc36284b5163a06f422e83ed028a002c06381170596080c14083d1003318fc00f84711c660824336801901c63312104c63f003e199c1cc42078cce1794640420388ba108c58e86c5177e007c00b85bb0b56068c019835702ca040600a84671659002e208804100522c740de845d07da0514211804d177e3df4166811d06aa04040058f7707a2005c0b286e70065051608d843f0599010602081ff0052012475f81448403009c0678317013107fe023801683e318b400f4145811e051400f41ef80c604f20f1c63905a507860b48a29014e37f20efcb0f0092104400d84ff015d07762a988be83ab1a2c3694161836a09e40b08cec8083012402081511dde06fe4ff801e8203006c00a8100837b339c01441b1818e06c20ddc22b0363396c00540418082007a0d5c4d5003d066e17b81a300dd0666014822e826f01242ca822e824315f428180b10045025601e80611f8e3c4c78e85ab033210241148095012e048450980a1172215f4169853d0d7204da0ccc4690b92175478980611e3a3f1c208803d0472066435c869305a609f4267812d1721066614b8136832f38cc79382ea831b0c4c18c81f083170674455416381320c3c0b141879fa600a20bfc9d1003d0356238801e818b114400f40bb815a0d82023c567003f007c55080d5009a035436280c4806b02dc36e401f95b2007c1838a52803f2b64188817f008e035444d8a21132a3df4155841b12622b64563803514f2065c54683a5003e02cc6fe831713c500d606a8f7d08362b1c2088595126200d41d8856d003e1cfc05986fb1c0a23744098fd70d721fb4569404781aa3f4c0bf889a806b2b540c38035008e10ec06a4035806a24c406a8aa107f6011c7f48995083602ec44d8acd0fe62b1a05dcaa115aa00d40238077045a02ea01ac035008d061e2a988ea82ff0c6c56c403595aa154c47580350177151c5694035817600d20bec4670026005422741778066005a0a9ceb9002d05361d38a6c828715e42dd404780fa011c56a4141828200a458a808c828300a481b804e811b06e40f3808d028208042b380d4828312c410c408d811a07e40dc807302be0ff4108818f0fe602fa07ac1ab194a329c65681c701ea328206fc1e3041a037c0bf4133805206e2092c5a108d1043600b8169034d01262ca802880330124132801881f31a7c1c38ff481eb143c10140ef87822422071c13b13d6038c4e540cb81962b02076c5711ec903a61bf839b11a103860cd8d8881b314942938cf081a316540a840cf8d36009c066c4e113ed00ce01981bb036230b2065c0ed149903261448f1e814f0fd41dc40a589f23afa050c0830112046c08c84e70485019627d850302d500960148065060e009203dc65f152501965df8031024a3fa45df80251fa60194076866700f6119c34d80991b92370431f808f1b6211cc643409981922aea032c0d5177e019401240918b2a16e2018d04f1fa60494824818d028209ec07482610a06008c1218031039e010c1ea837d1f0a026429f407b977e00943168065860e2a82023c695151900965df8047002e00947e98a650aa2294a012c065008e009400b8fd3209e2b840488a6114aa13ec03d891d067e05f451f40919d822982012c0471fa6233405380651fa60284052904f15c202445708025122d029e05080a50a12011c06785970b5a277c1ec8e1f02a602d2052cfd314c902860238549002d02461d18091123901967e98a4c808f011c7e9855b14a5011e7e9804714c23f4c1bb854f14c9011e7e98a52804b03840484007800e06fc0de8c28800f30c40dd8cc8800b00043278005000e028425a81b8802305d40bb8982800f125c002c007014e077c1f481dd056603bc0238005138600fc3738065002d001e05381df07d2076c0ee84250022040c15980ef008e00940028437007e045c00b8065014a1b9c1df8381000e050c2ba857f0a3102960008b1f17022df4339821680cb2dd459081ad170d00461f48425086e091c000864f03b60044710800900ca016c066823320f602848348862802307840ee83bf01f207740ef80a70dce0004327806500b62c8425a801104da2e72008c1dd03fe07bc00881d4800f41ec0528009000d)))) (q (q (ReplayFast.packedGroup 6 0x2992018c6c51fd5004e03981c5038e02e431f801300e6071c0608cd1014a00c404e89a512ba0c5c4c440a5818202944c389a1062e256a052c50f1a49004e31f80131e26021a009c1c500e6035c052863f0b56021c03085c31f8e0b9c7688469208217242ec801301120464050836906e2241c11b80d881c733d44d640138c7e021c768806105ce148c0fb83971c021b8c07a81250025021e0438d3300f23492031c0b100c6348a017c02f1a79036e69780b11a95004e1b88cf50026219206cccf5058226b2043c0870162348206bc57109f23f1c5aa40cf995201e465340b7816e037426381130de21bcc6f186fb01930ae437740199e260062052c5ab01da27cc05240c78ae6050a060c05f03e2258205cc0b91e3e1eb40e381c500e602e42d6816f085a1e0c78f40b98b5a05bc1f58f1f0112046414480ed027101ce03983c7005206e40cf831503f901ce099807303fa050418581d680e701cc1ea401f8912007a05ac48b003d02c6243801e815f135c00f40ad8996007a055c4c1003d02a6271801e814f121400f409f8906007a04ec54f003d022e23e801e810f11ec00f408588f2007a03fc473003d01e6237801e80eb11b400f406f8926007a035c491003d018e246801e80bf18cc00f401981b2006202ece4b032d01262d580f8808b16640ea4041826e290201dc3b7075e0e8c4e6403386fe03a445d40318b260cc2017c481003d008e0f680f112e1006e1bc90290a3d006667785291b79002e00588b08027004c27689548027036c06e89c0801f01d400f400b914e197c4424001882200a402480410016000408d8119001e3c4c03084690b56174c05a85bb012a0b4411182cd0d720ab40538b910026090c299803b02b20f740a9401381160214011400f8082000408c811b0052003c01880130b5a1ea4215811e8027010400980010822003c0ff803b0236020c0ae814b0ab22e440a34013801e000401883e10052010420881190236002c00f84bf1efa012400985790b6a02c436086bf0036023c04181c7014205247d18127025e051c03b83ed0556032c1c7866707162a9c00c84511b0a326465d8d711b3e3594017809e8037104402480290082004c2da86bf001e0004018811b003e3df400b816906b2396c33381dd1a5211bc69b40138002003c01d80291efa01242dd801b02ce00a400080490b7600c4007801b00261ae404781c70c7e190200dc0410002046c58780490822006c09880ae80630004007803b0082046408d80291efa01242d580310066222c0f08096806700ec04181c1024214ea018c0290082000402485ab0b76104408d82c903ca077c1c1400f801e07fa012c55d003d003e01480410002012400785ab0b76104408c811b011e0224041863f0242029c29d82d3038a1ae432040199492261c0438aa8801f07fc00080410052012400785bb0af2028420886bf0aee00640c2808f00161a6c1008fe08033020c04481cd01ee0512007c0290082000408d8b0f023216d400c80310f5205c42158fe1004a003c39081350c7100c6000805d005201042da811b161e046402484110066003c56e801b026a00c40f140338002017401480410b6a046c0248411011200c416986b900ba02240e28031028e2eec0d4835e8063029c09a8b90803300a402080010822046c005801f1efa011c00b808f0c7e006416882cd0d720aac508866700ee032c560862d1a890066047863f039a012421f86c303d62eec34d82c280270104000811b161e00a40248411042a0b4c12f9033014d003e02e88531ab60682000c00f000206fc10e8ed1162630bc25d80e70722033a003c54d036e001a007c0290b5600040248411001e13ec05c80a7020a1a4400982c5015a1ff2009c01f0a723864238400f809200a42d5801f001e006c00a80b50bb2172c2e98b8d0c6e11c2007c0290b5601242dd80010016104400c803103a2073c009807903220dd423f800f20b2047200cc00100523df42088017021a069c0b380c70086035c35c852e802700a42d580490b761044000800b003e3df401881d1039e01e4299816d08fe11c4170863e8003002c0148041003e3df4024841100321b0c35f864f0cae19642da80010152160c009804500d6140402f8033006201bc0e58533032211c4031863f023a0a640dd813c80df007c03c816d079e0d4c31f847108c607ba019c04500d616d400f8f7d002e00cc0b3806f018e01e416683ed040605ba019c01f040600ca035ca0f01dd0116098813502ed004e01480410822012400c86bf0b6a1b0c32780010cae02a42c1800b1efa079427f84fd00be011428e801300de0b3408b806300d6061c11385a1033501be1a98eb280d7007c7be80c702ca0d1c0358c2f13fd01ae064842f07820dec31f82c28027004c3278001003e3df40ae807702b6070c03f80c900de2c4c1b680cb158218b410340458092104400c86c30052079415582b5015606fa00cc00b0052010400f80490822011408280e30d161a4403585ab0b6a1b0400c82ab056a02ac59640198b6a16b42d5801f0a3201e4080801880f3010c0d8809c803316ac00985b50b5a15ec7be816500ee008c0378ed101562c4c5cd836d05962b04151801880df070c00f84710c7e0f2403781b28027007c00980c108ce0b347c7847080d7011408280e3005201ac35c8fd080d7) (q (ReplayFast.packedGroup 6 0x17e42fd85c904c6011c6c68da71b8e35e401b85f50e1a19a4028846906ca32fc708805280a3009400180230bf2011c6c685fb1b8e17f467c82631b4e00dc2fa870d0cd235e46da80590b023b4c02840538676007c63d40478bfa000c0118cf9004a17e42fd85c90bce0a7c23480530206384402382d705b603f405c81a4808f098c15f80470e1a19a402b8d690b02361a02bc10304c60afc02387110f2e1c3433480570b0236646dc8db706720cec335877b197a2a1464e82e9100d015e6b780791ae5014e13185e70bf617e40018025004617f467c82bf008e1c44392870d0cd2172414f84691c22107c18e866b1b6e16046bd4047808e08845918d8080a30b5c7588dc4808f00dc07281230bea0afc6e340299b02361c03f8c5e804713bc01281bd00a2046c21a808f0232172423482950bfa17e42fd8029008e005c1608a2b0082081410a891501e237cc01180ff019e202c4b3833f140101460288ed1037d014601285c9021d011e10582148057109421b8df31c05009602b82630bf617e42fe829d0056011c7c48025052601d42e685e7003e313462b8c35190a00dc28684590e8e19a419d805100a6320c1b38e0f1a99011e02b801f00ae0a742fe85fb0bce098c61b8047188901d602b801f00ae00ac7c2829d0bfa17e42fd85e704c6308c6128047184d015e0158f8500ae042402b802b052617f42fc85cb1a4e33dc68282bf0bd23a646944057853a30f2015c07700ae0a7463185f90bfa01d46ce82631ac200ac59b870d0cd20a0c6f98d9e80ef015c14e808b187901d61498d6d053a022c6284057803e0a742fe85f90bf6179c1318079189631cc6388047806e2d84389874d0a1a1164012c025008e13ba012c5fd00060a7406d8cf9052617e42fd85e704c601dc0128075014a31e459b850d0e261d3422c804700ae055c0dc866b18f63ed408540a5803e009603b8da718ca35bc59b82bf0e1a1c4c3348393050636a47da8cb903b20aec30a80251b5a11ac0b0407780ee31940458d98810b02146d3409f81c236a203ac01f18f9015e149804701a217e42fd84b5042a0f8c1f38e1105da03ca023c29d008e3e142e48001040a1034726404780ae011c06282930bf217ec03a86530052000425a821503ca28641f183e71c220c1c1768a0680eb0a742fc807480af011c149829d0bf21724131805708ca01d202bc5c90b9a1a5c06286530ca2015c2e484651c2219ac03c8dc080af17ec2fe85c90cd6015c04f84651c2201e46b3409f8c2a17242f3820f01ca1c340d7867908ca38440bc8dbe80af17242328e1100ad02166da807f18f101de620807f1a6101d600f807918e1015e62c807f1aed011e2fd8157163a031402383c9002e015c2a98b0680af01d40ab4047808e0a4c14e80030bf217242e6805700ee1a7405f80e71a9a129470882ef022e029203bc157018a01d62fd807480af011c062805680eb07945804057853a3ac40ab85f90bf6010410283d71602079403b80ca808f055c14e85fb0b9239442328f89002a00240f28047002e0f3c0e5820502d9000e2fc85c9097e027c57780af1162000c24e807500ae34d2001c0a700060a740424003814e000c14a80848007027c57780af0bfa17e405380ab000610d42fe85f90152128407782bf145902a66b18c97057a28b2001cd271a0a22c414f811504c6348467b8ca70c2e0b6432680030179029e2e4809f15de02bc45884bf00ad021661e80851a41027e05485fb013e029c58e81b8814f00a404f85fb1639027e0548133035602a445080b1097e17e42fd85c9000208541f183e71c22015c056809f06220c1c502409f85da129c4f78673013e01d40428c68813f36740538c7080d702d403580a7013e318205acd8118be02d46c5406b98ba01ac6c140e180fe029c6db40d781ae36e463e807f1b55032e34d80cb01320376643808b1b81036e67c8b0d006e319206bc0d71b42021463540d7814e038205fc0d7160d02c60568aae80c702c4621402f81b616dc031802e816706243fa81d30332013c2f186870826076c0dc82ab084a17747138017059e0c8c05981831106086c32e81f9031e02fc0af8bc501ba0ed425e80ed0eca1da4395870b068606b40fd40f79c8e001207ac2ab08520b8c2794005884a0aac20185bf16f6220c00289dd1c0a0b341a7828a81e30f8c78340ef8bfa3252076cbc50226063c05f87630de103a601980e913aa0e744e740e987360532058c0b11879030607680c107a2339a060c0ed050203b407880ef018203a2078c0ed05021a6a077c04d01db079c0a081570626075a074c10306f2026c22e83d1084a0a1a073cdad1b7601fc63f40e198e601d463e40bb8b2613ec7fa80bb0b0502e605c80e10bda07a452640e18172038417d8a6b06262822070c0b916e603844e5831914d50386180830913f903060ca80270602138205cc0b902ae0c6c0cf8141031a101c81540b9885a411c06080b916e63fa406cc1030a3e1a6c01380990636035e34a8a9c817310b422e842d208e3fa405c40c1885a411c7f480c1085a1172060c1030a3e1a6c0138099062a138205cc69b02c6009a052cc9b00f2327a039c08f0c7d00be0178d2480bf04ac29380e0803330ec0da8cdc8027004c03982810026177c00c81f100be02744fa401980e6004c31f81c500322c1c4fb8303009a) (ReplayFast.packedGroup 5 0x1420785971baa00140038f7d006e0034004806d00d201945aa400d800a166c0028011000e3df401b840f03b6003400a8503029e04b400c80050b5618a43158542803303d40404011800a001c126824b049211840208f7d006e103c155811103b608f41eb8039006600642be83f705ca0cf428181350a0a1a840084019800a001c207824902220104230824b006600ec34d85ab1efa00dc2cb801910fe14ea00cc005000e092434d804100663df401b83d7047a118429b80051efa00dc13a8018807700147be803707ae08f4207859710fe001400885ab0a86024c1624039800a3df401b80070496118420782ab07d60c8401c40118022147a019c0051efa00dc00b4025804a00ca01cc005081e4022003c00500863df401b8111000e00e4437812d205900e6002803b0b5600e47be803700aa2cac12b403b800a3df401b804107ae08f400b811100890046024869b034600ec675855506360042022c51f03461a6c06c80488077026418d80be800f00140238f7d006e010c02083d7047a005c0888597009a0354025815108c20a7c003803b0d3e186c0228698807700142d58f7d006e103c75681f50596178c4ab85c6800f00142d5803b000e3fd40b5404d8a3e068c34d805e809718fc06a4049833a142c6754047800a3df401b804300820f5c11e8049020e011a024c0051efa00dc1eb823d0c3a011e277806a808700140698f7d006e010c17b812913be034c23082f70bc2103c0ed82ab08520cbc023805d1b860e4402480a3000a3df402d84ef02fd012614c861902a9010e82b80051efa00dc021902c808f00142d580ba808701041ee8005081e165c0f980c303b60aac214832f1efa00dc17682eb01f60e441c5832d01ea060403380491e5d01060268005800a04ca01fc61f000500f62118ddf1ded00c631d8165008600fc1114005800a040c02586c7080e055c18c89c303f90016081804b0d8e00140464021853e0a940219030803b0014081803100410016081803d0082011c15581db0bba007436282d7016610948168e1f1f6604bc22184f1000a03dc38d80670c3205fa023c03d0206167420287508083007408180fd007b1b14081801d007a0b5c21280b30c92010432d85bf04b6173a020c4250d8a0b5c00e80b30cb2384411f403d8d8a0074333815702f6037c657403b8a062d52000c001120d00de817804e805309b44344025807603a2001c63f000618da011c4690b923c4c08d8061007a0dbc11c8097012a284c06380a08007009400185fd0bf217ec0118cf9006e0a5476880d7010a00a419c8df3008e19ac0208a84808f027c63d40378bfa000c0118cf9004a))) (q (q (ReplayFast.packedGroup 4 0x2c00283b5084600440118905027e0024009c3c502e50026005843900123362005c01f002a027428f40058002005a001c0010aa6005a000c00500060004009809b013a0de2001c00301aa0014719800b078e3c0c235803c8017000c06a800506da001434d800301aa38cc038801f0cce0084060800b190e00a46be4021819a02fc18c818a8007008400183c7007e00f2001c0350c7e00141e8801f0042000c6f9861f0056009c060818b01b90086002869b0c3600141e38ef703a2073c20183891e0a376c01040278d36009c45f8695017e01ec5234019843e2a4c2118018806f0fb42954033803e13ba016c02d1295007e01981ff0002007a019c033000207fa01ac61d000500ce001861d037d007e031806f003e3492009c3d1002500be01a875b0ec2378c38080c8800301cc0008083002a119c043400585020012012c0910009008e7ed80048033117400240158b560012008c5ad000900363628004801316d400240018002023c31f808680033c740028089011e020c000802f0b7100060028b63023637dc768846906d20004011837105820b440714007800a165c2078dd5000a0024008800700823df401b811107ba003429080250099003620782ab085218ec29680051efa00dc0208011000e095401283d300da0024088804c8013) (ReplayFast.packedGroup 3 0x9240e4803705d5001600f8011000e218400a800b000a22ac0ba800103463392003c0150016001c00c8af2800f001c001801f002a008c0164007801e134400a807d00420044003896f0016004c2128017078a084a003c00b0026109400080110af61774155831f12fa001c01880088027007c00880fd0cce04ec3098cae801f002c002800f0025008e00f80150ade006c00ec64f005e2ba2009c01d0026005405b8ae90007000c005401d8016008c2018319003a002c00a80eb121a108c1e280168047005400580050626154c51a401380260086203800a8027004400a800b134e1a544c284230026005e21b800a8013)) (q (ReplayFast.packedGroup 1 0xb400e89a6800b007c45880018016003400f8007001600142118001135e21e2000c01f0016001421180070022000400a82fd061a221443483f3078a) (ReplayFast.packedGroup 0 0x198025003e000457c8015002215bc00280030036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23195 : (runProg 6 (evenMask 217) (s23195,get4 s23195 0) p23195).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h44 h60 h63 h64 h80 h88 h98 h100 h102 h103 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have good : Claims4 f s23195 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4367 u63 63) u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z750,Z5420,Z750,Z750⟩,⟨(R u93 Z1527 93),(R Z6598 u64 64),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2555 113)⟩,⟨⟨Z167,(R Z4818 u103 103),Z167,Z167⟩,⟨Z1005,(R (R Z5642 u63 63) u127 127),Z1005,Z1005⟩,⟨(R u44 Z1829 44),Z6870,(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z352 u103 103),(R Z5064 u102 102),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u24 Z1207 24),(R (R (R Z5849 u63 63) u120 120) u127 127),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u109 Z2121 109),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3458⟩,⟨⟨Z536,Z5253,Z536,Z536⟩,⟨Z1394,Z6202,Z1394,Z1394⟩,⟨(R u109 Z2326 109),(R Z7689 u98 98),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4538 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z905,(R (R (R Z5472 u63 63) u100 100) u127 127),Z905,Z905⟩,⟨(R u29 Z1567 29),(R (R Z6733 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2612 113)⟩,⟨⟨(R u1 Z201 1),(R (R (R Z4875 u63 63) u102 102) u127 127),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1037 u88 88),(R (R (R Z5716 u63 63) u100 100) u127 127),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1940,(R (R Z7038 u16 16) u80 80),Z1940,Z1940⟩,(R Z3051 u127 127)⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z5132,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u24 Z1226 24),(R (R Z5970 u16 16) u80 80),(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨(R (R Z2188 u98 98) u108 108),(R (R (R Z7444 u16 16) u80 80) u98 98),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,Z3545⟩,⟨⟨Z560,(R Z5294 u120 120),Z560,Z560⟩,⟨Z1418,(R (R (R Z6310 u16 16) u80 80) u98 98),Z1418,Z1418⟩,⟨(R u45 Z2384 45),(R Z7738 u98 98),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4707 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z957,(R Z5524 u103 103),Z957,Z957⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z6785 u16 16) u80 80),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R (R (R Z2680 u100 100) u120 120) u124 124)⟩,⟨⟨Z276,Z4947,Z276,Z276⟩,⟨(R u24 Z1111 24),(R (R (R Z5749 u63 63) u120 120) u127 127),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2031,Z7148,Z2031,Z2031⟩,(R u126 (R Z3208 u125 125) 126)⟩,⟨⟨Z472,Z5172,Z472,Z472⟩,⟨Z1330,(R (R Z6042 u16 16) u80 80),Z1330,Z1330⟩,⟨(R Z2240 u108 108),(R (R Z7466 u16 16) u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3618⟩,⟨⟨Z593,(R Z5332 u103 103),Z593,Z593⟩,⟨Z1441,Z6382,Z1441,Z1441⟩,⟨(R u49 Z2490 49),Z7792,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z4136⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4783 u63 63) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z988,(R (R Z5571 u63 63) u127 127),Z988,Z988⟩,⟨Z1789,Z6833,Z1789,Z1789⟩,(R (R (R Z2834 u103 103) u120 120) u127 127)⟩,⟨⟨Z316,(R (R Z5011 u63 63) u127 127),Z316,Z316⟩,⟨Z1167,(R Z5797 u102 102),Z1167,Z1167⟩,⟨Z2048,(R (R Z7299 u16 16) u80 80),Z2048,Z2048⟩,Z3359⟩,⟨⟨Z503,(R Z5204 u120 120),Z503,Z503⟩,⟨Z1357,Z6118,Z1357,Z1357⟩,⟨(R u60 (R u44 Z2259 44) 60),(R Z7522 u98 98),(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,Z3679⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5376 u100 100),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1483 29),Z6510,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2518 113),(R Z4276 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4386 u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z773 u80 80),(R (R Z5430 u63 63) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1531 93),Z6618,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2577 49)⟩,⟨⟨Z178,(R Z4839 u100 100),Z178,Z178⟩,⟨Z1009,Z5658,Z1009,Z1009⟩,⟨(R u44 Z1833 44),(R (R Z6886 u16 16) u80 80),(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u60 Z2962 60)⟩,⟨⟨(R u24 Z359 24),Z5081,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 Z1211 24),(R (R (R Z5865 u63 63) u120 120) u127 127),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2136,(R (R Z7417 u16 16) u80 80),Z2136,Z2136⟩,Z3464⟩,⟨⟨Z543,Z5262,Z543,Z543⟩,⟨Z1406,Z6238,Z1406,Z1406⟩,⟨(R u45 Z2331 45),Z7703,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4558 u100 100) u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z920,(R (R Z5477 u102 102) u120 120),Z920,Z920⟩,⟨(R u93 Z1590 93),Z6748,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2616 113)⟩,⟨⟨(R u65 Z227 65),(R (R Z4888 u63 63) u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1042,(R Z5725 u103 103),Z1042,Z1042⟩,⟨Z1948,(R (R Z7073 u16 16) u80 80),Z1948,Z1948⟩,(R u60 (R u44 Z3060 44) 60)⟩,⟨⟨(R u1 Z408 1),Z5142,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1286 93),(R Z5990 u98 98),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2199 44),(R (R (R Z7449 u16 16) u80 80) u98 98),(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3551⟩,⟨⟨Z564,(R (R Z5306 u63 63) u127 127),Z564,Z564⟩,⟨(R u60 Z1422 60),(R (R Z6326 u16 16) u80 80),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2397 45),(R Z7744 u98 98),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4737,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z967,Z5535,Z967,Z967⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2714 113)⟩,⟨⟨Z287,(R Z4969 u100 100),Z287,Z287⟩,⟨Z1131,(R (R Z5761 u100 100) u103 103),Z1131,Z1131⟩,⟨Z2035,Z7177,Z2035,Z2035⟩,Z3317⟩,⟨⟨Z488,(R Z5179 u120 120),Z488,Z488⟩,⟨Z1337,(R Z6062 u98 98),Z1337,Z1337⟩,⟨(R u44 Z2246 44),(R (R Z7477 u16 16) u80 80),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3633⟩,⟨⟨(R Z612 u80 80),(R Z5336 u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1447,(R Z6410 u98 98),Z1447,Z1447⟩,⟨(R u113 Z2506 113),Z7838,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R (R Z4187 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4798 u63 63) u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z993,(R (R Z5580 u63 63) u127 127),Z993,Z993⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z6843 u98 98),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R (R (R Z2838 u103 103) u120 120) u127 127)⟩,⟨⟨Z328,(R (R Z5017 u100 100) u120 120),Z328,Z328⟩,⟨Z1193,(R (R (R Z5806 u63 63) u102 102) u127 127),Z1193,Z1193⟩,⟨Z2056,Z7344,Z2056,Z2056⟩,Z3378⟩,⟨⟨Z508,Z5211,Z508,Z508⟩,⟨Z1362,Z6138,Z1362,Z1362⟩,⟨(R u44 Z2264 44),Z7580,(R u44 Z2264 44),(R u44 Z2264 44)⟩,Z3688⟩,⟨⟨(R Z695 u16 16),(R (R Z5393 u103 103) u120 120),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1487 93),(R Z6546 u98 98),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2523 49),Z4314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4405 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5439 u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6662,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R u49 Z2588 49)⟩,⟨⟨Z188,(R (R Z4858 u63 63) u127 127),Z188,Z188⟩,⟨Z1023,(R Z5675 u102 102),Z1023,Z1023⟩,⟨Z1837,(R (R Z6944 u16 16) u80 80),Z1837,Z1837⟩,(R u126 Z2991 126)⟩,⟨⟨(R u24 Z372 24),(R Z5093 u102 102),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u24 Z1216 24),Z5899,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u44 Z2152 44),(R (R (R Z7434 u16 16) u80 80) u98 98),(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3491⟩,⟨⟨Z547,(R (R Z5268 u100 100) u102 102),Z547,Z547⟩,⟨Z1410,Z6262,Z1410,Z1410⟩,⟨(R u45 Z2338 45),Z7710,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4588 u63 63) u100 100) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z927,(R (R Z5493 u63 63) u127 127),Z927,Z927⟩,⟨Z1606,Z6768,Z1606,Z1606⟩,Z2647⟩,⟨⟨Z244,(R (R (R Z4900 u63 63) u120 120) u127 127),Z244,Z244⟩,⟨(R u93 Z1082 93),Z5732,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1989,(R (R Z7080 u16 16) u80 80),Z1989,Z1989⟩,(R u60 (R u44 Z3068 44) 60)⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5156 u63 63) u100 100) u127 127),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1299 93),Z6010,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2229,(R (R Z7453 u16 16) u80 80),Z2229,Z2229⟩,Z3574⟩,⟨⟨(R u44 Z569 44),(R Z5318 u102 102),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u60 Z1426 60),(R (R Z6342 u16 16) u80 80),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2435,(R Z7764 u98 98),Z2435,Z2435⟩,(R (R Z4046 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4750 u63 63) u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z971,(R Z5545 u100 100),Z971,Z971⟩,⟨Z1723,(R Z6808 u98 98),Z1723,Z1723⟩,Z2737⟩,⟨⟨(R Z296 u102 102),Z4980,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1144 u88 88),(R (R Z5770 u100 100) u120 120),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2040,(R (R Z7196 u16 16) u80 80),Z2040,Z2040⟩,Z3325⟩,⟨⟨Z495,(R (R (R Z5189 u63 63) u120 120) u127 127),Z495,Z495⟩,⟨Z1345,Z6082,Z1345,Z1345⟩,⟨(R u44 Z2251 44),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3642⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5345,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1456,Z6430,Z1456,Z1456⟩,(R u113 Z2510 113),(R (R Z4250 u63 63) u127 127)⟩⟩,⟨⟨⟨Z141,(R Z4803 u100 100),Z141,Z141⟩,⟨Z997,Z5593,Z997,Z997⟩,⟨Z1821,Z6851,Z1821,Z1821⟩,(R u24 Z2853 24)⟩,⟨⟨Z334,(R (R (R Z5035 u63 63) u103 103) u127 127),Z334,Z334⟩,⟨(R Z1198 u88 88),(R (R (R Z5822 u63 63) u103 103) u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),Z7386,(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,Z3392⟩,⟨⟨Z512,Z5224,Z512,Z512⟩,⟨Z1380,Z6162,Z1380,Z1380⟩,⟨(R u109 Z2314 109),(R Z7593 u98 98),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3726⟩,⟨⟨(R Z720 u80 80),(R (R Z5402 u63 63) u127 127),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1493 93),(R Z6562 u98 98),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2529 49),(R Z4332 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4419 u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5457,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1555 29),Z6694,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2602 113)⟩,⟨⟨(R Z192 u100 100),(R (R Z4864 u100 100) u120 120),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1030,(R (R Z5697 u63 63) u127 127),Z1030,Z1030⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z6997 u98 98),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z386,Z5110,Z386,Z386⟩,⟨(R u24 Z1220 24),Z5947,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨(R (R Z2184 u98 98) u108 108),(R (R Z7439 u16 16) u80 80),(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,Z3500⟩,⟨⟨Z555,(R Z5286 u103 103),Z555,Z555⟩,⟨Z1414,Z6286,Z1414,Z1414⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z7733 u98 98),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4646 u63 63) u103 103) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z933,(R (R Z5502 u63 63) u127 127),Z933,Z933⟩,⟨(R Z1654 u88 88),(R (R Z6780 u16 16) u80 80),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R (R Z2676 u120 120) u124 124)⟩,⟨⟨Z263,Z4940,Z263,Z263⟩,⟨(R u24 Z1096 24),(R Z5739 u120 120),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1996,(R Z7129 u98 98),Z1996,Z1996⟩,(R u126 Z3195 126)⟩,⟨⟨Z455,(R (R Z5161 u102 102) u120 120),Z455,Z455⟩,⟨Z1322,(R Z6026 u64 64),Z1322,Z1322⟩,⟨(R Z2236 u108 108),(R (R Z7459 u16 16) u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3594⟩,⟨⟨Z579,Z5322,Z579,Z579⟩,⟨(R u60 Z1431 60),Z6358,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R (R Z2483 u80 80) u108 108),Z7773,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4768,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z983,(R Z5561 u103 103),Z983,Z983⟩,⟨Z1737,Z6814,Z1737,Z1737⟩,(R u126 Z2778 126)⟩,⟨⟨Z300,(R Z5004 u103 103),Z300,Z300⟩,⟨(R u24 Z1154 24),(R (R (R (R Z5785 u63 63) u100 100) u120 120) u127 127),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2044,Z7240,Z2044,Z2044⟩,Z3351⟩,⟨⟨Z499,(R Z5200 u103 103),Z499,Z499⟩,⟨Z1353,Z6102,Z1353,Z1353⟩,⟨(R u44 Z2255 44),Z7490,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3651⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5362 u63 63) u127 127),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z1463 u124 124),(R Z6446 u64 64),(R Z1463 u124 124),(R Z1463 u124 124)⟩,(R u113 Z2514 113),Z4258⟩⟩,⟨⟨⟨Z163,(R (R Z4812 u63 63) u127 127),Z163,Z163⟩,⟨(R u24 Z1001 24),(R (R (R Z5616 u63 63) u100 100) u127 127),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1825,Z6858,Z1825,Z1825⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z348 u103 103),(R (R Z5046 u63 63) u127 127),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u24 Z1203 24),(R (R (R (R Z5834 u63 63) u103 103) u120 120) u127 127),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u45 Z2090 45),(R (R Z7403 u16 16) u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,Z3451⟩,⟨⟨Z524,(R Z5231 u120 120),Z524,Z524⟩,⟨Z1389,Z6182,Z1389,Z1389⟩,⟨(R u109 Z2319 109),Z7607,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3739⟩,⟨⟨(R Z745 u16 16),(R Z5408 u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1501 29),Z6582,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2549 113),(R Z4340 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4374,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z767,(R Z5422 u102 102),Z767,Z767⟩,⟨(R u93 Z1528 93),Z6606,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2557 113)⟩,⟨⟨Z172,(R Z4822 u120 120),Z172,Z172⟩,⟨(R u24 Z1006 24),(R (R Z5646 u63 63) u127 127),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1830,Z6874,Z1830,Z1830⟩,(R u113 Z2939 113)⟩,⟨⟨Z353,Z5068,Z353,Z353⟩,⟨(R u24 Z1208 24),(R Z5853 u120 120),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u109 Z2122 109),(R (R Z7412 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3460⟩,⟨⟨Z539,(R Z5254 u120 120),Z539,Z539⟩,⟨Z1395,Z6210,Z1395,Z1395⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z7691 u98 98),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4550 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z906,(R (R Z5473 u102 102) u103 103),Z906,Z906⟩,⟨(R u93 Z1580 93),Z6734,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2613 113)⟩,⟨⟨Z218,(R Z4876 u103 103),Z218,Z218⟩,⟨(R Z1038 u88 88),(R Z5718 u102 102),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1942,(R (R Z7069 u16 16) u80 80),Z1942,Z1942⟩,(R u60 Z3054 60)⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z5133,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1254,Z5974,Z1254,Z1254⟩,⟨Z2189,(R (R (R Z7445 u16 16) u80 80) u98 98),Z2189,Z2189⟩,Z3546⟩,⟨⟨Z561,(R (R Z5297 u63 63) u127 127),Z561,Z561⟩,⟨Z1419,(R (R (R Z6311 u16 16) u80 80) u98 98),Z1419,Z1419⟩,⟨(R u45 Z2386 45),(R (R Z7740 u64 64) u98 98),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4718 u63 63) u120 120) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z959,Z5526,Z959,Z959⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6787 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2682 49)⟩,⟨⟨Z281,(R Z4957 u102 102),Z281,Z281⟩,⟨Z1114,(R (R (R Z5753 u100 100) u102 102) u103 103),Z1114,Z1114⟩,⟨Z2032,(R Z7151 u64 64),Z2032,Z2032⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨Z475,Z5173,Z475,Z475⟩,⟨Z1331,Z6046,Z1331,Z1331⟩,⟨Z2241,(R (R (R Z7467 u16 16) u64 64) u80 80),Z2241,Z2241⟩,Z3619⟩,⟨⟨Z594,Z5333,Z594,Z594⟩,⟨Z1442,Z6386,Z1442,Z1442⟩,⟨(R u49 Z2497 49),Z7806,(R u49 Z2497 49),(R u49 Z2497 49)⟩,(R Z4158 u103 103)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4784,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z989,(R Z5573 u120 120),Z989,Z989⟩,⟨Z1811,(R Z6839 u98 98),Z1811,Z1811⟩,(R (R Z2835 u120 120) u127 127)⟩,⟨⟨Z320,(R (R Z5013 u100 100) u103 103),Z320,Z320⟩,⟨Z1187,(R (R (R Z5801 u63 63) u102 102) u127 127),Z1187,Z1187⟩,⟨Z2049,(R (R Z7305 u16 16) u80 80),Z2049,Z2049⟩,Z3366⟩,⟨⟨Z504,(R (R Z5207 u63 63) u127 127),Z504,Z504⟩,⟨Z1358,Z6126,Z1358,Z1358⟩,⟨(R u44 Z2260 44),(R Z7526 u98 98),(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3680⟩,⟨⟨Z671,(R (R (R Z5381 u63 63) u100 100) u127 127),Z671,Z671⟩,⟨(R u93 Z1484 93),Z6518,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2519 113),(R Z4280 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4388 u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z774 u80 80),(R Z5434 u102 102),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1532 93),Z6622,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2578 49)⟩,⟨⟨Z179,(R Z4840 u102 102),Z179,Z179⟩,⟨Z1017,(R (R Z5662 u63 63) u127 127),Z1017,Z1017⟩,⟨Z1834,(R (R Z6932 u16 16) u80 80),Z1834,Z1834⟩,(R u126 Z2978 126)⟩,⟨⟨(R u24 Z363 24),Z5083,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u24 Z1213 24),Z5875,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2145,(R (R Z7419 u16 16) u80 80),Z2145,Z2145⟩,Z3467⟩,⟨⟨Z544,Z5263,Z544,Z544⟩,⟨Z1407,Z6242,Z1407,Z1407⟩,⟨(R u45 Z2333 45),Z7706,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4560 u100 100) u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z921,(R (R (R Z5480 u63 63) u102 102) u127 127),Z921,Z921⟩,⟨(R u93 Z1591 93),(R (R Z6749 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2617 113)⟩,⟨⟨(R u65 Z232 65),(R (R Z4893 u63 63) u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1070 93),(R Z5726 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1983,(R (R Z7074 u16 16) u80 80),Z1983,Z1983⟩,(R u60 (R u44 Z3062 44) 60)⟩,⟨⟨Z429,Z5143,Z429,Z429⟩,⟨(R u93 Z1287 93),Z5994,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2204,(R (R (R Z7450 u16 16) u80 80) u98 98),Z2204,Z2204⟩,Z3564⟩,⟨⟨Z565,(R (R (R Z5309 u63 63) u120 120) u127 127),Z565,Z565⟩,⟨(R u60 Z1423 60),(R (R Z6330 u16 16) u80 80),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2409 109),(R Z7745 u98 98),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3992⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4740,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z968,Z5537,Z968,Z968⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6797,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2726 113)⟩,⟨⟨Z290,Z4972,Z290,Z290⟩,⟨Z1140,(R (R (R Z5764 u100 100) u103 103) u120 120),Z1140,Z1140⟩,⟨Z2036,(R (R Z7191 u16 16) u80 80),Z2036,Z2036⟩,Z3318⟩,⟨⟨Z489,(R (R Z5182 u63 63) u127 127),Z489,Z489⟩,⟨Z1342,Z6066,Z1342,Z1342⟩,⟨(R u60 (R u44 Z2248 44) 60),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,Z3635⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z5339 u63 63) u127 127),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1450,Z6414,Z1450,Z1450⟩,⟨(R u113 Z2507 113),(R Z7839 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z4196⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4799,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z994 24),(R (R (R Z5583 u63 63) u120 120) u127 127),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1817 u103 103),(R Z6845 u98 98),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u24 Z2844 24)⟩,⟨⟨Z329,(R (R (R Z5020 u63 63) u100 100) u127 127),Z329,Z329⟩,⟨(R Z1195 u88 88),(R (R Z5807 u102 102) u120 120),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R (R (R Z2077 u100 100) u102 102) u103 103) u120 120),Z7351,(R (R (R (R Z2077 u100 100) u102 102) u103 103) u120 120),(R (R (R (R Z2077 u100 100) u102 102) u103 103) u120 120)⟩,Z3382⟩,⟨⟨Z509,(R Z5213 u102 102),Z509,Z509⟩,⟨Z1368,Z6146,Z1368,Z1368⟩,⟨(R u45 Z2304 45),Z7582,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3689⟩,⟨⟨Z696,(R (R (R Z5396 u63 63) u103 103) u127 127),Z696,Z696⟩,⟨(R u93 Z1489 93),(R Z6550 u98 98),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2525 49),Z4316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4406 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5445 u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z6666,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,(R u49 Z2589 49)⟩,⟨⟨(R Z189 u100 100),(R (R Z4859 u100 100) u102 102),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1024,(R (R (R Z5686 u63 63) u103 103) u127 127),Z1024,Z1024⟩,⟨(R u44 Z1838 44),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R Z2996 u124 124)⟩,⟨⟨(R Z375 u16 16),Z5096,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u24 Z1217 24),Z5919,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2156,(R (R Z7435 u16 16) u80 80),Z2156,Z2156⟩,Z3495⟩,⟨⟨Z548,(R (R Z5269 u100 100) u103 103),Z548,Z548⟩,⟨Z1411,Z6270,Z1411,Z1411⟩,⟨(R u109 Z2356 109),Z7720,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4606 u102 102) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z930,(R Z5495 u120 120),Z930,Z930⟩,⟨(R (R Z1629 u16 16) u64 64),Z6770,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u60 Z2648 60)⟩,⟨⟨Z247,Z4910,Z247,Z247⟩,⟨(R u93 Z1083 93),Z5733,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1990,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1990,Z1990⟩,(R u60 (R u44 Z3072 44) 60)⟩,⟨⟨(R u65 Z446 65),(R (R Z5157 u102 102) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1304,Z6014,Z1304,Z1304⟩,⟨Z2230,(R (R Z7455 u16 16) u80 80),Z2230,Z2230⟩,Z3575⟩,⟨⟨Z573,(R Z5319 u103 103),Z573,Z573⟩,⟨Z1427,(R (R Z6343 u16 16) u80 80),Z1427,Z1427⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7765 u64 64) u98 98),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R (R Z4047 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4753,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z972,(R (R (R Z5550 u63 63) u100 100) u127 127),Z972,Z972⟩,⟨Z1729,Z6809,Z1729,Z1729⟩,Z2750⟩,⟨⟨(R Z297 u102 102),Z4991,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1145 u88 88),(R (R (R Z5773 u63 63) u100 100) u127 127),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2041,(R (R Z7199 u16 16) u80 80),Z2041,Z2041⟩,Z3328⟩,⟨⟨Z496,Z5193,Z496,Z496⟩,⟨Z1347,Z6086,Z1347,Z1347⟩,⟨(R u60 (R u44 Z2252 44) 60),(R (R Z7486 u16 16) u80 80),(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,Z3644⟩,⟨⟨Z618,(R (R Z5351 u63 63) u127 127),Z618,Z618⟩,⟨Z1460,Z6434,Z1460,Z1460⟩,(R u113 Z2511 113),(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨Z158,(R Z4804 u102 102),Z158,Z158⟩,⟨Z998,(R (R Z5597 u63 63) u127 127),Z998,Z998⟩,⟨Z1822,Z6853,Z1822,Z1822⟩,(R u24 Z2856 24)⟩,⟨⟨Z340,Z5036,Z340,Z340⟩,⟨(R Z1199 u88 88),(R (R (R Z5827 u63 63) u103 103) u127 127),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),Z7393,(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,Z3393⟩,⟨⟨Z518,(R Z5227 u103 103),Z518,Z518⟩,⟨Z1381,Z6170,Z1381,Z1381⟩,⟨(R u109 Z2315 109),Z7597,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3733⟩,⟨⟨(R Z721 u80 80),Z5403,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1494 93),(R (R Z6566 u64 64) u98 98),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2530 49),(R Z4333 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4470,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z883,Z5459,Z883,Z883⟩,⟨(R u29 Z1556 29),(R Z6698 u64 64),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2603 113)⟩,⟨⟨(R Z193 u100 100),(R (R (R Z4867 u63 63) u100 100) u127 127),(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1031,(R (R Z5701 u63 63) u127 127),Z1031,Z1031⟩,⟨Z1931,(R Z6999 u98 98),Z1931,Z1931⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z392,(R Z5111 u120 120),Z392,Z392⟩,⟨(R u24 Z1221 24),Z5954,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R Z2185 u108 108),(R (R Z7441 u16 16) u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3501⟩,⟨⟨Z556,(R Z5287 u103 103),Z556,Z556⟩,⟨Z1415,(R (R Z6294 u16 16) u80 80),Z1415,Z1415⟩,⟨(R u109 Z2362 109),(R Z7735 u98 98),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4647 u63 63) u103 103) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z934,(R (R (R Z5505 u63 63) u120 120) u127 127),Z934,Z934⟩,⟨(R Z1655 u80 80),(R (R Z6782 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R (R Z2677 u100 100) u120 120)⟩,⟨⟨Z267,Z4941,Z267,Z267⟩,⟨(R u24 Z1106 24),(R (R Z5742 u63 63) u127 127),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1999,(R Z7133 u98 98),Z1999,Z1999⟩,(R u126 Z3198 126)⟩,⟨⟨Z459,(R (R (R Z5164 u63 63) u102 102) u127 127),Z459,Z459⟩,⟨Z1327,Z6030,Z1327,Z1327⟩,⟨(R Z2237 u108 108),(R (R (R Z7460 u16 16) u64 64) u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3613⟩,⟨⟨(R u44 Z580 44),(R Z5323 u120 120),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u60 Z1432 60),(R Z6362 u98 98),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R (R Z2484 u80 80) u108 108),Z7774,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z4122⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4772,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z984,(R (R (R Z5565 u63 63) u103 103) u127 127),Z984,Z984⟩,⟨Z1765,(R Z6817 u64 64),Z1765,Z1765⟩,(R (R Z2783 u102 102) u120 120)⟩,⟨⟨Z308,Z5005,Z308,Z308⟩,⟨(R u24 Z1155 24),(R (R Z5791 u102 102) u103 103),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2045,Z7288,Z2045,Z2045⟩,Z3352⟩,⟨⟨Z500,Z5201,Z500,Z500⟩,⟨Z1354,Z6106,Z1354,Z1354⟩,⟨(R u60 (R u44 Z2256 44) 60),Z7495,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,Z3671⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5368,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1464 u124 124),(R Z6494 u98 98),(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R u113 Z2515 113),Z4265⟩⟩,⟨⟨⟨Z164,Z4815,Z164,Z164⟩,⟨(R u24 Z1002 24),(R (R (R Z5624 u63 63) u102 102) u127 127),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u44 Z1826 44),Z6859,(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z349 u103 103),(R Z5047 u120 120),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u24 Z1204 24),(R (R Z5842 u63 63) u127 127),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u109 Z2110 109),(R (R Z7405 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3452⟩,⟨⟨Z525,(R (R Z5234 u63 63) u127 127),Z525,Z525⟩,⟨Z1390,Z6190,Z1390,Z1390⟩,⟨(R u109 Z2321 109),Z7608,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3741⟩,⟨⟨(R Z746 u16 16),(R (R Z5411 u63 63) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1503 29),Z6586,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2550 113),(R Z4354 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4378,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z771 u80 80),(R Z5423 u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1529 93),Z6610,(R u93 Z1529 93),(R u93 Z1529 93)⟩,Z2575⟩,⟨⟨Z173,(R (R Z4825 u63 63) u127 127),Z173,Z173⟩,⟨(R u24 Z1007 24),(R (R (R Z5649 u63 63) u120 120) u127 127),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1831,Z6875,Z1831,Z1831⟩,(R Z2942 u125 125)⟩,⟨⟨Z354,(R (R Z5072 u63 63) u127 127),Z354,Z354⟩,⟨(R u24 Z1209 24),(R (R Z5856 u63 63) u127 127),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u109 Z2128 109),(R (R (R Z7413 u16 16) u80 80) u98 98),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3462⟩,⟨⟨Z541,(R (R Z5257 u63 63) u127 127),Z541,Z541⟩,⟨Z1400,Z6218,Z1400,Z1400⟩,⟨Z2329,(R Z7693 u98 98),Z2329,Z2329⟩,Z3763⟩⟩,⟨⟨⟨Z35,(R (R Z4551 u63 63) u127 127),Z35,Z35⟩,⟨Z907,(R Z5474 u102 102),Z907,Z907⟩,⟨(R u93 Z1581 93),Z6743,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2614 113)⟩,⟨⟨(R u65 Z221 65),(R Z4878 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1040 u88 88),(R Z5720 u102 102),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1943,(R (R Z7071 u16 16) u80 80),Z1943,Z1943⟩,(R u60 (R u44 Z3055 44) 60)⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z5137 u63 63) u127 127),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u29 Z1255 29),Z5978,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 Z2197 44),(R (R (R Z7447 u16 16) u80 80) u98 98),(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3547⟩,⟨⟨Z562,(R Z5299 u120 120),Z562,Z562⟩,⟨(R u60 Z1420 60),(R (R Z6314 u16 16) u80 80),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2393 45),(R Z7742 u98 98),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3868⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R (R Z4719 u63 63) u120 120) u127 127),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z960,Z5527,Z960,Z960⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6790 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2708 113)⟩,⟨⟨Z284,(R (R Z4965 u63 63) u127 127),Z284,Z284⟩,⟨Z1127,(R (R (R Z5757 u100 100) u102 102) u120 120),Z1127,Z1127⟩,⟨Z2033,(R Z7162 u64 64),Z2033,Z2033⟩,(R u126 Z3306 126)⟩,⟨⟨Z478,(R Z5174 u120 120),Z478,Z478⟩,⟨Z1335,Z6050,Z1335,Z1335⟩,⟨(R u44 Z2243 44),(R (R Z7475 u16 16) u80 80),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3620⟩,⟨⟨Z599,Z5334,Z599,Z599⟩,⟨Z1444,Z6390,Z1444,Z1444⟩,⟨(R u49 Z2498 49),Z7808,(R u49 Z2498 49),(R u49 Z2498 49)⟩,(R Z4174 u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4785,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z990 24),(R (R Z5576 u63 63) u127 127),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z6840 u98 98),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z321,(R Z5014 u100 100),Z321,Z321⟩,⟨Z1191,(R Z5802 u102 102),Z1191,Z1191⟩,⟨Z2050,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2050,Z2050⟩,Z3373⟩,⟨⟨Z506,Z5208,Z506,Z506⟩,⟨Z1359,(R Z6130 u98 98),Z1359,Z1359⟩,⟨(R u60 (R u44 Z2261 44) 60),(R Z7527 u98 98),(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,Z3682⟩,⟨⟨(R Z693 u16 16),(R Z5385 u102 102),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1485 93),(R Z6534 u98 98),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2521 113),(R Z4298 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4390 u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z776,(R Z5435 u103 103),Z776,Z776⟩,⟨(R u126 (R u93 Z1533 93) 126),Z6654,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,(R u49 Z2579 49)⟩,⟨⟨Z181,(R (R Z4848 u63 63) u127 127),Z181,Z181⟩,⟨Z1018,(R (R (R Z5671 u63 63) u100 100) u127 127),Z1018,Z1018⟩,⟨(R u44 Z1835 44),(R (R Z6938 u16 16) u80 80),(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R u126 Z2979 126)⟩,⟨⟨(R u24 Z365 24),(R (R Z5087 u63 63) u127 127),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1214 24),Z5879,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u44 Z2150 44),(R (R Z7421 u16 16) u80 80),(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3488⟩,⟨⟨Z545,(R Z5264 u120 120),Z545,Z545⟩,⟨Z1408,(R Z6254 u98 98),Z1408,Z1408⟩,⟨(R u45 Z2334 45),Z7707,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4586 u63 63) u100 100) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z923,(R (R Z5484 u103 103) u120 120),Z923,Z923⟩,⟨(R u93 Z1593 93),(R (R Z6764 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u60 Z2645 60)⟩,⟨⟨(R u65 Z233 65),(R Z4894 u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1076 93),(R Z5727 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1984,(R (R Z7076 u16 16) u80 80),Z1984,Z1984⟩,(R u60 (R u44 Z3066 44) 60)⟩,⟨⟨(R u65 Z434 65),(R (R Z5147 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1292 93),Z5998,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2207,(R (R (R Z7451 u16 16) u80 80) u98 98),Z2207,Z2207⟩,Z3566⟩,⟨⟨Z567,Z5313,Z567,Z567⟩,⟨Z1424,(R (R Z6334 u16 16) u80 80),Z1424,Z1424⟩,⟨(R u109 Z2412 109),(R Z7746 u98 98),(R u109 Z2412 109),(R u109 Z2412 109)⟩,(R Z4013 u102 102)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4741 u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z969,(R (R Z5541 u63 63) u127 127),Z969,Z969⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6801,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2731 u125 125)⟩,⟨⟨Z294,(R (R Z4978 u63 63) u127 127),Z294,Z294⟩,⟨(R Z1142 u88 88),(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2038,(R (R (R Z7192 u16 16) u80 80) u98 98),Z2038,Z2038⟩,Z3319⟩,⟨⟨Z491,(R Z5183 u120 120),Z491,Z491⟩,⟨Z1343,Z6070,Z1343,Z1343⟩,⟨(R u44 Z2249 44),(R (R Z7481 u16 16) u80 80),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3639⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5340,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1451,Z6418,Z1451,Z1451⟩,⟨(R u113 Z2508 113),Z7840,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z4198⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4800,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z995 24),Z5587,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1819,(R (R Z6847 u64 64) u98 98),Z1819,Z1819⟩,(R u24 Z2847 24)⟩,⟨⟨Z331,(R Z5024 u102 102),Z331,Z331⟩,⟨(R Z1196 u88 88),(R (R (R Z5810 u63 63) u102 102) u127 127),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),(R Z7354 u98 98),(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,Z3384⟩,⟨⟨Z510,(R Z5218 u120 120),Z510,Z510⟩,⟨Z1374,Z6154,Z1374,Z1374⟩,⟨(R u45 Z2312 45),(R Z7588 u98 98),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3690⟩,⟨⟨(R Z718 u80 80),Z5397,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1490 93),(R Z6554 u98 98),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2526 49),Z4326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4407 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5448,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1553,Z6674,Z1553,Z1553⟩,(R u49 Z2590 49)⟩,⟨⟨(R Z190 u100 100),(R (R Z4860 u100 100) u103 103),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1025,(R (R Z5692 u63 63) u127 127),Z1025,Z1025⟩,⟨(R u45 Z1873 45),(R Z6949 u98 98),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u60 Z3009 60)⟩,⟨⟨Z380,(R (R Z5101 u63 63) u127 127),Z380,Z380⟩,⟨(R u24 Z1218 24),Z5923,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2172,(R (R Z7436 u16 16) u80 80),Z2172,Z2172⟩,Z3496⟩,⟨⟨Z550,(R (R (R Z5276 u63 63) u100 100) u127 127),Z550,Z550⟩,⟨Z1412,Z6278,Z1412,Z1412⟩,⟨(R u126 (R u109 Z2358 109) 126),Z7721,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4618 u63 63) u102 102) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z931,(R (R Z5498 u63 63) u127 127),Z931,Z931⟩,⟨Z1639,Z6774,Z1639,Z1639⟩,Z2651⟩,⟨⟨Z261,(R Z4917 u120 120),Z261,Z261⟩,⟨Z1091,(R Z5734 u120 120),Z1091,Z1091⟩,⟨Z1994,Z7082,Z1994,Z1994⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u65 Z447 65),(R Z5158 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1307,Z6018,Z1307,Z1307⟩,⟨Z2232,(R (R Z7456 u16 16) u80 80),Z2232,Z2232⟩,Z3589⟩,⟨⟨(R u44 Z574 44),Z5320,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u60 Z1429 60),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2469,Z7771,Z2469,Z2469⟩,Z4066⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4758 u100 100),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z979,(R (R (R Z5558 u63 63) u102 102) u127 127),Z979,Z979⟩,⟨Z1735,Z6810,Z1735,Z1735⟩,Z2757⟩,⟨⟨(R Z298 u102 102),(R Z4992 u100 100),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1147 u88 88),(R (R (R Z5778 u63 63) u100 100) u127 127),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2042,(R (R Z7200 u16 16) u80 80),Z2042,Z2042⟩,Z3335⟩,⟨⟨Z497,Z5194,Z497,Z497⟩,⟨Z1348,Z6090,Z1348,Z1348⟩,⟨(R u44 Z2253 44),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3645⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5352,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1461 u124 124),Z6438,(R Z1461 u124 124),(R Z1461 u124 124)⟩,(R u113 Z2512 113),Z4254⟩⟩,⟨⟨⟨Z159,(R Z4805 u103 103),Z159,Z159⟩,⟨Z999,(R (R Z5607 u63 63) u127 127),Z999,Z999⟩,⟨(R u44 Z1823 44),(R Z6855 u64 64),(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u24 Z2859 24)⟩,⟨⟨Z343,(R Z5038 u120 120),Z343,Z343⟩,⟨Z1200,(R (R Z5828 u103 103) u120 120),Z1200,Z1200⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R Z7398 u16 16) u80 80),(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,Z3410⟩,⟨⟨Z519,Z5229,Z519,Z519⟩,⟨Z1383,(R (R Z6174 u16 16) u80 80),Z1383,Z1383⟩,⟨(R u109 Z2317 109),Z7599,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3735⟩,⟨⟨Z722,(R Z5404 u120 120),Z722,Z722⟩,⟨(R u93 Z1496 93),Z6570,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2531 49),(R Z4334 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4510 u63 63) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z894,(R (R Z5463 u63 63) u127 127),Z894,Z894⟩,⟨(R u29 Z1564 29),(R Z6710 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2604 113)⟩,⟨⟨Z194,(R Z4871 u102 102),Z194,Z194⟩,⟨Z1035,(R (R (R Z5704 u63 63) u120 120) u127 127),Z1035,Z1035⟩,⟨Z1936,Z7001,Z1936,Z1936⟩,(R Z3049 u124 124)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z5114 u63 63) u127 127),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u24 Z1224 24),Z5958,(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨(R (R Z2186 u98 98) u108 108),(R (R Z7442 u16 16) u80 80),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,Z3505⟩,⟨⟨Z557,(R (R (R Z5291 u63 63) u103 103) u127 127),Z557,Z557⟩,⟨Z1416,(R (R Z6298 u16 16) u80 80),Z1416,Z1416⟩,⟨(R u126 (R u109 Z2365 109) 126),(R Z7736 u98 98),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4670 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z936,(R Z5517 u120 120),Z936,Z936⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R (R Z6783 u16 16) u80 80) u98 98),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R (R Z2678 u100 100) u124 124)⟩,⟨⟨Z270,Z4945,Z270,Z270⟩,⟨(R u24 Z1107 24),(R Z5743 u120 120),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2001,Z7137,Z2001,Z2001⟩,(R u126 (R Z3206 u125 125) 126)⟩,⟨⟨Z465,(R (R Z5168 u103 103) u120 120),Z465,Z465⟩,⟨Z1328,Z6034,Z1328,Z1328⟩,⟨(R Z2238 u108 108),(R (R Z7462 u16 16) u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3614⟩,⟨⟨(R u44 Z581 44),(R Z5330 u100 100),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u60 Z1433 60),Z6366,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R (R Z2486 u80 80) u108 108),Z7785,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z4132⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4774 u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z985,Z5567,Z985,Z985⟩,⟨Z1770,(R Z6829 u98 98),Z1770,Z1770⟩,Z2787⟩,⟨⟨Z309,Z5007,Z309,Z309⟩,⟨(R u24 Z1158 24),(R (R (R Z5792 u102 102) u103 103) u120 120),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2046,(R (R Z7296 u16 16) u80 80),Z2046,Z2046⟩,Z3353⟩,⟨⟨Z501,Z5202,Z501,Z501⟩,⟨Z1355,(R (R Z6110 u16 16) u80 80),Z1355,Z1355⟩,⟨(R u44 Z2257 44),(R Z7500 u64 64),(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3672⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5373 u100 100) u102 102),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1465 u124 124),Z6498,(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R u113 Z2516 113),Z4266⟩⟩,⟨⟨⟨Z165,(R Z4816 u100 100),Z165,Z165⟩,⟨Z1003,(R (R (R Z5631 u63 63) u103 103) u127 127),Z1003,Z1003⟩,⟨(R u44 Z1827 44),Z6860,(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z350 u103 103),(R (R Z5050 u63 63) u127 127),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u24 Z1205 24),(R Z5843 u120 120),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u109 Z2115 109),(R (R Z7406 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3454⟩,⟨⟨Z528,(R (R Z5246 u63 63) u127 127),Z528,Z528⟩,⟨Z1391,(R Z6194 u98 98),Z1391,Z1391⟩,⟨(R u109 Z2322 109),Z7628,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3756⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5414 u63 63) u120 120) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1506 29),Z6590,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2552 113),(R Z4356 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4384 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z772 u80 80),Z5424,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6614,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,(R u49 Z2576 49)⟩,⟨⟨Z175,(R (R Z4837 u63 63) u127 127),Z175,Z175⟩,⟨(R u24 Z1008 24),Z5656,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u44 Z1832 44),Z6879,(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z2946⟩,⟨⟨(R u24 Z356 24),Z5075,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 Z1210 24),(R (R (R Z5859 u63 63) u120 120) u127 127),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2133,(R (R Z7415 u16 16) u80 80),Z2133,Z2133⟩,Z3463⟩,⟨⟨Z542,Z5261,Z542,Z542⟩,⟨Z1402,(R (R Z6234 u16 16) u80 80),Z1402,Z1402⟩,⟨(R u45 Z2330 45),Z7697,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4556 u100 100) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z908,(R Z5475 u102 102),Z908,Z908⟩,⟨(R u93 Z1582 93),Z6745,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2615 113)⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4882 u63 63) u103 103) u127 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1041 u88 88),(R (R (R Z5724 u63 63) u102 102) u127 127),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1946,(R (R (R Z7072 u16 16) u80 80) u98 98),Z1946,Z1946⟩,(R u60 Z3056 60)⟩,⟨⟨Z406,Z5141,Z406,Z406⟩,⟨(R u93 Z1281 93),Z5986,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2198 44),(R (R (R Z7448 u16 16) u80 80) u98 98),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3550⟩,⟨⟨Z563,(R (R Z5302 u63 63) u127 127),Z563,Z563⟩,⟨Z1421,(R (R Z6318 u16 16) u80 80),Z1421,Z1421⟩,⟨(R u45 Z2395 45),(R Z7743 u98 98),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3875⟩⟩,⟨⟨⟨Z88,Z4736,Z88,Z88⟩,⟨Z962,(R (R Z5531 u63 63) u127 127),Z962,Z962⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6791 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2713 113)⟩,⟨⟨Z285,Z4968,Z285,Z285⟩,⟨Z1128,(R (R (R (R Z5760 u63 63) u100 100) u102 102) u127 127),Z1128,Z1128⟩,⟨Z2034,(R (R Z7173 u16 16) u80 80),Z2034,Z2034⟩,(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨⟨Z486,(R (R Z5177 u63 63) u127 127),Z486,Z486⟩,⟨Z1336,Z6058,Z1336,Z1336⟩,⟨(R u60 (R u44 Z2245 44) 60),(R (R Z7476 u16 16) u80 80),(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,Z3632⟩,⟨⟨Z605,Z5335,Z605,Z605⟩,⟨Z1445,Z6394,Z1445,Z1445⟩,⟨(R u49 Z2505 49),Z7809,(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R (R Z4186 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4791 u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z992,(R Z5577 u120 120),Z992,Z992⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z6842 u98 98),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,(R (R (R Z2837 u103 103) u120 120) u127 127)⟩,⟨⟨Z323,(R Z5015 u100 100),Z323,Z323⟩,⟨Z1192,(R (R Z5803 u102 102) u120 120),Z1192,Z1192⟩,⟨Z2053,Z7323,Z2053,Z2053⟩,Z3375⟩,⟨⟨Z507,Z5209,Z507,Z507⟩,⟨Z1360,Z6134,Z1360,Z1360⟩,⟨(R u60 (R u44 Z2262 44) 60),Z7535,(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,Z3684⟩,⟨⟨(R Z694 u16 16),(R Z5392 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1486 93),(R Z6538 u98 98),(R u93 Z1486 93),(R u93 Z1486 93)⟩,Z2522,(R (R Z4310 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4392 u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5436,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1534 93),Z6658,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2587 49)⟩,⟨⟨Z184,(R Z4855 u120 120),Z184,Z184⟩,⟨Z1019,(R Z5674 u102 102),Z1019,Z1019⟩,⟨(R u44 Z1836 44),(R (R Z6941 u16 16) u80 80),(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R u126 Z2990 126)⟩,⟨⟨(R u24 Z369 24),Z5089,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u24 Z1215 24),Z5883,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u44 Z2151 44),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3489⟩,⟨⟨Z546,(R (R Z5267 u63 63) u127 127),Z546,Z546⟩,⟨Z1409,Z6258,Z1409,Z1409⟩,⟨(R u45 Z2336 45),Z7708,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4587 u63 63) u100 100) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z926,(R (R (R Z5487 u63 63) u103 103) u127 127),Z926,Z926⟩,⟨(R Z1604 u127 127),Z6766,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u60 Z2646 60)⟩,⟨⟨(R u65 Z239 65),(R (R Z4897 u63 63) u127 127),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1077 93),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1987,(R (R Z7078 u16 16) u80 80),Z1987,Z1987⟩,(R u60 Z3067 60)⟩,⟨⟨(R u65 Z440 65),(R (R Z5148 u100 100) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1293 93),Z6006,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2209,(R (R (R (R Z7452 u16 16) u64 64) u80 80) u98 98),Z2209,Z2209⟩,Z3572⟩,⟨⟨Z568,(R Z5317 u100 100),Z568,Z568⟩,⟨Z1425,(R (R Z6341 u16 16) u80 80),Z1425,Z1425⟩,⟨(R u109 Z2421 109),(R Z7755 u98 98),(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R Z4016 u102 102)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4744,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z970,(R (R Z5543 u100 100) u103 103),Z970,Z970⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6805 u64 64),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2734⟩,⟨⟨(R Z295 u102 102),Z4979,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1143 u88 88),(R Z5768 u100 100),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2039,(R (R Z7194 u16 16) u80 80),Z2039,Z2039⟩,Z3320⟩,⟨⟨Z492,(R (R Z5186 u63 63) u127 127),Z492,Z492⟩,⟨Z1344,Z6078,Z1344,Z1344⟩,⟨(R u60 (R u44 Z2250 44) 60),(R (R Z7484 u16 16) u80 80),(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,Z3641⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5341,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1453,Z6426,Z1453,Z1453⟩,⟨(R u113 Z2509 113),(R Z7851 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z4206⟩⟩,⟨⟨⟨Z139,Z4802,Z139,Z139⟩,⟨(R u24 Z996 24),Z5592,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u44 Z1820 44),Z6848,(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u24 Z2850 24)⟩,⟨⟨Z332,(R (R (R Z5028 u63 63) u102 102) u127 127),Z332,Z332⟩,⟨(R Z1197 u88 88),(R (R (R (R Z5813 u63 63) u102 102) u120 120) u127 127),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R (R (R Z2079 u100 100) u102 102) u103 103) u120 120),Z7364,(R (R (R (R Z2079 u100 100) u102 102) u103 103) u120 120),(R (R (R (R Z2079 u100 100) u102 102) u103 103) u120 120)⟩,Z3385⟩,⟨⟨Z511,(R (R Z5221 u63 63) u127 127),Z511,Z511⟩,⟨Z1377,Z6155,Z1377,Z1377⟩,⟨(R u109 Z2313 109),(R Z7589 u98 98),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3691⟩,⟨⟨(R Z719 u80 80),Z5398,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1491 93),(R Z6558 u98 98),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2528 49),(R Z4330 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4418 u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5453 u63 63) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1554 29),Z6690,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2591 49)⟩,⟨⟨(R Z191 u100 100),(R Z4861 u100 100),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1029,Z5693,Z1029,Z1029⟩,⟨(R u45 Z1886 45),(R Z6996 u98 98),(R u45 Z1886 45),(R u45 Z1886 45)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z383,Z5103,Z383,Z383⟩,⟨(R u24 Z1219 24),Z5939,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R (R Z2183 u98 98) u108 108),(R (R Z7438 u16 16) u80 80),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,Z3498⟩,⟨⟨Z551,(R (R (R Z5284 u63 63) u102 102) u127 127),Z551,Z551⟩,⟨Z1413,Z6282,Z1413,Z1413⟩,⟨(R u109 Z2359 109),Z7730,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4619 u63 63) u102 102) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z932,(R Z5499 u120 120),Z932,Z932⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z6779 u16 16) u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R (R (R Z2675 u100 100) u120 120) u124 124)⟩,⟨⟨Z262,Z4939,Z262,Z262⟩,⟨Z1095,(R (R Z5737 u63 63) u127 127),Z1095,Z1095⟩,⟨Z1995,Z7099,Z1995,Z1995⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u65 Z452 65),(R Z5159 u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1321,Z6022,Z1321,Z1321⟩,⟨Z2235,(R (R Z7457 u16 16) u80 80),Z2235,Z2235⟩,Z3591⟩,⟨⟨(R u44 Z575 44),Z5321,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨Z1430,Z6350,Z1430,Z1430⟩,⟨Z2475,Z7772,Z2475,Z2475⟩,(R (R Z4118 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4767 u63 63) u127 127),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z981,(R Z5560 u103 103),Z981,Z981⟩,⟨Z1736,Z6813,Z1736,Z1736⟩,(R u126 Z2769 126)⟩,⟨⟨(R Z299 u102 102),Z4997,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1148,(R (R (R Z5782 u63 63) u100 100) u127 127),Z1148,Z1148⟩,⟨Z2043,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2043,Z2043⟩,Z3339⟩,⟨⟨Z498,(R Z5198 u100 100),Z498,Z498⟩,⟨Z1349,Z6094,Z1349,Z1349⟩,⟨(R u60 (R u44 Z2254 44) 60),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,Z3649⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5358,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1462 u124 124),Z6442,(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u113 Z2513 113),Z4256⟩⟩,⟨⟨⟨Z162,(R Z4809 u120 120),Z162,Z162⟩,⟨(R u24 Z1000 24),(R Z5610 u100 100),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1824,Z6857,Z1824,Z1824⟩,Z2893⟩,⟨⟨Z347,(R Z5043 u120 120),Z347,Z347⟩,⟨(R u24 Z1202 24),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u45 Z2084 45),(R (R (R Z7401 u16 16) u80 80) u98 98),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3422⟩,⟨⟨Z522,Z5230,Z522,Z522⟩,⟨Z1388,Z6178,Z1388,Z1388⟩,⟨(R u109 Z2318 109),Z7601,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3738⟩,⟨⟨Z724,(R (R Z5407 u63 63) u127 127),Z724,Z724⟩,⟨(R (R u93 Z1499 93) u125 125),Z6578,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u49 Z2532 49),(R Z4336 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4520 u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z904,(R (R Z5464 u100 100) u102 102),Z904,Z904⟩,⟨(R u29 Z1565 29),(R (R Z6716 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2605 113)⟩,⟨⟨(R u1 Z195 1),(R (R Z4872 u102 102) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1036 u88 88),(R Z5710 u100 100),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1937,Z7007,Z1937,Z1937⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R Z402 u88 88),(R (R Z5126 u63 63) u127 127),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u24 Z1225 24),Z5962,(R u24 Z1225 24),(R u24 Z1225 24)⟩,⟨(R Z2187 u98 98),(R (R (R Z7443 u16 16) u64 64) u80 80),(R Z2187 u98 98),(R Z2187 u98 98)⟩,Z3506⟩,⟨⟨Z559,Z5293,Z559,Z559⟩,⟨(R u60 Z1417 60),(R (R Z6306 u16 16) u80 80),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2383 45),(R Z7737 u98 98),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4691 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z941,(R (R Z5520 u63 63) u127 127),Z941,Z941⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z6784 u16 16) u80 80),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R (R (R Z2679 u100 100) u120 120) u124 124)⟩,⟨⟨Z275,Z4946,Z275,Z275⟩,⟨(R u24 Z1108 24),(R (R Z5746 u63 63) u127 127),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2030,Z7147,Z2030,Z2030⟩,(R u126 (R Z3207 u125 125) 126)⟩,⟨⟨Z471,(R (R (R Z5171 u63 63) u103 103) u127 127),Z471,Z471⟩,⟨Z1329,Z6038,Z1329,Z1329⟩,⟨(R Z2239 u108 108),(R (R Z7464 u16 16) u80 80),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3615⟩,⟨⟨(R u44 Z585 44),(R Z5331 u102 102),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1440,Z6378,Z1440,Z1440⟩,⟨(R (R Z2487 u80 80) u108 108),Z7791,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z4134⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4775 u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z986,(R Z5568 u120 120),Z986,Z986⟩,⟨Z1788,Z6831,Z1788,Z1788⟩,Z2797⟩,⟨⟨Z310,(R Z5008 u120 120),Z310,Z310⟩,⟨Z1160,(R (R (R (R Z5795 u63 63) u102 102) u103 103) u127 127),Z1160,Z1160⟩,⟨Z2047,(R (R Z7298 u16 16) u80 80),Z2047,Z2047⟩,Z3357⟩,⟨⟨Z502,Z5203,Z502,Z502⟩,⟨Z1356,Z6114,Z1356,Z1356⟩,⟨(R u60 (R u44 Z2258 44) 60),Z7516,(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,Z3675⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5374 u100 100) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1468 29),Z6502,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2517 113),(R Z4274 u100 100)⟩⟩,⟨⟨⟨Z166,(R Z4817 u102 102),Z166,Z166⟩,⟨Z1004,(R (R Z5637 u63 63) u127 127),Z1004,Z1004⟩,⟨Z1828,Z6861,Z1828,Z1828⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z351 u103 103),(R (R (R Z5053 u63 63) u120 120) u127 127),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u24 Z1206 24),(R (R Z5846 u63 63) u127 127),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u109 Z2116 109),(R (R Z7409 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3455⟩,⟨⟨Z531,Z5247,Z531,Z531⟩,⟨Z1393,Z6198,Z1393,Z1393⟩,⟨(R u109 Z2324 109),(R Z7629 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3758⟩,⟨⟨(R Z748 u16 16),Z5418,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1508 29),Z6594,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2553 113),(R (R Z4366 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23195 ok23195)
