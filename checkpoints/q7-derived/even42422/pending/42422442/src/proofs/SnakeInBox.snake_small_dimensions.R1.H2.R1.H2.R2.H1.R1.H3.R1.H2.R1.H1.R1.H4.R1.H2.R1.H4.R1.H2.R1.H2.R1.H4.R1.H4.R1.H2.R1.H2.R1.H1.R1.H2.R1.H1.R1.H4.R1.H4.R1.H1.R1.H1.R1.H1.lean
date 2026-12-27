import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s30038 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 8560118003799113007142) (lf 57349)) (node (lf 417827) (lf 6420223625954293252120) (lf 417827) (lf 417827)) (node (lf 8389107741) (lf 117659421818926) (lf 8389107741) (lf 8389107741)) (node (lf 141302345441489) (lf 1130533262130511942) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 9740061028098481635332) (lf 3178857) (lf 1071984269159415912) (lf 9740061028098481635332)) (node (lf 128104447385737) (lf 7895981168451274506268) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535120453641) (lf 13422461000) (lf 44535120453641) (lf 44535120453641)) (node (lf 15503777959) (lf 135249057988616) (lf 15503777959) (lf 15503777959))) (node (node (lf 1171597) (lf 1008892084880957468) (lf 1171597) (lf 1171597)) (node (lf 16308920467) (lf 6715425577628246376478) (lf 16308920467) (lf 16308920467)) (node (lf 8707800064226900869260) (lf 738675560569667598) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727329415221) (lf 81373390077966) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 100615985488007) (lf 1135006070465912884) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653869361651826838) (lf 1008898681950863400) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076770979996205891734) (lf 16846340214) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3162371) (lf 127554489745446) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 1044953873154637880) (lf 7158066364012550996100)) (node (lf 6641602578041397330052) (lf 9297942723055982067736) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 516143) (lf 109963242962996) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 138004548747372) (lf 1990887) (lf 1990887))) (node (node (lf 13490266249) (lf 3219847) (lf 1153055660864077932) (lf 13490266249)) (node (lf 59926403964941) (lf 7896017197248293535772) (lf 59926403964941) (lf 59926403964941)) (node (lf 128106595147913) (lf 16912449620) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943819) (lf 9002839845076273135624) (lf 16040943819) (lf 16040943819))) (node (node (lf 14161191059) (lf 963857187447791646) (lf 14161191059) (lf 14161191059)) (node (lf 134702322573461) (lf 1008893184392560670) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510223437) (lf 140754333843470) (lf 6510223437) (lf 6510223437)) (node (lf 974951) (lf 1071975468100337678) (lf 974951) (lf 974951))) (node (node (lf 1261038683667218440) (lf 1335360) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 3825639465) (lf 7527091331768779194412) (lf 3825639465) (lf 3825639465)) (node (lf 1827037) (lf 1130512369261789222) (lf 1827037) (lf 1827037)) (node (lf 3293449) (lf 14497120324) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000375941) (lf 3457359) (lf 972891881875308612) (lf 10000375941)) (node (lf 6715398561535624495238) (lf 1134990677303099416) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1614019) (lf 1008906378532094006) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 140754334613612) (lf 7852564549) (lf 7852564549))) (node (node (lf 42333143932933) (lf 1335363) (lf 42333143932933) (lf 42333143932933)) (node (lf 130303739076749) (lf 9298077833243826683932) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262142083443753096) (lf 1130504670667014152) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 139104127393965) (lf 1044953869933412360) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 99516071190675) (lf 94568939257900) (lf 99516071190675) (lf 99516071190675)) (node (lf 1499191) (lf 774711499179786280) (lf 1499191) (lf 1499191)) (node (lf 1089988771729391762) (lf 1130494776001740822) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986815033) (lf 1153022669609173012) (lf 7986815033) (lf 7986815033))) (node (node (lf 237595) (lf 1135019264605519939) (lf 237595) (lf 237595)) (node (lf 499763) (lf 11543412780) (lf 499763) (lf 499763)) (node (lf 6510321749) (lf 1130512370469748792) (lf 6510321749) (lf 6510321749)) (node (lf 3473693) (lf 130855843250256) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4765048839) (lf 3391835) (lf 8707800060372300988486) (lf 4765048839)) (node (lf 10920724715757726105608) (lf 8264852999531353325596) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1026932878448541828) (lf 13422362688) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047274535) (lf 7674512142180183867400) (lf 7047274535) (lf 7047274535))) (node (node (lf 112711552835717) (lf 711654507528044572) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040452239) (lf 6641602572536254922782) (lf 16040452239) (lf 16040452239)) (node (lf 100344827939109294114947140) (lf 1130481581190922252) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040902830) (lf 107761535320076) (lf 16040902830) (lf 16040902830))) (node (node (lf 47832447000599) (lf 963865983540813870) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802102669491) (lf 100066832859176) (lf 135802102669491) (lf 135802102669491)) (node (lf 1540295949585891350) (lf 13288824902) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 9445872513900345131228) (lf 1153022669743390742) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 990895282651873420) (lf 15033720928) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1466523) (lf 900815587818078254) (lf 1466523) (lf 1466523)) (node (lf 15101321431) (lf 1130517868833275972) (lf 15101321431) (lf 15101321431)) (node (lf 3211559) (lf 135255903092846) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1106053) (lf 3391803) (lf 9076843010646034153510) (lf 1106053)) (node (lf 1466531) (lf 8264898033328603856920) (lf 1466531) (lf 1466531)) (node (lf 12684992669) (lf 819754092523339828) (lf 12684992669) (lf 12684992669)) (node (lf 1153045214564942032) (lf 1130538759688732742) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 9740205152083657170950) (lf 3244397) (lf 1071986468182671468) (lf 9740205152083657170950)) (node (lf 8560118005452542083208) (lf 6641611578635998052380) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729259970569) (lf 963882476215369804) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047028777) (lf 972867688592605192) (lf 7047028777) (lf 7047028777))) (node (node (lf 1712271) (lf 774706001822973982) (lf 1712271) (lf 1712271)) (node (lf 64324987412517) (lf 810734799982854174) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436432455) (lf 1130511268139532302) (lf 5436432455) (lf 5436432455)) (node (lf 68727329169461) (lf 114358739402766) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6715326495144419672198) (lf 100066497560630) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339772813353) (lf 123156577386536) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709622509721) (lf 747687708499165220) (lf 123709622509721) (lf 123709622509721)) (node (lf 3260675) (lf 107764488110136) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483101701) (lf 3342661) (lf 140751985377336) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 8264952076524132401176) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819226783) (lf 963869282075836468) (lf 12819226783) (lf 12819226783)) (node (lf 1925315) (lf 138005219836022) (lf 1925315) (lf 1925315))) (node (node (lf 2885787659) (lf 3441021) (lf 2885787659) (lf 2885787659)) (node (lf 11068532865973856059428) (lf 819740899725983772) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128107668906181) (lf 138553498501216) (lf 128107668906181) (lf 128107668906181)) (node (lf 1941613) (lf 972885280778911752) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 1134996726899245086) (lf 1220629) (lf 1220629)) (node (lf 134702591025317) (lf 109961766567966) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709085556937) (lf 1130511268542185492) (lf 123709085556937) (lf 123709085556937)) (node (lf 7986667575) (lf 101165002326036) (lf 7986667575) (lf 7986667575))) (node (node (lf 101715094462601) (lf 109964249694280) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362543129) (lf 9297978762848117375020) (lf 4362543129) (lf 4362543129)) (node (lf 1810587) (lf 138003206160422) (lf 1810587) (lf 1810587)) (node (lf 3244301) (lf 135253084520516) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221666949) (lf 3375445) (lf 9076734940747651481668) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 10201235480) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1613893) (lf 918834385179476022) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 140754334629998) (lf 16443580645) (lf 16443580645))) (node (node (lf 10537246859) (lf 783709901133471768) (lf 10537246859) (lf 10537246859)) (node (lf 61026049810447) (lf 8265105201110486532124) (lf 61026049810447) (lf 61026049810447)) (node (lf 5167996939) (lf 1130517864806744072) (lf 5167996939) (lf 5167996939)) (node (lf 1135037413930401964) (lf 8707908112678497615880) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 99516071190661) (lf 94568939421740) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424767508519) (lf 8264925063722461151272) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327135043605) (lf 1130531059885998102) (lf 64327135043605) (lf 64327135043605)) (node (lf 206716105719864) (lf 7674737328758622568468) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 1302683) (lf 123151745450051) (lf 1302683) (lf 1302683)) (node (lf 417835) (lf 123156845821996) (lf 417835) (lf 417835)) (node (lf 6241820749) (lf 138003206307896) (lf 6241820749) (lf 6241820749)) (node (lf 3408159) (lf 15973679214) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355786375) (lf 3539291) (lf 1153051260267364422) (lf 13355786375)) (node (lf 101716168335525) (lf 756690503600504860) (lf 101716168335525) (lf 101716168335525)) (node (lf 118210990497927) (lf 1008918473160097856) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986798663) (lf 7674521149379438624776) (lf 7986798663) (lf 7986798663))) (node (node (lf 25840603750411) (lf 819744752848519196) (lf 25840603750411) (lf 25840603750411)) (node (lf 1433769) (lf 7527046288075924013086) (lf 1433769) (lf 1433769)) (node (lf 114912724082885) (lf 1130494775330652172) (lf 114912724082885) (lf 114912724082885)) (node (lf 7852679219) (lf 129751768203276) (lf 7852679219) (lf 7852679219))) (node (node (lf 84023517546404981246148614) (lf 1135002771931029550) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107859607) (lf 963862685005905960) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610110881943) (lf 1769499) (lf 122610110881943) (lf 122610110881943)) (node (lf 9335178535360133824700) (lf 1153052356557783062) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1288063580369010702) (lf 16912769148) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 2056347) (lf 1008901980485582894) (lf 2056347) (lf 2056347)) (node (lf 1843297) (lf 1130531062973005892) (lf 1843297) (lf 1843297)) (node (lf 3457321) (lf 17181884534) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1597573) (lf 3375425) (lf 9002893914660080746552) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 94568200896536) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592311) (lf 9297978767246163886132) (lf 4362592311) (lf 4362592311)) (node (lf 843843) (lf 1044949473161969744) (lf 843843) (lf 843843))) (node (node (lf 92919001325703) (lf 3277173) (lf 1108019663248212084) (lf 92919001325703)) (node (lf 11611234443) (lf 783712102706954268) (lf 11611234443) (lf 11611234443)) (node (lf 119310502125765) (lf 117661435084876) (lf 119310502125765) (lf 119310502125765)) (node (lf 1049465172316979368) (lf 7305658325498614562824) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1712265) (lf 878300893987373086) (lf 1712265) (lf 1712265)) (node (lf 64324987297813) (lf 819741997895434270) (lf 64324987297813) (lf 64324987297813)) (node (lf 7449698375) (lf 118757658837006) (lf 7449698375) (lf 7449698375)) (node (lf 138554908754148) (lf 17181032462) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 7896026205551489900678) (lf 963877534855512118) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 35737953558553) (lf 810742495222071340) (lf 35737953558553) (lf 35737953558553)) (node (lf 1008925627905540248) (lf 118758262923300) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3416479) (lf 127555697705016) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630618117) (lf 3342663) (lf 9076870042139403075640) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 7527091320773662916632) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1441187619047702584) (lf 117659824472116) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8929278100447367282850) (lf 1130534363923857512) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624254603) (lf 3359103) (lf 13624254603) (lf 13624254603)) (node (lf 15906218155) (lf 900805692213428252) (lf 15906218155) (lf 15906218155)) (node (lf 119311039013001) (lf 1130481580922486792) (lf 119311039013001) (lf 119311039013001)) (node (lf 13429788191944845590604) (lf 972886380290555912) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 46732801122323) (lf 918841537642201128) (lf 46732801122323) (lf 46732801122323)) (node (lf 134702859460757) (lf 9298077834343338311710) (lf 134702859460757) (lf 134702859460757)) (node (lf 123159329734856) (lf 1130531059751780372) (lf 123159329734856) (lf 123159329734856)) (node (lf 135805928259798) (lf 127553281785876) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 119307280490633) (lf 112161125466188) (lf 119307280490633) (lf 119307280490633)) (node (lf 101717107875993) (lf 11543248940) (lf 101717107875993) (lf 101717107875993)) (node (lf 1826971) (lf 1071947981182058534) (lf 1826971) (lf 1826971)) (node (lf 3211543) (lf 127556637229126) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1006706695) (lf 3490133) (lf 8781695121958818873412) (lf 1006706695)) (node (lf 57727112241189) (lf 138548666662936) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681079912863791333380) (lf 1008906378532257846) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 76974940848136) (lf 15906676933) (lf 15906676933))) (node (node (lf 10537246853) (lf 89620398899224) (lf 10537246853) (lf 10537246853)) (node (lf 11745452199) (lf 6641584558137745408030) (lf 11745452199) (lf 11745452199)) (node (lf 1053954476615417994) (lf 1130531058946473992) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449960495) (lf 1153051256106614792) (lf 7449960495) (lf 7449960495))) (node (node (lf 810731505810817156) (lf 11543273516) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 65424633258007) (lf 7527082322370501181480) (lf 65424633258007) (lf 65424633258007)) (node (lf 12544308434414017740820) (lf 11141341222) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056427) (lf 14496743446) (lf 2056427) (lf 2056427))) (node (node (lf 10478164980977407000588) (lf 138549404860500) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1548459) (lf 7896017207143898185774) (lf 1548459) (lf 1548459)) (node (lf 6241755165) (lf 1071957876786708536) (lf 6241755165) (lf 6241755165)) (node (lf 3522847) (lf 130857453863016) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208417415) (lf 3473761) (lf 1062968273274765392) (lf 11208417415)) (node (lf 15637749927) (lf 92369446043676) (lf 15637749927) (lf 15637749927)) (node (lf 1035937878814244998) (lf 123151745450048) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577798375) (lf 107761266884616) (lf 16577798375) (lf 16577798375))) (node (node (lf 3154370575) (lf 85766403784732) (lf 3154370575) (lf 3154370575)) (node (lf 3557187603) (lf 94568603549726) (lf 3557187603) (lf 3557187603)) (node (lf 121510062301381) (lf 1130517865075179532) (lf 121510062301381) (lf 121510062301381)) (node (lf 16443662547) (lf 8560117989505461846028) (lf 16443662547) (lf 16443662547))) (node (node (lf 87421443301511) (lf 98966985932852) (lf 87421443301511) (lf 87421443301511)) (node (lf 135801968418967) (lf 900812290088566824) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116164807) (lf 15838961772) (lf 135804116164807) (lf 135804116164807)) (node (lf 25636487230) (lf 108862657576996) (lf 25636487230) (lf 25636487230))) (node (node (lf 999886538786652302) (lf 7526974227183351070744) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362575917) (lf 918829987132964910) (lf 4362575917) (lf 4362575917)) (node (lf 193520556802128) (lf 1130538759554515012) (lf 193520556802128) (lf 193520556802128)) (node (lf 3408175) (lf 1153012775078117412) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1204363) (lf 3506497) (lf 8560226100085774745656) (lf 1204363)) (node (lf 99517145063557) (lf 783709902341521432) (lf 99517145063557) (lf 99517145063557)) (node (lf 4228309039) (lf 963869282075672628) (lf 4228309039) (lf 4228309039)) (node (lf 1990885) (lf 1130537660848177232) (lf 1990885) (lf 1990885))) (node (node (lf 13490004101) (lf 3424633) (lf 1153052362060709992) (lf 13490004101)) (node (lf 15771984011) (lf 9297942725255005323292) (lf 15771984011) (lf 15771984011)) (node (lf 128107132035271) (lf 14362001492) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449976939) (lf 7674674271766769500168) (lf 7449976939) (lf 7449976939))) (node (node (lf 5570207763) (lf 918821190502998046) (lf 5570207763) (lf 5570207763)) (node (lf 93091568025198314593222676) (lf 9297978755151535980574) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1504262754050588686) (lf 1071941932995690510) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 138554908639412) (lf 1153011674090078222) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 31337759301653) (lf 1135007169977540662) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953542185) (lf 7896017206044386557996) (lf 35737953542185) (lf 35737953542185)) (node (lf 761939) (lf 828753601303609382) (lf 761939) (lf 761939)) (node (lf 3547567) (lf 135252279214136) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 3440973) (lf 7674737355146901635140) (lf 9463472261)) (node (lf 100616656707719) (lf 83568521379864) (lf 100616656707719) (lf 100616656707719)) (node (lf 565315) (lf 900819985864589366) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 140754334580840) (lf 7047258181) (lf 7047258181))) (node (node (lf 1155085) (lf 3473791) (lf 1155085) (lf 1155085)) (node (lf 15906218149) (lf 1134992876326354972) (lf 15906218149) (lf 15906218149)) (node (lf 7969930299079227113608) (lf 738675560167014408) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 130307900154029) (lf 972891877848776712) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 29139004465157) (lf 783720897659125804) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002857885867424759956) (lf 117658348077086) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102158438002440724053245970) (lf 140754333892628) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 135805122822326) (lf 7305739396888977145876) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 972861642219094152) (lf 13690830883) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 833265998702641304) (lf 112161729380396) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 2056395) (lf 140748629696550) (lf 2056395) (lf 2056395)) (node (lf 3490073) (lf 17181491270) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1543626759) (lf 3424599) (lf 1153052359644790852) (lf 1543626759)) (node (lf 31338833158153) (lf 711654507326717980) (lf 31338833158153) (lf 31338833158153)) (node (lf 1026932878649893058) (lf 123157516910646) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15369543845) (lf 7231763262812585050120) (lf 15369543845) (lf 15369543845))) (node (node (lf 13758603405) (lf 10201096216) (lf 13758603405) (lf 13758603405)) (node (lf 11745419407) (lf 7895963155152276619294) (lf 11745419407) (lf 11745419407)) (node (lf 44535388872717) (lf 1130537656016338952) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040935654) (lf 6051171644292049518604) (lf 16040935654) (lf 16040935654))) (node (node (lf 17044108140563) (lf 95661806960675) (lf 17044108140563) (lf 17044108140563)) (node (lf 93696104703966975552176150) (lf 9297969753449839362088) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65426781003799) (lf 13153894427) (lf 65426781003799) (lf 65426781003799)) (node (lf 1711436585126035516) (lf 135249997512726) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 103914386137229) (lf 14362894422) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564843) (lf 7527091332868290822190) (lf 1564843) (lf 1564843)) (node (lf 15101304989) (lf 140754334187576) (lf 15101304989) (lf 15101304989)) (node (lf 3260709) (lf 134156257230956) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1122313) (lf 3162467) (lf 9076870055333542608976) (lf 1122313)) (node (lf 11342749833) (lf 6715389547731715719196) (lf 11342749833) (lf 11342749833)) (node (lf 44535120453701) (lf 1135024762163740736) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911047) (lf 127552476479496) (lf 16040911047) (lf 16040911047))) (node (node (lf 10671480967) (lf 963859940924637212) (lf 10671480967) (lf 10671480967)) (node (lf 12148170899) (lf 783713202218582046) (lf 12148170899) (lf 12148170899)) (node (lf 121509793800333) (lf 1130533258238197772) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224480056519836713138) (lf 7674737324360576057356) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118207768879239) (lf 1008905279020490804) (lf 118207768879239) (lf 118207768879239)) (node (lf 7010591510958326464662) (lf 7896125290236420390952) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116066455) (lf 16846274670) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249042656) (lf 135250937036836) (lf 17249042656) (lf 17249042656))) (node (node (lf 1335331) (lf 6420178589958019465240) (lf 1335331) (lf 1335331)) (node (lf 4094074909) (lf 963865983540953134) (lf 4094074909) (lf 4094074909)) (node (lf 141302345490641) (lf 1130517868967493702) (lf 141302345490641) (lf 141302345490641)) (node (lf 3277107) (lf 1044953871812460580) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 1153022670817132582) (lf 155653)) (node (lf 1351843) (lf 6641584554839210524696) (lf 1351843) (lf 1351843)) (node (lf 12685058221) (lf 9298122879135705120814) (lf 12685058221) (lf 12685058221)) (node (lf 9445746397716005191888) (lf 1071965573368102982) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 9740205143286557491204) (lf 3211625) (lf 1099005866923688040) (lf 9740205143286557491204)) (node (lf 12416524425) (lf 8264916049926136627228) (lf 12416524425) (lf 12416524425)) (node (lf 57729259986953) (lf 117661166649416) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266164902) (lf 17180983304) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14026924173) (lf 10940022812) (lf 14026924173) (lf 14026924173)) (node (lf 8929043885775664726162) (lf 810734798640676894) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854109071898132620) (lf 1130494775464869902) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389566549) (lf 82472901722126) (lf 8389566549) (lf 8389566549))) (node (node (lf 118208171532423) (lf 1135014320561684532) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653868811560468630) (lf 11274977320) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061472918) (lf 2097179) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3187075) (lf 130853024677926) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1089541) (lf 3227973) (lf 1071975470918910008) (lf 1089541)) (node (lf 8412526040113757855906) (lf 6715425574329711493144) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 516127) (lf 918833285667848244) (lf 516127) (lf 516127)) (node (lf 1892547) (lf 138004682965102) (lf 1892547) (lf 1892547))) (node (node (lf 110512261243017) (lf 3375485) (lf 1153056760509939822) (lf 110512261243017)) (node (lf 33538124849165) (lf 98966515908636) (lf 33538124849165) (lf 33538124849165)) (node (lf 119311039013061) (lf 123159664394326) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040943787) (lf 1153022668803866632) (lf 16040943787) (lf 16040943787))) (node (node (lf 12013723795) (lf 1008893184392585246) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447589) (lf 10603724830) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510223433) (lf 10403086356) (lf 6510223433) (lf 6510223433)) (node (lf 974935) (lf 1153051256509267982) (lf 974935) (lf 974935))) (node (node (lf 1261038683667202056) (lf 548928) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 3825639449) (lf 819749695819005996) (lf 3825639449) (lf 3825639449)) (node (lf 1810643) (lf 936839992360697894) (lf 1810643) (lf 1810643)) (node (lf 3326217) (lf 127556503011396) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074117765) (lf 3244369) (lf 8560226106682844512324) (lf 11074117765)) (node (lf 8486322024707362447522) (lf 109961363914776) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1630403) (lf 12214337590) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 1130537662861443182) (lf 7852564517) (lf 7852564517))) (node (node (lf 42334217805837) (lf 734172511369134104) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709974640019669132) (lf 963856087936303132) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663051) (lf 1130511267736879112) (lf 1663051) (lf 1663051)) (node (lf 1135037413930598604) (lf 1062968268442927112) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 99516339626131) (lf 94562496806956) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772796951) (lf 7379472340983537303592) (lf 31339772796951) (lf 31339772796951)) (node (lf 64327135158341) (lf 1130504671606538262) (lf 64327135158341) (lf 64327135158341)) (node (lf 7852597305) (lf 7305793440084505690132) (lf 7852597305) (lf 7852597305))) (node (node (lf 253979) (lf 117658683621460) (lf 253979) (lf 253979)) (node (lf 499739) (lf 1135001672419541036) (lf 499739) (lf 499739)) (node (lf 6510321741) (lf 936849887965347896) (lf 6510321741) (lf 6510321741)) (node (lf 3490077) (lf 135253889826896) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9597689991) (lf 3440987) (lf 9076734941847163109446) (lf 9597689991)) (node (lf 10920940896786378440740) (lf 86871887822876) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1630279) (lf 1135017065582231616) (lf 1630279) (lf 1630279)) (node (lf 7986864231) (lf 8559955857719852957704) (lf 7986864231) (lf 7986864231))) (node (node (lf 112711552966797) (lf 774708756574732316) (lf 112711552966797) (lf 112711552966797)) (node (lf 131403384938639) (lf 6715389548831227346974) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344237589254090412032012) (lf 1130484879725854732) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 131407344877742) (lf 114358605185036) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 47830836371463) (lf 1008901980485607470) (lf 47830836371463) (lf 47830836371463)) (node (lf 105015777091751) (lf 900812289283194920) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441748167) (lf 16845946950) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445872513900345131196) (lf 8707800033984021921814) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8117414155484147122316) (lf 15033172035) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056371) (lf 918829986595995694) (lf 2056371) (lf 2056371)) (node (lf 15101321375) (lf 118760409694235) (lf 15101321375) (lf 15101321375)) (node (lf 3260711) (lf 17181818990) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1138821) (lf 3506491) (lf 1153049059096592422) (lf 1138821)) (node (lf 29140078370853) (lf 92369177608216) (lf 29140078370853) (lf 29140078370853)) (node (lf 16980091053) (lf 819754093865517108) (lf 16980091053) (lf 16980091053)) (node (lf 1153045214564909264) (lf 140754334302278) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 9740205152083657170948) (lf 3309933) (lf 1099008065946943596) (lf 9740205152083657170948)) (node (lf 1400875) (lf 6715398554930970476572) (lf 1400875) (lf 1400875)) (node (lf 57729796874249) (lf 1008918473160163404) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282128667113555558440) (lf 8560027915313891016712) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1155209) (lf 878297595452440606) (lf 1155209) (lf 1155209)) (node (lf 33538930286629) (lf 7896017198347805163550) (lf 33538930286629) (lf 33538930286629)) (node (lf 7449747527) (lf 891797947900542990) (lf 7449747527) (lf 7449747527)) (node (lf 112434676543674628493180980) (lf 14496677902) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 7895918115861830975622) (lf 100061195821110) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339772813337) (lf 138549740404776) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311441666201) (lf 828752501791981604) (lf 119311441666201) (lf 119311441666201)) (node (lf 3293443) (lf 108863999754296) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630585349) (lf 3162439) (lf 8707908139066776682552) (lf 4630585349)) (node (lf 1368103) (lf 98966247473176) (lf 1368103) (lf 1368103)) (node (lf 105015575691422) (lf 1008905279020630068) (lf 105015575691422) (lf 105015575691422)) (node (lf 1925283) (lf 17181925592) (lf 1925283) (lf 1925283))) (node (node (lf 80396297311661228071944203) (lf 3473789) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 11068532865973856059404) (lf 7896026204447548293148) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 119310502109321) (lf 138005084799003) (lf 119310502109321) (lf 119310502109321)) (node (lf 68726792478765) (lf 8560172030501967134728) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 15944596496403) (lf 1134993975838007326) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702591025301) (lf 9298059819944828796958) (lf 134702591025301) (lf 134702591025301)) (node (lf 14027432137) (lf 1130517865612050452) (lf 14027432137) (lf 14027432137)) (node (lf 7986896983) (lf 107762072190996) (lf 7986896983) (lf 7986896983))) (node (node (lf 119307280507017) (lf 963880284506996808) (lf 119307280507017) (lf 119307280507017)) (node (lf 3825541145) (lf 918828887084367916) (lf 3825541145) (lf 3825541145)) (node (lf 1827027) (lf 1044926383417786406) (lf 1827027) (lf 1827027)) (node (lf 3162383) (lf 17181474884) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221798021) (lf 3391829) (lf 1044953873959944260) (lf 13221798021)) (node (lf 1384489) (lf 1134990677303263256) (lf 1384489) (lf 1384489)) (node (lf 46734412161093) (lf 7896125297933001785398) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241477) (lf 1130538762775740532) (lf 15638241477) (lf 15638241477))) (node (node (lf 11610988683) (lf 810737553325326360) (lf 11610988683) (lf 11610988683)) (node (lf 61026049777679) (lf 117658213859356) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772262603) (lf 118757658787848) (lf 15772262603) (lf 15772262603)) (node (lf 1135037413527748780) (lf 8781695088973470040072) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 99516339626117) (lf 94563637682220) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424767508503) (lf 95668786282536) (lf 65424767508503) (lf 65424767508503)) (node (lf 12544308438262509879364) (lf 1130537656955863062) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 206715971502136) (lf 8560226080294565445652) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 1269907) (lf 688163) (lf 1269907) (lf 1269907)) (node (lf 11584834534455200006170) (lf 138550008840236) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 8389369941) (lf 1044936279022436408) (lf 8389369941) (lf 8389369941)) (node (lf 3440927) (lf 16376332404) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10134610055) (lf 3318163) (lf 9076870049835984470086) (lf 10134610055)) (node (lf 128104447402149) (lf 756690504942682140) (lf 128104447402149) (lf 128104447402149)) (node (lf 127008023044231) (lf 13690830912) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986798631) (lf 90169080578056) (lf 7986798631) (lf 7986798631))) (node (node (lf 2080497675) (lf 819740898585133084) (lf 2080497675) (lf 2080497675)) (node (lf 1417385) (lf 774706002963824670) (lf 1417385) (lf 1417385)) (node (lf 130305886871749) (lf 1130504670935449612) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986896979) (lf 130851279847436) (lf 7986896979) (lf 7986896979))) (node (node (lf 87421443301523) (lf 819754099167117364) (lf 87421443301523) (lf 87421443301523)) (node (lf 135802102669479) (lf 1008898681950699560) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415303) (lf 1769627) (lf 135804250415303) (lf 135804250415303)) (node (lf 25636552814) (lf 1153055655092715542) (lf 25636552814) (lf 25636552814))) (node (node (lf 10551816850382935736334) (lf 16912449603) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 9224227824150015983770) (lf 11677466670) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 193520556802128) (lf 1130533261996294212) (lf 193520556802128) (lf 193520556802128)) (node (lf 3391789) (lf 6789149506826970382372) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138823) (lf 3408193) (lf 7674737348549831868472) (lf 1138823)) (node (lf 88255274414891845003001860) (lf 9297933715856727310360) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362592303) (lf 900818886352961588) (lf 4362592303) (lf 4362592303)) (node (lf 106994141370981130044981282) (lf 1130531063778312272) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110511187370119) (lf 3252619) (lf 140753864687732) (lf 110511187370119)) (node (lf 15772000427) (lf 7895990175650529263644) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147973) (lf 9298122895628379537484) (lf 128106595147973) (lf 128106595147973)) (node (lf 1049465172316979368) (lf 972868788104249352) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 114358739894408) (lf 819744752982736926) (lf 114358739894408) (lf 114358739894408)) (node (lf 93089501971846011145191444) (lf 7527091324072197799966) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7449698319) (lf 1044920335231418382) (lf 7449698319) (lf 7449698319)) (node (lf 1135041812513980596) (lf 7231862345302922264590) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 7896026205551422750854) (lf 1008906378532118582) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362543159) (lf 7379508371979579588652) (lf 4362543159) (lf 4362543159)) (node (lf 123159866687640) (lf 1044925283906158628) (lf 123159866687640) (lf 123159866687640)) (node (lf 3449251) (lf 129754720993336) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483200005) (lf 3457353) (lf 1153052358839484472) (lf 2483200005)) (node (lf 88859811120682653817520134) (lf 8264961083723387158552) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 175926223028284) (lf 123157382692916) (lf 175926223028284) (lf 175926223028284)) (node (lf 1876069) (lf 1130537662458789992) (lf 1876069) (lf 1876069))) (node (node (lf 11476787339) (lf 3383707) (lf 11476787339) (lf 11476787339)) (node (lf 130303739125901) (lf 918820090991345692) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107132035209) (lf 1130484879457419272) (lf 128107132035209) (lf 128107132035209)) (node (lf 13429720636300764741676) (lf 8560181037701221892104) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 29139004497941) (lf 11275624488) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702322458773) (lf 1008893184392724510) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728595) (lf 1130533258775068692) (lf 1728595) (lf 1728595)) (node (lf 135805928259766) (lf 129752305074196) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 119309428007061) (lf 112155823800387) (lf 119309428007061) (lf 119309428007061)) (node (lf 101716973658265) (lf 1135001672419377196) (lf 101716973658265) (lf 101716973658265)) (node (lf 1728715) (lf 1130534359494672422) (lf 1728715) (lf 1728715)) (node (lf 3277079) (lf 129755660517446) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1543577607) (lf 3539285) (lf 9003074065242245660740) (lf 1543577607)) (node (lf 31338833174537) (lf 6346391615862070296604) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681115941660810297348) (lf 12214501430) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 6789032397843495747592) (lf 15906676901) (lf 15906676901))) (node (node (lf 11610988677) (lf 1008889885857701912) (lf 11610988677) (lf 11610988677)) (node (lf 11745452175) (lf 6715371534432717832222) (lf 11745452175) (lf 11745452175)) (node (lf 1679437) (lf 1130533257969762312) (lf 1679437) (lf 1679437)) (node (lf 909415) (lf 9076870015751124008968) (lf 909415) (lf 909415))) (node (node (lf 810733704834072708) (lf 1135001675037114412) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 65424633159703) (lf 810740297540993064) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308438262509764628) (lf 16845684774) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2072701) (lf 127553416003606) (lf 2072701) (lf 2072701))) (node (node (lf 10478164998020038606868) (lf 138546787287107) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1548443) (lf 98967723868206) (lf 1548443) (lf 1548443)) (node (lf 8389369885) (lf 1130534360702631992) (lf 8389369885) (lf 8389369885)) (node (lf 3178789) (lf 135255500439656) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355901063) (lf 3490145) (lf 8707908152260916215888) (lf 13355901063)) (node (lf 101716168335497) (lf 9297915703657241051164) (lf 101716168335497) (lf 101716168335497)) (node (lf 8486466154191170060422) (lf 688192) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257863) (lf 108860778528776) (lf 15638257863) (lf 15638257863))) (node (node (lf 9961448981879698046982) (lf 89620667334684) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 7717937171) (lf 9297933719155262193694) (lf 7717937171) (lf 7717937171)) (node (lf 130306155323589) (lf 118757658820620) (lf 130306155323589) (lf 130306155323589)) (node (lf 16443662515) (lf 8781478918390379118604) (lf 16443662515) (lf 16443662515))) (node (node (lf 100615985504407) (lf 98961684193332) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015642742935) (lf 109962437656616) (lf 105015642742935) (lf 105015642742935)) (node (lf 118211661586583) (lf 16846258284) (lf 118211661586583) (lf 118211661586583)) (node (lf 210014640652350) (lf 114360215797796) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 999903581552459926) (lf 85772107743256) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362575901) (lf 7896125293534955274286) (lf 4362575901) (lf 4362575901)) (node (lf 23623114832) (lf 140750642249755) (lf 23623114832) (lf 23623114832)) (node (lf 3457327) (lf 8560118002699601379364) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335435) (lf 3522881) (lf 8781587028970692018232) (lf 1335435)) (node (lf 125906229469349) (lf 7527055291976643887128) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228309023) (lf 1008905279020466228) (lf 4228309023) (lf 4228309023)) (node (lf 1876163) (lf 1130538760359821392) (lf 1876163) (lf 1876163))) (node (node (lf 110511187370117) (lf 3449251) (lf 1153055660595642472) (lf 110511187370117)) (node (lf 8633859947400709554314) (lf 6715425576528734748700) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455614601) (lf 1135024762163740756) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040960235) (lf 8560117987306438590472) (lf 16040960235) (lf 16040960235))) (node (node (lf 3422740499) (lf 89620801552414) (lf 3422740499) (lf 3422740499)) (node (lf 101716973740197) (lf 918821190502973470) (lf 101716973740197) (lf 101716973740197)) (node (lf 1504262753647902734) (lf 1130534357884059662) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 2023543) (lf 972885281181564942) (lf 2023543) (lf 2023543))) (node (node (lf 31337759301641) (lf 112155286855744) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953542169) (lf 98967589650476) (lf 35737953542169) (lf 35737953542169)) (node (lf 761883) (lf 1130504672680280102) (lf 761883) (lf 761883)) (node (lf 3383707) (lf 17181376568) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10000343173) (lf 3457357) (lf 972886384317087812) (lf 10000343173)) (node (lf 127005875314855) (lf 963853888912883736) (lf 127005875314855) (lf 127005875314855)) (node (lf 581699) (lf 918834384642506806) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 1130534364192292972) (lf 7047258149) (lf 7047258149))) (node (node (lf 24740957888523) (lf 3506559) (lf 24740957888523) (lf 24740957888523)) (node (lf 12684992653) (lf 109961632350236) (lf 12684992653) (lf 12684992653)) (node (lf 8560226109437932765320) (lf 747682759421771784) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104127590605) (lf 8560226073697495678984) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 46732801187861) (lf 810742501865848876) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002839869819446395028) (lf 123155906297886) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309215443) (lf 10066550806) (lf 16309215443) (lf 16309215443)) (node (lf 1112522164304265398) (lf 7674674278363839266836) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 972878684850667668) (lf 13690830915) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 101717040758936) (lf 9298077842039919706156) (lf 101717040758936) (lf 101717040758936)) (node (lf 1663131) (lf 140754334040102) (lf 1663131) (lf 1663131)) (node (lf 3375389) (lf 14497218640) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617368583) (lf 3473751) (lf 1153055658179723332) (lf 2617368583)) (node (lf 57728185999397) (lf 7526983236581629083676) (lf 57728185999397) (lf 57728185999397)) (node (lf 918844288368394372) (lf 138550679928886) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892455) (lf 81372987424776) (lf 1892455) (lf 1892455))) (node (node (lf 13758734477) (lf 1134996726496591896) (lf 13758734477) (lf 13758734477)) (node (lf 16040452263) (lf 8264898036627138740254) (lf 16040452263) (lf 16040452263)) (node (lf 59929625501773) (lf 1130538755527983112) (lf 59929625501773) (lf 59929625501773)) (node (lf 131407344877742) (lf 81373255860236) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 17044108140551) (lf 95668450885678) (lf 17044108140551) (lf 17044108140551)) (node (lf 93696104730989123407757334) (lf 7527091329569755938856) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426780905495) (lf 13154607172) (lf 65426780905495) (lf 65426780905495)) (node (lf 14020088509751603462204) (lf 17181098006) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 846763051944411276) (lf 1135024764781297750) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564827) (lf 819750795330633774) (lf 1564827) (lf 1564827)) (node (lf 16980353229) (lf 891820483057057819) (lf 16980353229) (lf 16980353229)) (node (lf 3309861) (lf 135255768875116) (lf 3309861) (lf 3309861)))) (node (node (node (lf 40133852209159) (lf 3195235) (lf 1153055658985029712) (lf 40133852209159)) (node (lf 15637749925) (lf 774704902110019612) (lf 15637749925) (lf 15637749925)) (node (lf 57729259987013) (lf 15033172032) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 129751499767816) (lf 16040911015) (lf 16040911015))) (node (node (lf 11745222791) (lf 963856087936163868) (lf 11745222791) (lf 11745222791)) (node (lf 16308936883) (lf 7895990176750040891422) (lf 16308936883) (lf 16308936883)) (node (lf 130305886822541) (lf 1130537656284774412) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007157) (lf 8560226075896518934540) (lf 2007157) (lf 2007157))) (node (node (lf 118209782161559) (lf 12080930868) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651925158) (lf 112161460944936) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571270) (lf 16375832692) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17249042656) (lf 17181212708) (lf 17249042656) (lf 17249042656))) (node (node (lf 303139) (lf 711652308303462424) (lf 303139) (lf 303139)) (node (lf 8389107765) (lf 1008901980485746734) (lf 8389107765) (lf 8389107765)) (node (lf 123709890961617) (lf 138003206422598) (lf 123709890961617) (lf 123709890961617)) (node (lf 3375413) (lf 1071975469576732708) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 286739) (lf 3506487) (lf 972885282792177702) (lf 286739)) (node (lf 1368227) (lf 6715371531134182948888) (lf 1368227) (lf 1368227)) (node (lf 12685058205) (lf 123156980039726) (lf 12685058205) (lf 12685058205)) (node (lf 1013431976714764496) (lf 1130534361642156102) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 9740205152082650513412) (lf 3309929) (lf 1108013066178445416) (lf 9740205152082650513412)) (node (lf 15637881001) (lf 94568469331996) (lf 15637881001) (lf 15637881001)) (node (lf 57729796874309) (lf 123158724870216) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 6125057697579801018376) (lf 1908841) (lf 1908841))) (node (node (lf 1171593) (lf 10469531676) (lf 1171593) (lf 1171593)) (node (lf 1482805) (lf 7379508364282998194206) (lf 1482805) (lf 1482805)) (node (lf 8707854107422429315212) (lf 828747553117241358) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389566517) (lf 90169483231246) (lf 8389566517) (lf 8389566517))) (node (node (lf 118209782210711) (lf 900827140072210486) (lf 118209782210711) (lf 118209782210711)) (node (lf 1515577) (lf 1134999473396285480) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 2097307) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195139) (lf 135251071254566) (lf 3195139) (lf 3195139)))) (node (node (node (lf 872488965) (lf 3260741) (lf 1098997068683182136) (lf 872488965)) (node (lf 8412490009117514285188) (lf 810731500105793560) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819292335) (lf 112162266251316) (lf 12819292335) (lf 12819292335)) (node (lf 1892515) (lf 134154915373172) (lf 1892515) (lf 1892515))) (node (node (lf 7379454317793297612932) (lf 3391869) (lf 1153056760912593012) (lf 7379454317793297612932)) (node (lf 59927477723173) (lf 819740898383806492) (lf 59927477723173) (lf 59927477723173)) (node (lf 128107132035269) (lf 9298167937122211463254) (lf 128107132035269) (lf 128107132035269)) (node (lf 15772246187) (lf 7305793433487435923464) (lf 15772246187) (lf 15772246187))) (node (node (lf 14161207443) (lf 10940039198) (lf 14161207443) (lf 14161207443)) (node (lf 103916265447573) (lf 1134993975837982750) (lf 103916265447573) (lf 103916265447573)) (node (lf 53331750395977) (lf 1130494775867523092) (lf 53331750395977) (lf 53331750395977)) (node (lf 974903) (lf 9076870019049658892302) (lf 974903) (lf 974903))) (node (node (lf 84122774184073) (lf 1597504) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953443865) (lf 7896026213243641315372) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810635) (lf 1130517866820010022) (lf 1810635) (lf 1810635)) (node (lf 3457291) (lf 129755526299716) (lf 3457291) (lf 3457291)))) (node (node (node (lf 13221601413) (lf 3293523) (lf 8707800059272789360708) (lf 13221601413)) (node (lf 8486285992611741450374) (lf 112160387203096) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663171) (lf 7527172402059630149686) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 1108016360619688046) (lf 6778560549) (lf 6778560549))) (node (node (lf 9887797112474035109892) (lf 702645109250031640) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1433647) (lf 10469670940) (lf 1433647) (lf 1433647)) (node (lf 630859) (lf 1130512367248523272) (lf 630859) (lf 630859)) (node (lf 1135037413930598572) (lf 1071975467697684488) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 86321931657349) (lf 918828892922937388) (lf 86321931657349) (lf 86321931657349)) (node (lf 34638441930791) (lf 94569274638376) (lf 34638441930791) (lf 34638441930791)) (node (lf 46734814781461) (lf 1130512368188047382) (lf 46734814781461) (lf 46734814781461)) (node (lf 206716105818216) (lf 7674728321559367811092) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 221195) (lf 117653516222531) (lf 221195) (lf 221195)) (node (lf 516147) (lf 117659287601196) (lf 516147) (lf 516147)) (node (lf 8389402717) (lf 1130517868027969592) (lf 8389402717) (lf 8389402717)) (node (lf 3522845) (lf 17181573200) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10134560903) (lf 3473755) (lf 1044953874094161990) (lf 10134560903)) (node (lf 10920940896786378440712) (lf 6346436651858344083484) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 5839069255) (lf 112155823800384) (lf 5839069255) (lf 5839069255)) (node (lf 7449927751) (lf 6124994647185017716744) (lf 7449927751) (lf 7449927751))) (node (node (lf 7527046286980775231620) (lf 878297595318222876) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8781505959233624260750) (lf 774706001621647390) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114947084) (lf 10403020812) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1990771) (lf 14496661516) (lf 1990771) (lf 1990771))) (node (node (lf 47832447049751) (lf 11678277678) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015777091735) (lf 918826688061112360) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441748119) (lf 13959913552) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445872513900345000124) (lf 1108004265656238102) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1302559) (lf 15033983072) (lf 1302559) (lf 1302559)) (node (lf 1400987) (lf 95663149285422) (lf 1400987) (lf 1400987)) (node (lf 14967038111) (lf 118760410406980) (lf 14967038111) (lf 14967038111)) (node (lf 3309863) (lf 135256305746036) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 1153052357631524902) (lf 1204357)) (node (lf 55528894308389) (lf 6715389545532692463640) (lf 55528894308389) (lf 55528894308389)) (node (lf 16980091037) (lf 8264961099116549947444) (lf 16980091037) (lf 16980091037)) (node (lf 1153045214430691536) (lf 118761215713360) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 10268778631) (lf 3285391) (lf 1108016364713328750) (lf 10268778631)) (node (lf 3154485291) (lf 783712101364776988) (lf 3154485291) (lf 3154485291)) (node (lf 12101532530700077023300) (lf 13690896460) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 128108541542600) (lf 1153011673687425032) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 14026907785) (lf 810737553727979550) (lf 14026907785) (lf 14026907785)) (node (lf 31339638464533) (lf 98966650126366) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436399631) (lf 936833944174329870) (lf 5436399631) (lf 5436399631)) (node (lf 139104664576181) (lf 130851414065166) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7896026205551489900690) (lf 107214598209590) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 3825655861) (lf 783720897457799212) (lf 3825655861) (lf 3825655861)) (node (lf 123709622395033) (lf 891802896575283236) (lf 123709622395033) (lf 123709622395033)) (node (lf 3326211) (lf 114361557975096) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409392645) (lf 3211591) (lf 9003056044246666379320) (lf 1409392645)) (node (lf 30239724216359) (lf 9297969744653746339864) (lf 30239724216359) (lf 30239724216359)) (node (lf 1441187619047702584) (lf 12080283700) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990851) (lf 1130533264412213352) (lf 1990851) (lf 1990851))) (node (node (lf 9597722763) (lf 3506557) (lf 9597722763) (lf 9597722763)) (node (lf 11611234469) (lf 8264961085922410414108) (lf 11611234469) (lf 11611234469)) (node (lf 128106595131529) (lf 1130480481410842632) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792429645) (lf 9002893888271801679880) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 29139004465171) (lf 774711505823563816) (lf 29139004465171) (lf 29139004465171)) (node (lf 103915996881045) (lf 918821191039942686) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101206733) (lf 118757658886164) (lf 15101206733) (lf 15101206733)) (node (lf 7986667575) (lf 114359142055956) (lf 7986667575) (lf 7986667575))) (node (node (lf 119309428007063) (lf 13423370312) (lf 119309428007063) (lf 119309428007063)) (node (lf 101717107974313) (lf 94563637657644) (lf 101717107974313) (lf 101717107974313)) (node (lf 1827019) (lf 1130531060959739942) (lf 1827019) (lf 1827019)) (node (lf 3277077) (lf 114362497499206) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7231862348606289805445) (lf 3424597) (lf 1062968272469459012) (lf 7231862348606289805445)) (node (lf 31338833174565) (lf 117657945423896) (lf 31338833174565) (lf 31338833174565)) (node (lf 55531042086981) (lf 112162400469046) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638241445) (lf 140754334679156) (lf 15638241445) (lf 15638241445))) (node (node (lf 13758472331) (lf 819744752580083736) (lf 13758472331) (lf 13758472331)) (node (lf 11142328850567594852390) (lf 123155772080156) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 13758980235) (lf 138003205914632) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 1153049057083326472) (lf 1957999) (lf 1957999))) (node (node (lf 702645114753925252) (lf 1008900880973979692) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 30239992635415) (lf 810740296198815784) (lf 30239992635415) (lf 30239992635415)) (node (lf 12544200348022960848916) (lf 1130538756467507222) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2072827) (lf 140751985082388) (lf 2072827) (lf 2072827))) (node (node (lf 1269899) (lf 1335380) (lf 1269899) (lf 1269899)) (node (lf 1564861) (lf 6715425586424339398702) (lf 1564861) (lf 1564861)) (node (lf 6241820701) (lf 1130531062167699512) (lf 6241820701) (lf 6241820701)) (node (lf 3473695) (lf 16510550134) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208351879) (lf 3375457) (lf 1153056757825585222) (lf 11208351879)) (node (lf 12416524455) (lf 7895963154052764991516) (lf 12416524455) (lf 12416524455)) (node (lf 1035945575462789314) (lf 1135019264605519936) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 6912794663) (lf 91268592222216) (lf 6912794663) (lf 6912794663))) (node (node (lf 25840603750407) (lf 878301993364799516) (lf 25840603750407) (lf 25840603750407)) (node (lf 11678351528) (lf 7895981169550786134046) (lf 11678351528) (lf 11678351528)) (node (lf 112713566560397) (lf 1130511268005314572) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986896947) (lf 135249326424076) (lf 7986896947) (lf 7986896947))) (node (node (lf 100615582834835) (lf 900827139937992756) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802102669463) (lf 11274813480) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441649815) (lf 15570526312) (lf 119311441649815) (lf 119311441649815)) (node (lf 210014640652350) (lf 91270471270436) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 105014031999119) (lf 6420169582758764707864) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548349) (lf 1135002771931004974) (lf 1548349) (lf 1548349)) (node (lf 193520556802128) (lf 1130534361507938372) (lf 193520556802128) (lf 193520556802128)) (node (lf 3506477) (lf 972868789983297572) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1204359) (lf 3440961) (lf 8781541992974418231352) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 6641611576436974796824) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592287) (lf 918833285130879028) (lf 4362592287) (lf 4362592287)) (node (lf 1892581) (lf 1130533262801600592) (lf 1892581) (lf 1892581))) (node (node (lf 10268778629) (lf 3375481) (lf 9003074085033454960744) (lf 10268778629)) (node (lf 11745452171) (lf 8264925057125391384604) (lf 11745452171) (lf 11745452171)) (node (lf 110514274869385) (lf 123158993305676) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108541313192) (lf 8560036922513145774088) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 1543675923) (lf 878301993499017246) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337380) (lf 819741999237611550) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7449665551) (lf 1130531059349127182) (lf 7449665551) (lf 7449665551)) (node (lf 138554908754100) (lf 972867688995258382) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 1253401) (lf 12215148598) (lf 1253401) (lf 1253401)) (node (lf 3825655849) (lf 7527082324569524437036) (lf 3825655849) (lf 3825655849)) (node (lf 119311374549144) (lf 1071946881670430756) (lf 119311374549144) (lf 119311374549144)) (node (lf 3482023) (lf 130854232637496) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630683653) (lf 3375437) (lf 1153055657374416952) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 100065759117336) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 175926223028280) (lf 9298167918430513791028) (lf 175926223028280) (lf 175926223028280)) (node (lf 7315726437) (lf 1130538761970434152) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624500363) (lf 3408255) (lf 13624500363) (lf 13624500363)) (node (lf 12684992677) (lf 85767544635420) (lf 12684992677) (lf 12684992677)) (node (lf 128107668906121) (lf 1130485978969063432) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104127639757) (lf 8707754990291166740488) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 46731190542357) (lf 13087604776) (lf 46731190542357) (lf 46731190542357)) (node (lf 6936804533563976614036) (lf 10603888670) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839167571) (lf 1130534358286712852) (lf 5839167571) (lf 5839167571)) (node (lf 135805928128694) (lf 135249863294996) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 119309428007049) (lf 112163272949836) (lf 119309428007049) (lf 119309428007049)) (node (lf 101717040857256) (lf 109962706092076) (lf 101717040857256) (lf 101717040857256)) (node (lf 2056403) (lf 1130537658029604902) (lf 2056403) (lf 2056403)) (node (lf 3408153) (lf 130855172161606) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2617319431) (lf 3359063) (lf 1153051260133146692) (lf 2617319431)) (node (lf 57728185999399) (lf 6420178592157042720796) (lf 57728185999399) (lf 57728185999399)) (node (lf 125907840344261) (lf 8265105215404137693238) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547845) (lf 7305541231908302716936) (lf 16443547845) (lf 16443547845))) (node (node (lf 13758472325) (lf 10200834072) (lf 13758472325) (lf 13758472325)) (node (lf 16040452267) (lf 756691603112132638) (lf 16040452267) (lf 16040452267)) (node (lf 59928820162635) (lf 1071941932593037320) (lf 59928820162635) (lf 59928820162635)) (node (lf 7449927727) (lf 1153052355618258952) (lf 7449927727) (lf 7449927727))) (node (node (lf 810733705035423876) (lf 878300895061114926) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 93696104730989123407855654) (lf 8264952085320225423400) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1761367) (lf 12349300792) (lf 1761367) (lf 1761367)) (node (lf 1711436585663037500) (lf 129752439291926) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 10478164998020038606860) (lf 138551552344148) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2056381) (lf 9297969756748374245422) (lf 2056381) (lf 2056381)) (node (lf 15101305037) (lf 1130537659237564472) (lf 15101305037) (lf 15101305037)) (node (lf 3195173) (lf 17181769832) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13356032135) (lf 3514795) (lf 9003074071839315427408) (lf 13356032135)) (node (lf 128105521160359) (lf 6420241642551826022428) (lf 128105521160359) (lf 128105521160359)) (node (lf 1035945575395639430) (lf 138546787287104) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257831) (lf 114358336749576) (lf 15638257831) (lf 15638257831))) (node (node (lf 10671480971) (lf 85767544659996) (lf 10671480971) (lf 10671480971)) (node (lf 92487031301390908245950482) (lf 783713200876404766) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 114912724033677) (lf 138003205947404) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577880275) (lf 9002839847275296391180) (lf 16577880275) (lf 16577880275))) (node (node (lf 118208171548823) (lf 107214463991860) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802505322647) (lf 9298059825442386935848) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804116164759) (lf 15972810779) (lf 135804116164759) (lf 135804116164759)) (node (lf 17249042656) (lf 127554355527716) (lf 17249042656) (lf 17249042656))) (node (node (lf 999903581552459918) (lf 6198817661073102192664) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8389140541) (lf 112161863598126) (lf 8389140541) (lf 8389140541)) (node (lf 123710025179345) (lf 140750642962500) (lf 123710025179345) (lf 123710025179345)) (node (lf 3506479) (lf 1153022670682914852) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1335443) (lf 3547567) (lf 9002947957855609290808) (lf 1335443)) (node (lf 99517413499013) (lf 783709903683698712) (lf 99517413499013) (lf 99517413499013)) (node (lf 516151) (lf 12080119860) (lf 516151) (lf 516151)) (node (lf 1876131) (lf 127557845606504) (lf 1876131) (lf 1876131))) (node (node (lf 11342651529) (lf 3539321) (lf 1153056760107286632) (lf 11342651529)) (node (lf 1417261) (lf 7379508363183486566428) (lf 1417261) (lf 1417261)) (node (lf 128107668906183) (lf 15033172052) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906726091) (lf 8707691939896383438856) (lf 15906726091) (lf 15906726091))) (node (node (lf 10134659219) (lf 86867056287774) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 86867056263198) (lf 99517816152213) (lf 99517816152213)) (node (lf 1712209) (lf 1130537656418992142) (lf 1712209) (lf 1712209)) (node (lf 974963) (lf 972886380693209102) (lf 974963) (lf 974963))) (node (node (lf 31337759285257) (lf 5637693504) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362543157) (lf 9297969755648862617644) (lf 4362543157) (lf 4362543157)) (node (lf 680011) (lf 1130511269750145062) (lf 680011) (lf 680011)) (node (lf 3178761) (lf 108864805060676) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074084997) (lf 3490125) (lf 8560181070686570725444) (lf 11074084997)) (node (lf 100617059360903) (lf 1008889885857677336) (lf 100617059360903) (lf 100617059360903)) (node (lf 614467) (lf 100061195796534) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 1130537662727225452) (lf 7315693637) (lf 7315693637))) (node (node (lf 42333143932939) (lf 3539327) (lf 42333143932939) (lf 42333143932939)) (node (lf 15906349229) (lf 918820091528314908) (lf 15906349229) (lf 15906349229)) (node (lf 8560262138234951729288) (lf 1130494775062216712) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139104127590573) (lf 9002947931467330224136) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 83418980840614172431630340) (lf 810742495423397932) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857884217955877012) (lf 138549069316126) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134419) (lf 10403102742) (lf 14430134419) (lf 14430134419)) (node (lf 7986913385) (lf 8560117993903508357140) (lf 7986913385) (lf 7986913385))) (node (node (lf 972878684850667656) (lf 13691805772) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 101716906541208) (lf 963864884029325356) (lf 101716906541208) (lf 101716906541208)) (node (lf 9224371956932425629850) (lf 1130511270958104632) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3391773) (lf 127557308317776) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617434119) (lf 3490135) (lf 972891882009526342) (lf 2617434119)) (node (lf 57727112224777) (lf 711654508668895260) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412634141899923931268) (lf 109956800512064) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449944167) (lf 7231790284410349322248) (lf 7449944167) (lf 7449944167))) (node (node (lf 95118293049477) (lf 1134990677303123992) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226767) (lf 92369580261406) (lf 12819226767) (lf 12819226767)) (node (lf 59928820162573) (lf 140747891343368) (lf 59928820162573) (lf 59928820162573)) (node (lf 131407344877742) (lf 7674521151578461880332) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 30238650343447) (lf 900827139535339566) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107957927) (lf 7896026211044618059816) (lf 101717107957927) (lf 101717107957927)) (node (lf 1540295949585891398) (lf 16845930564) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 141304224719085) (lf 7305658333195195957270) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 990878240020267148) (lf 1135024762163740739) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 2056383) (lf 7896026214343152943150) (lf 2056383) (lf 2056383)) (node (lf 14832738461) (lf 1130512371275055172) (lf 14832738461) (lf 14832738461)) (node (lf 3326245) (lf 17181802604) (lf 3326245) (lf 3326245)))) (node (node (node (lf 40133852209157) (lf 3309923) (lf 1153056758496673872) (lf 40133852209157)) (node (lf 101716168319113) (lf 7527046286976412385308) (lf 101716168319113) (lf 101716168319113)) (node (lf 40136939708425) (lf 16912449600) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 130851011411976) (lf 16577781959) (lf 16577781959))) (node (node (lf 11745353871) (lf 963877533110681628) (lf 11745353871) (lf 11745353871)) (node (lf 12282388627) (lf 8264925058224903012382) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898132676) (lf 1130538755796418572) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389566579) (lf 1044953870201847820) (lf 8389566579) (lf 8389566579))) (node (node (lf 100615985488019) (lf 12080144436) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651925142) (lf 9298077839840896450600) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8191327264458147414166) (lf 16509747227) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2105568) (lf 101166210285606) (lf 2105568) (lf 2105568))) (node (node (lf 319523) (lf 7526983234382605828120) (lf 319523) (lf 319523)) (node (lf 4094009373) (lf 11677630510) (lf 4094009373) (lf 4094009373)) (node (lf 141302345474265) (lf 1044943975603830854) (lf 141302345474265) (lf 141302345474265)) (node (lf 3391797) (lf 1153049058962374692) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 1044953871946678310) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 756688304577249304) (lf 1400995) (lf 1400995)) (node (lf 16980091061) (lf 138550143057966) (lf 16980091061) (lf 16980091061)) (node (lf 1153045214564942040) (lf 1130537660177088582) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 79791760605869319544422404) (lf 3342697) (lf 140753059381352) (lf 79791760605869319544422404)) (node (lf 15637749897) (lf 9297933718055750565916) (lf 15637749897) (lf 15637749897)) (node (lf 44535120437257) (lf 138551887888456) (lf 44535120437257) (lf 44535120437257)) (node (lf 57731139051561) (lf 6789140484234552836104) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 14026924169) (lf 1134996726765027356) (lf 14026924169) (lf 14026924169)) (node (lf 31339638579237) (lf 7527082316872943042590) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707854109071898083468) (lf 1130504671069667342) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7852433461) (lf 101164599672846) (lf 7852433461) (lf 7852433461))) (node (node (lf 118209782145159) (lf 918834384642531382) (lf 118209782145159) (lf 118209782145159)) (node (lf 35737953558581) (lf 117659019165736) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709622509769) (lf 2097403) (lf 123709622509769) (lf 123709622509769)) (node (lf 3219847) (lf 17181229094) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409359877) (lf 3293509) (lf 1108004267937939512) (lf 1409359877)) (node (lf 8412526037914533249156) (lf 7896017195049270280216) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819292319) (lf 9298077846437966217268) (lf 12819292319) (lf 12819292319)) (node (lf 1990891) (lf 138005085618292) (lf 1990891) (lf 1990891))) (node (node (lf 1006739467) (lf 3416479) (lf 1006739467) (lf 1006739467)) (node (lf 59926403915789) (lf 7527091322972686172188) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455598217) (lf 138552827412566) (lf 114912455598217) (lf 114912455598217)) (node (lf 9224444023324234301610) (lf 7674728314962298044424) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7748434236364146507923) (lf 10603749406) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 900806792530427934) (lf 101716973625493) (lf 101716973625493)) (node (lf 1513262256791060552) (lf 1130504671472320532) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 7986798679) (lf 7674521155976508391444) (lf 7986798679) (lf 7986798679))) (node (node (lf 119307280507029) (lf 138546787147840) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362543145) (lf 100067101294636) (lf 4362543145) (lf 4362543145)) (node (lf 2056413) (lf 118758397141030) (lf 2056413) (lf 2056413)) (node (lf 3195149) (lf 130855037943876) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074183301) (lf 3342675) (lf 9002947964452679057476) (lf 11074183301)) (node (lf 8486322021408760414342) (lf 9298077831044803428376) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1728707) (lf 109963377180726) (lf 1728707) (lf 1728707)) (node (lf 15906709733) (lf 1130538762373087342) (lf 15906709733) (lf 15906709733))) (node (node (lf 9887797121270128132100) (lf 734173610880778264) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 25841409253391) (lf 1134992876326518812) (lf 25841409253391) (lf 25841409253391)) (node (lf 7181279307) (lf 936833943771676680) (lf 7181279307) (lf 7181279307)) (node (lf 1067481769849749676) (lf 140751984984072) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 99516339658901) (lf 918828887084392492) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339772698647) (lf 783718698434543656) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327135158293) (lf 118757658902550) (lf 64327135158293) (lf 64327135158293)) (node (lf 206716105818168) (lf 8560172037099036901396) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 1286299) (lf 117660831105108) (lf 1286299) (lf 1286299)) (node (lf 516123) (lf 9298122878036193493036) (lf 516123) (lf 516123)) (node (lf 6510321693) (lf 118759605100600) (lf 6510321693) (lf 6510321693)) (node (lf 3359007) (lf 15571026024) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208302727) (lf 3490139) (lf 1062968272603676742) (lf 11208302727)) (node (lf 11342766245) (lf 6641584557038233780252) (lf 11342766245) (lf 11342766245)) (node (lf 98531217821732469624815622) (lf 963882476215304256) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927719) (lf 7305586267904576503816) (lf 7449927719) (lf 7449927719))) (node (node (lf 1171471) (lf 810737553593761820) (lf 1171471) (lf 1171471)) (node (lf 1433773) (lf 7379472335485979164702) (lf 1433773) (lf 1433773)) (node (lf 100344827939107644646129676) (lf 16845471756) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7986913395) (lf 127552744914956) (lf 7986913395) (lf 7986913395))) (node (node (lf 84022336846697872777953286) (lf 11677491246) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135802505339063) (lf 92364614402088) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610110881991) (lf 16846028880) (lf 122610110881991) (lf 122610110881991)) (node (lf 9445872513899808129212) (lf 1153051257046138902) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1288063580369010710) (lf 1135030259721961539) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 2056363) (lf 963865983540789294) (lf 2056363) (lf 2056363)) (node (lf 123160269340830) (lf 138003206406212) (lf 123160269340830) (lf 123160269340830)) (node (lf 3326247) (lf 17181868148) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 1153055656166457382) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 774702703086764056) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564735) (lf 100067638165556) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 138003206504528) (lf 843877) (lf 843877))) (node (node (lf 13490004103) (lf 3482023) (lf 140753462034542) (lf 13490004103)) (node (lf 11745468587) (lf 7527055294175667142684) (lf 11745468587) (lf 11745468587)) (node (lf 114912455614661) (lf 1135019264605585484) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108541542568) (lf 6789149491433807593480) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1712269) (lf 810734798842003486) (lf 1712269) (lf 1712269)) (node (lf 64325255864357) (lf 9297969747952281223198) (lf 64325255864357) (lf 64325255864357)) (node (lf 7449747471) (lf 1130517865209397262) (lf 7449747471) (lf 7449747471)) (node (lf 139104664461493) (lf 135249460641806) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7896026202252887867526) (lf 963870386754863158) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737953558569) (lf 95669054717996) (lf 35737953558569) (lf 35737953558569)) (node (lf 123159866687688) (lf 1130512369127571492) (lf 123159866687688) (lf 123159866687688)) (node (lf 3350935) (lf 14497022008) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3293511) (lf 1153049060304551992) (lf 2483134469)) (node (lf 88858040197222780681601030) (lf 819738699360550936) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1441187619047702584) (lf 8265105214304626065460) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990819) (lf 1071984265065775208) (lf 1990819) (lf 1990819))) (node (node (lf 11476770955) (lf 3539325) (lf 11476770955) (lf 11476770955)) (node (lf 11611234445) (lf 100066027552796) (lf 11611234445) (lf 11611234445)) (node (lf 128107668971721) (lf 698136016694919176) (lf 128107668971721) (lf 128107668971721)) (node (lf 68726792233005) (lf 7674737322161552801800) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 46731190509587) (lf 900812289283219496) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702859460773) (lf 112160789856286) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101206729) (lf 138003206012948) (lf 15101206729) (lf 15101206729)) (node (lf 135805189939383) (lf 14496727060) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 101715094446217) (lf 112155823800355) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107974297) (lf 963864884029161516) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056415) (lf 1130533259983028262) (lf 2056415) (lf 2056415)) (node (lf 3162391) (lf 14497136710) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1105927) (lf 3473749) (lf 1071975471724216388) (lf 1105927)) (node (lf 22542605918217) (lf 123155503644696) (lf 22542605918217) (lf 22542605918217)) (node (lf 46734412128261) (lf 963870381587464246) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443613413) (lf 140754334695542) (lf 16443613413) (lf 16443613413))) (node (node (lf 95118293049483) (lf 918817891968114712) (lf 95118293049483) (lf 95118293049483)) (node (lf 11142328850567594852366) (lf 138548935098396) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15772246155) (lf 1044920334828765192) (lf 15772246155) (lf 15772246155)) (node (lf 909419) (lf 9003074032256896827400) (lf 909419) (lf 909419))) (node (node (lf 810733705035423890) (lf 11544059948) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 65424633258023) (lf 7379508369780556333096) (lf 65424633258023) (lf 65424633258023)) (node (lf 12544308438262509879316) (lf 11007123492) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2056435) (lf 101165136543766) (lf 2056435) (lf 2056435))) (node (node (lf 1286173) (lf 688195) (lf 1286173) (lf 1286173)) (node (lf 1548467) (lf 7527082325669036064814) (lf 1548467) (lf 1548467)) (node (lf 8389369933) (lf 1130533261190987832) (lf 8389369933) (lf 8389369933)) (node (lf 3490079) (lf 2097368) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355835527) (lf 3408225) (lf 1044953874765250640) (lf 13355835527)) (node (lf 11342766217) (lf 8264898035527627112476) (lf 11342766217) (lf 11342766217)) (node (lf 963880284776317062) (lf 117653516222528) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040927463) (lf 101164197019656) (lf 16040927463) (lf 16040927463))) (node (node (lf 2080497671) (lf 89620667170844) (lf 2080497671) (lf 2080497671)) (node (lf 3691421747) (lf 8264916051025648255006) (lf 3691421747) (lf 3691421747)) (node (lf 130305886871693) (lf 1130512367516958732) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577896691) (lf 17181016076) (lf 16577896691) (lf 16577896691))) (node (node (lf 118207768879251) (lf 918833285130903604) (lf 118207768879251) (lf 118207768879251)) (node (lf 100617327796375) (lf 7527172394363048755240) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415255) (lf 16846225512) (lf 135804250415255) (lf 135804250415255)) (node (lf 25636552766) (lf 101166076067876) (lf 25636552766) (lf 25636552766))) (node (node (lf 855771350710796430) (lf 702645109048705048) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362575925) (lf 109962840309806) (lf 4362575925) (lf 4362575925)) (node (lf 23623114844) (lf 1130537660042870852) (lf 23623114844) (lf 23623114844)) (node (lf 3359023) (lf 8560036937906308562980) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597575) (lf 3473729) (lf 9002902921859335503928) (lf 1597575)) (node (lf 99517413531813) (lf 6715398552731947221016) (lf 99517413531813) (lf 99517413531813)) (node (lf 532543) (lf 98961684168756) (lf 532543) (lf 532543)) (node (lf 1925349) (lf 1130534362313244752) (lf 1925349) (lf 1925349))) (node (node (lf 11342520453) (lf 3408249) (lf 1153051262549065832) (lf 11342520453)) (node (lf 15772016811) (lf 95667980976156) (lf 15772016811) (lf 15772016811)) (node (lf 119311039013063) (lf 138552156323916) (lf 119311039013063) (lf 119311039013063)) (node (lf 128108407095464) (lf 1153012773199069192) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 3422724115) (lf 900827138461597726) (lf 3422724115) (lf 3422724115)) (node (lf 93091568025198314593337364) (lf 100066161770526) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1504246260973486094) (lf 1130533258372415502) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 134706416615604) (lf 8560027918612425900046) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 13745439023113) (lf 1135007172595253302) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825655833) (lf 810742496564248620) (lf 3825655833) (lf 3825655833)) (node (lf 123159866572952) (lf 140748495478820) (lf 123159866572952) (lf 123159866572952)) (node (lf 3514795) (lf 134152767569976) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630814725) (lf 3391821) (lf 1153056756886061112) (lf 4630814725)) (node (lf 100617059377319) (lf 918817891968090136) (lf 100617059377319) (lf 100617059377319)) (node (lf 175926223011896) (lf 138550545711156) (lf 175926223011896) (lf 175926223011896)) (node (lf 7852597349) (lf 140753058881640) (lf 7852597349) (lf 7852597349))) (node (node (lf 7453250302387237781643) (lf 3441023) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11611185293) (lf 10469507100) (lf 11611185293) (lf 11611185293)) (node (lf 8560262142083443769540) (lf 10402988040) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 139104127639725) (lf 9002902895471056437256) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 46732801155093) (lf 783720904101576748) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759972) (lf 1134993975838146590) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5704933395) (lf 1130537656821645332) (lf 5704933395) (lf 5704933395)) (node (lf 1112522164304265398) (lf 17181081620) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 828746454143238280) (lf 1008918473160097859) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101717040857240) (lf 918828887621337132) (lf 101717040857240) (lf 101717040857240)) (node (lf 1728667) (lf 1130538757541249062) (lf 1728667) (lf 1728667)) (node (lf 3424537) (lf 135253218738246) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4764803079) (lf 3408215) (lf 9076870048736472842308) (lf 4764803079)) (node (lf 57727112241161) (lf 6641539521041959993372) (lf 57727112241161) (lf 57727112241161)) (node (lf 112713432342661) (lf 117659958689846) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547813) (lf 8559919828922833928200) (lf 16443547813) (lf 16443547813))) (node (node (lf 11611119757) (lf 10939990040) (lf 11611119757) (lf 11611119757)) (node (lf 12819226791) (lf 7527028273677414498334) (lf 12819226791) (lf 12819226791)) (node (lf 59928820162629) (lf 1130534357481406472) (lf 59928820162629) (lf 59928820162629)) (node (lf 909359) (lf 1153055654153191432) (lf 909359) (lf 909359))) (node (node (lf 1237015) (lf 819750794189783086) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 98967321215016) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 47834326425623) (lf 16845832248) (lf 47834326425623) (lf 47834326425623)) (node (lf 1711436585662906428) (lf 130851950936086) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 85837127663780156267462668) (lf 14362001475) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564851) (lf 819750793988456494) (lf 1564851) (lf 1564851)) (node (lf 16980386013) (lf 1130538758749208632) (lf 16980386013) (lf 16980386013)) (node (lf 3227941) (lf 130857722298476) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7305658333200028598407) (lf 3539297) (lf 1153051260938453072) (lf 7305658333200028598407)) (node (lf 12416524453) (lf 6641602571436743295004) (lf 12416524453) (lf 12416524453)) (node (lf 1646665) (lf 14362001472) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 14496628744) (lf 16577847527) (lf 16577847527))) (node (node (lf 11745222795) (lf 107212853379100) (lf 11745222795) (lf 11745222795)) (node (lf 12282405043) (lf 7527055295275178770462) (lf 12282405043) (lf 12282405043)) (node (lf 130306960629957) (lf 1130531059214909452) (lf 130306960629957) (lf 130306960629957)) (node (lf 16309182643) (lf 972885281047347212) (lf 16309182643) (lf 16309182643))) (node (node (lf 100615582834823) (lf 963869287243235380) (lf 100615582834823) (lf 100615582834823)) (node (lf 135801968320663) (lf 918826688598081576) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804653068487) (lf 15973179502) (lf 135804653068487) (lf 135804653068487)) (node (lf 2105596) (lf 130852890460196) (lf 2105596) (lf 2105596))) (node (node (lf 8191210140077751713934) (lf 6346391613663047041048) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4094074925) (lf 9298077843139431333934) (lf 4094074925) (lf 4094074925)) (node (lf 141302345490649) (lf 140754334285892) (lf 141302345490649) (lf 141302345490649)) (node (lf 3195187) (lf 972886382169604132) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1597587) (lf 3178821) (lf 1153035866164822072) (lf 1597587)) (node (lf 125906229502117) (lf 95667712540696) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228243487) (lf 1135006070465888308) (lf 4228243487) (lf 4228243487)) (node (lf 1925351) (lf 138004280311912) (lf 1925351) (lf 1925351))) (node (node (lf 13490135177) (lf 3187075) (lf 1153052362329145452) (lf 13490135177)) (node (lf 24741897609229) (lf 810733700471226396) (lf 24741897609229) (lf 24741897609229)) (node (lf 119310502125705) (lf 1135030259721961556) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906726059) (lf 8781478916191355863048) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013707411) (lf 107212987596830) (lf 12013707411) (lf 12013707411)) (node (lf 134702322573477) (lf 963857187447767070) (lf 134702322573477) (lf 134702322573477)) (node (lf 5436448841) (lf 1130538755930636302) (lf 5436448841) (lf 5436448841)) (node (lf 7986896983) (lf 1044953870336065550) (lf 7986896983) (lf 7986896983))) (node (node (lf 1261038683667218452) (lf 123151745310784) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 31339638497305) (lf 819749694476828716) (lf 31339638497305) (lf 31339638497305)) (node (lf 1558296054108602394) (lf 891803996086911014) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3211529) (lf 114362363281476) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221568645) (lf 3359055) (lf 9002902928456405270596) (lf 13221568645)) (node (lf 127005875364007) (lf 10201071640) (lf 127005875364007) (lf 127005875364007)) (node (lf 680003) (lf 963870381587300406) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 140753326931995) (lf 7315693605) (lf 7315693605))) (node (node (lf 42334217674763) (lf 98966985793588) (lf 42334217674763) (lf 42334217674763)) (node (lf 15906218125) (lf 112160655638556) (lf 15906218125) (lf 15906218125)) (node (lf 8560262142083443769480) (lf 828747552714588168) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 130307497500845) (lf 9076734907762302648328) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 86321931657363) (lf 878300894926897196) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002857885867424645268) (lf 6715389554328785485864) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309182611) (lf 16845553686) (lf 16309182611) (lf 16309182611)) (node (lf 7986913337) (lf 8781478922788425629716) (lf 7986913337) (lf 7986913337))) (node (node (lf 972878684850651272) (lf 1135019267223158860) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 516157) (lf 1008900880974118956) (lf 516157) (lf 516157)) (node (lf 1810525) (lf 891813891691561016) (lf 1810525) (lf 1810525)) (node (lf 3440925) (lf 129756331606096) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4764917767) (lf 3359067) (lf 8560226107782356140102) (lf 4764917767)) (node (lf 57728185999369) (lf 7895918118056491204636) (lf 57728185999369) (lf 57728185999369)) (node (lf 1026930679425286276) (lf 963880277192015936) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274567) (lf 7305577260705321746440) (lf 7047274567) (lf 7047274567))) (node (node (lf 112710479093893) (lf 734173611149213724) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040583343) (lf 9297915704756752678942) (lf 16040583343) (lf 16040583343)) (node (lf 59928551661581) (lf 140754333794312) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040935598) (lf 101164465455116) (lf 16040935598) (lf 16040935598))) (node (node (lf 47830836387863) (lf 918829986596020270) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107957911) (lf 8264961092519480180776) (lf 101717107957911) (lf 101717107957911)) (node (lf 1540278906820018198) (lf 13288128539) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 141304224653501) (lf 7674674279463350894614) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 990895282651873428) (lf 15033172003) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1466539) (lf 8264961095818015064110) (lf 1466539) (lf 1466539)) (node (lf 16980353181) (lf 936856480001851419) (lf 16980353181) (lf 16980353181)) (node (lf 3162407) (lf 134156391448686) (lf 3162407) (lf 3162407)))) (node (node (node (lf 40134926082057) (lf 3342691) (lf 1062977069904658536) (lf 40134926082057)) (node (lf 128105521160357) (lf 774704903452196892) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729796874311) (lf 112163608428616) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781927) (lf 134149546344456) (lf 16577781927) (lf 16577781927))) (node (node (lf 783713206178758790) (lf 1008895937198424092) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16308953267) (lf 95668115193886) (lf 16308953267) (lf 16308953267)) (node (lf 8117504253868195217548) (lf 16845488142) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7852679253) (lf 1071975467966119948) (lf 7852679253) (lf 7852679253))) (node (node (lf 118208171532435) (lf 1135006073083625524) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076626847213796245654) (lf 963862685006069800) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571222) (lf 16510050422) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17249042656) (lf 14496874534) (lf 17249042656) (lf 17249042656))) (node (node (lf 352291) (lf 86871619387416) (lf 352291) (lf 352291)) (node (lf 8389107757) (lf 1135002771931168814) (lf 8389107757) (lf 8389107757)) (node (lf 141302345474257) (lf 1130531063107223622) (lf 141302345474257) (lf 141302345474257)) (node (lf 3424565) (lf 1153055656032239652) (lf 3424565) (lf 3424565)))))))
set_option maxRecDepth 524288 in
private def p30038 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x191c8f55185852e0faa410d185104147be0fe866b06a608ca8f6c6ef0e61479e02491e6a3d719d4138868ea3d307f43368232a3cb10ec8f28466a3cf12a422f518b83fa066c1a3918b011147962aa8734a17f002400b90be910f1e8c40788870d15478e15d82af07d5478688c882ca3bf0cac0a8456990d61f922b2c5690aca16f28eec6c50b07189c38845818b0216ac2c151db80ea44b28ecc65522f5473622090be8007014c0b48003010d19a61a991cc8ab719a42ad8466a3af021c3d0c86b0f4147560d5806501490e0633e806908e50dfe1bf83d70701474e3248692a2cf07ec8b351cd83fa47328e8c56d08e5473e004818aa39b198402e823288db110c23651cb83fa04540cc8347046605a43f187b3911a1eca19fc06f08e10cee19f83cf067547262f08604a22f01d488b51c782ea17942bf51c58ad611b28e1c4a50c961a328e0c3f507de0fc45ce41919f1e0674797418d832200540c651bfa37e47047ba82591f21470612e825f1edd46fe73c8e6f04b639aa73fce5b1cfe0c4473551bd8406010c1104719882a456238ac3ab074e2892365c7190c321c52364c6cb0c2e1b228ddc7050e0e31d28dcc7770c1546de32c8228a36b1a6c36d41f587a60f342f181f486cf175c3bb436186ce0d841f551b3884a0de28d8c6150c2e1b6a8d7c80f110d08460fd802f054e08428d6c11d02a11ce63a687788e6b1cd43108738a1b7072486d85bc8c1b11042ea84608c1718342d0860a901b22f41e5881d101946ae45b88039136200a8d4c4410caa11828d3c7330e620ddc2be51a586da15f20f0c1c703c1468e2f18604a343081c1488020a33f19bc36c519d869208ca8cdc2c50db9466616d867b0db90b7e16f86daa12342443a19026a32f19e436c519588760184233519385c21b7a448c88d1121464617b83eaa31f0cf41de50218e7e40828c6c0490299462e11991898dc21e728c3c0850fab1f548c2c8a10f3d20ae042882b113e1e728c1c54b116322c44598848a3031c0c69b517f8a9645f6454884d913621328bdc441095600fc22f46f58c621d3c37a85bca2f319bc3475177800e1f4c44f8780914b104c2174791914a1e4443785eea2eb1a245b6489991521d1c3c9c7931131114621c8450a2e7227c41551718b5216ec27f516f83f60842502c35314091bc63a786f0a2db1d743bb516b887218e42428450a2d31ea43eb46f18de216f28b3c30d0c7600cc1095165823a05328b1c4c50b86138a861c427218545668ac85eea2c3070c20d815d03cd457e0e1841f01e207a28a1c413228545761ff86af0eb1456e2f891598866455e4398875103107ce0e481f28ecf17042f541558bb61d9a0a7c14f001a055213ec203007a195c194827d044d1e1e024845a8f0b001c3c387848d431a84268447580e611d28aac5f122a71dc48a8c7c310d91ede44d87b688eb110c2bc867d08e9453e3258458a29b18ec108514b840a09b41b48246a293081433a82710489451e17b837aa28b01240a8514387ea10ca8a0c019031544fe203840b045111be221846ea27b1104101804b0041346e32884f708c1346668d8d190b7944ee32c804b08b9209e4358826a27322843ea446f8ada125c23751378ce644ba89ac11f07d544ce023833302a11f762b587368f1f1e3c3ee510d804202de0e680b685af0b5c16883ea8f8f44343e35131888611ba897c44308e144b6221912ca25300640c950bda2521f1a3e6c7950f99210685e8840a25b1a04238512b8cfe091a124c205049144a6459886ca24f110c23a5125a22217c2891c4430d0211d2890c2050d0209223d4c8930f5120fe459883e8f5b22343d648899126222288fc5d509fd44762eb840722371d343b351199142208288bc681048d44564448893104521564598854a2271ef443747958f2a21023f5c8a70fd54446859886ea21f2154886c8b31145217643a885ca2171e4c42c480590ba21d44025103838e440a884c82710d61f6a071c5dd01c5441e3ff889b0f7d440e2ef9102a20b20844508882a20710340f051018e0a0fec3ab50ff8ce21a3287ec6490e26188434646978c2a1cca34ac6950c2a1a5a87dc6210c4e1b6287cc6150c2e1b6287bc43511591e6e3cd88b10ee143d63b790f38f86228a878d0b321c30fe487050ef885e0f041ab50ed87060f7c17250eb840e08241f550e7a1ce10c2874c17b0371439e21b8770a1cb1d3420586c10ed1438e39e8fc6a1c3174c3828756a1bf204c3dec8a70f794376867842ea1b704940f950d990261ff645387fca1af111422385bca1ab14d42a750d38a6a1582070c0e1043a0b0a147c2f7051e100c1f550d18382174c0e94755873a1c142178755219f42cc40950cd880a051c0ef50cb83c207742028150a1930bbc1ab50c7876206f2862c5d30ead430e0e4817303e54306324868ca17f195422f47df8fa61b8644f87de8dbf1b7c30f86e090f322f440dc42f0f331e6440d47838f0621e430950bd911e22e2048c3b1012205dc0de50bb8ee242e616788b90fe7223c3f947ef91661fba85bc11d004142d60e481f4a167229c45250b1902242be45987c6a15b22ec3e7c8750f9d1f0e45988b08f2f10cc21bc8b111662042071c1c701c610240f044358f2e1f0a0efc1c703bd0efe21b83bf086942ae0e085c707e6074a854c1c3082a079a853c0a3037d) (ReplayFast.packedGroup 6 0x4a5e06d8500a52b05bc09352938c9a0892948c5ab0c09480e33a864d051f480c1228227051e0892406c659044d1db6406876ca51f1964112528d807e116a945c2b704494a2601e8220a4fb44e41c68212a43301a490c51a7828e1014449c5dd03bd141e33082570461140628085a50a0d0b8e17188929ee3469c8a64167822a06640b342b387d60acc34f80ae9e3317bc3fb886e9e2f0bdc19a4f158cfe0912789c2970c6102be057829a9e0b43e48bc4ed98cde4a1a421cf711e0a11dc7b98f15096a12ac78b8f1302163b648a684d91046210c29385e90efa3c627b8cf730a1a3dc27fbc4d722d53dc67828f731fee127c7b84ff79fee01a493e52878c8e1a3a942c5d70ec14a0e3de90aaa5030f440f0527f86be063a90ac05d242949f628791270cf23fea93dc679224d49e62ea84fca29b00c48a652778c82114a93ac3cd070549ce01f864b08b949c62d68608a4df0be4093526d8ce247b2935c2fd024d49a604e8694a4cf478423352658b5a1812931c26f00ce226a930c84310453c167828f73245a14347b8510d83e216ac886525f8bc607c292cc0a70f0948b60349130a21b07bc0f883d707b216b4093910ca437133405b4d8f9b1a363c2de50ed884a43b28efc4d908a1469e882923aa2c748ec31c80351106446422945698ad247a28a6c4d922d543ee328845ca1970f341bd502181920082459d0fb248d229e2f190b49143176420281e0913f17640ee489b85b6224e33d8244911f1eb4003488d8d0211ca43fc67308e521f60748784824b435c09248758cfe469a123c26d048d21ce0e390ca90d7110492c48698366477a433c66f2459156e21d855a90cb018490d48638e7a4082430c1fb22992076290916283a707040e941e9838607a210ac1fb0429083e0fd820e842707ec10941d5838207520ebc1c103ad07460e081d083d7070c0f541e78386079a11ac1fd046908be0fe822e88cf10ec233423183fa08c23e8c81d0fa11f1640e87c48ff321d43fc485190ea21ca41ec87510a1203e43a883c8f7321d43dc478d901e1e323d1c80f0f451e9643587a48f1721ac3c5482f90d620ba055c88f015520ee447883a9067223c41947e9911e1fa23ffc89b0ffd1fde45387f68797229c1e54837914e20da404c8b31011200645988008f1322343c448439126210a17ac8a105e91e9e45087a68f03227c3c0461390fe184a42fc87d0c25167e434859e908f218c2cf484590ca167a404c85f0b3d1fe6433859e8fef21842cf4539908e14e23d2c8450a710f2e40483ca85eb1fdc17a47898ff20bd2055c7a50155001e3c480068f031e04003478b8f16001a3c6c78d000d47763ae864f23b9497633c846ca4b717648d151e980c247a219fc443067d46de10191b6842318fc10846a1888a1a820aac74d02a9459e12d91668f0f11043c3446f80e611ba89fc203227d346e2208d1aa29f11048a741278396049a37cc74f0df10a6e103829a848b08141224243840a090a268c44509a1076e0e381da83bb071c0ee41e3838e078a114c2030451089e10182268447080c111422584060892120c2050481116e220845a88c3110423046a78ea21a9a3b2c74d0ec91d8e3a687628ec31d343b04473888611ca181c2090605150622385408443080c11041f1839207c20fbc1c903ed07be0e481ee8ed31d343b450c58802431222ec44108b91166220845886ef01c41bb522f8cfa48ba059c2070165483e036920ea24301d4890513b888244ea872c5db21c9496627a845ca4af05ac010525586420faa929c49f225d202e2cf83cb1016219a928c069249f19e4897512d893e01a48964381893e110c2b5838089f3194427c428f884a0a3a405c87510154936033827323ed1f9e40787e6a4970a0c1de521584aa4852924c4cd0a050d761ae83eaa48f19dc398512b807e12ac8ea4859898a167c42c856086ef08141bb912a848f0814123824506ba0b5a8fbc20523ed471633e91c4a48b21bc425c8a71095490e1369116a483437c21641258de216f40928540a47f00640a9512380ea448a91ec1fd059608c291dc6390d15114e21c8452846707f4119521583fa198490a40b38d3e02ca91cc40707d548de13683690775445e1029116a46b167c42cc8591136218a88bc369222d48ce0379126a3ef19fc8fb51afa35e1e8a912c1af2449482e2bb920aa4631f9c309880f10fd474603991d0a45f110c039857908e5472e02e91caa45b0a1c348522b8ce611c6221806908e11eae44f87aa81e7029c0795229803203fa913c1b1244b00ec05251e78c96479a403c8b3100e0f2a8fcc67323f1462e129918aa447187c347522188060cf290fc2870d294876323808aa4370d1c8f45219888619cc2508470a42f081488b445f8882117a3d7c89f0f5d48561a3823289f3110402284f8a4271a643595211822a05a28e8c673088612748e8520f85b24522906c6230c4a00822b4c569105d13e627d845c89db13e427685bca3f3192c8fc520b8ae216f2059c2d3056202cc14d52098cea1a3a43dc8a110f6184a903c24b0d1d4816338868ea407081412352018ce6124c3258692a3ff208404151fd89521a528fdc32b0e2d46760fe80550cd64672045c69b0d8d02260448001011547e6249868ca3ef0dac12351f5887200ac22951f38cde1b728f3c44123cd160e2c186c2a3e3)) (q (ReplayFast.packedGroup 6 0x72c0e6920ca867125c92754319ac211ec6b6542f89be1224228542d8f420222298c6010a6150ae95e8450a42315541a08053032e4842a14c6750489509e2b5837ca84b105421847738ee60d3c166428f8d0201d414754238652088aa10c0c303a9507e2e3934aa83b440c02093ee830705fc0c18020a8030ccca0053438b864d0a387c70d0e1e18c2a0dd32722a217baa0cc4270bca06140f954178c42185438b5415898212e43399126a827109c0b981eea82317940ba81f090b7145c3ca885aa81f17940ba81f2a81b1084a05c6d721755026213818103dd501e32a92cb08be037c0f1540583d2417e85e85eea087410c75d847d20bd1d6e2e587090eb645f486a5403881a1d929e2c5df27894fbe2ef93eea7930fc49e454018cae08a29f9c5df27e54f5e20293d6a2bb170c892915c90fb21f40eb53ff8a6a2022272c5c909c94ff60bc81bca7f70fbc1ce881aa6d31dbc99d839d26d14fe639190d2a7ef176486653f5916e1dba9f9c14727dd4fc606c9102a66f1c8c29a84c50b924cdc3b753ef881a077a9f6c42f27d710dc3b753e981b207729f3c7770c0d4c7e2e9931ea7cb17842c48604900320043fd50b98dae42e43b953e38cfe090a9e8c4230e5a4f429f0c06d04814f7e917888d06f54f769d888a8a7b7108c3b853d987ee082c1d08318a7af051c0ed53d58ca608929b3c12926cd4f4e39187478e8e4cec3b753d182ca1dcc85681eaa70303c49c047f58fea0b3a9e7c07104811fd63e787f4a79b195c3298768a7971b7c84c53c9851a0aaa9e3c6af0b9e1d6a9e2c40d22354f0e2e7915ca78302741d981bea1eb1c8c87a8756a77f1b2c81a53bd8b2a4eee2f08608a773189c36353b7885e4ed640893b38f864dd29d8c84d0a9d4ebe11e91b2a75b0f1421753ab8e464ea620b876e912b22543a453a790ba15829d2c40901ae076c09f8145262a1694046802123424e8e08280b6a74314d4391854f11621dba9cfc7c3273b108c9ba539b80e606f29ccc52d0baa18129cbc0d3019600829cac2f706714e4e29680db0d824d829c8c5ad0a054e3e22484fea71b13fc9c5c65108bd4e261fa90dd0ead4e1e2179385a19e1d628d5c879264d0d5e396835723561dba9c1c4c509c14d962049364a6df0fec9b753818836059439481eb06ae200c3e5537f82a606e29bec67b04854dee3e19324a6e710249b953798f8a214a44ec79911394dde86e87cca6eb1c8c3b753738bb24c529b8c0f103d54dbe18b87ff11521d5a9b6c14706714dae06b9102a6d31c1c3a353678df60ce21aac22d06a94d9606b81daa6c717842c48606a6c34994281535f90a217aa9aec725267a4c9a9adc3970e4a4c9c381933c8f9b172c88045198f9a14629acc5e321851db639682ef0ed94c862149320a6af108c3b79355a15a07a29a9c67d08d94d462628840a69f1b5c3b8534d8e4643d29a5c13303a54d2630f868ca68f42cc8804b4b8dae2d2a420c771108214629a2c5cb0e061d5a9a1c4c509c94d0638190c4a67f1b5c54b533d8e8e4cee3c988b6a673203c45d53378ff222ea99ac84d0a954bfe32792ff0d8d4cce36b8772a6631b5c5f7532f88ca1cb429a855ca65b1c1c650532b8e5a1dba994c7c3264f1074992c7250edd4c8e1fb85c9018604ec0eb532181fa229a98fc41d0e4a43d4880531d90761f0242ec85d11754c6e33e8470a633195c111531789a216f298ac0d703c11ed63de87b4a627193c38986270d854c460238220a61f055c38d837ca61b2bc40618a629ebb14bc34a4e918bb20782733c073226139967ae8e6700c2017c7324e679eba3a4402e8e669ebb014c02a80571eb94c2e3269309807a0892983c19d254a1f5404453058b46049285bc06b216d4c0e3368230a4730bdc91c4303823e0c0a914c06b2452064a3f8c63b00521e7c3ce91390dc22184109850707ee0a3433080550a0e08cc177841907961fc4167530180de493a93bc54924ed21ae32c84a310d50b8e03682e2a5ff189c38b52fd850a4aca8cdd19b046121f605c81128c23010c11241678f3a1ebc370879f03fa4a8c1a381150c2208bc43e8166a593011c96446f38de60c0a147c65900960a3a97dc0470cae0ccc11352f98a42293a97bc8570ab94bd6022845aa5e7124422f52f18cb2012c23052ef902610c2976c65f090600a431d92d48d470ab4351829aa5d700ac04352e98c4e185c38b52e7804a0212972c02525c7014404252e18cb24b4296fc269222d4b762b6849111194b6e13b8329044d4b4625192d0a5b322143d08084a5af009432e92d5910e0212969c65925a3012c22f456789d213c42b1c5670ac616f2967c2cb0a0d4b360cb8086894b192c252886aa59701248e6486b808a21aa422c4e510762112901c26b24054b2613f864d25870c9c113430f861e4b0a963c073226d4b163228450893319cc24c52c38c86084a8efc64523bd132e26586a6a58319cc34852bf85ee0df295ec8290f46021295dc02501014ae63338230a56f01d412352b58cce01541658085231208c2959c4af0d29126624c833ea56319cc24e8692a55f4ab41238615044e089418d82ad05ae0fac1b18240a55b0ad41918220a5571a0412252a9855a0faa953c06701494a9601a830d04254a8e02e834704654a864268846a53f195c113529d85ee10941be529b8b4215fa94cc615225d) (ReplayFast.packedGroup 6 0x123ca1c40658086019201ccd71007206246cc82c106ee369c1278d9086ef092c32382b927aa09ac02192870c3e1b1c8b8852b0d290b063238675240d09ae02593d4807335c40c4803904d6332c70e82571b4d09ae6b883d30ca6092c15c826b284606249ea804b008e008c01c82c128b6332c6a38d1100a238746f28d2d1c4a34640cb91ff28850b060e585b10b6e0724038837706d2445c2bd819284d700e40c48ccb1c3a097c6e341898072092c2dd85a903120b0434d865327aa0ae4021804b09fe3544657945b04d532be6c58ccf1976095465f426b83121a6c12593d500120b0401c889b04d632bc65c8cb71b86097c7084cb99ba2097c7174cb78a1e344c12f8d0484d7194c135469b858200e4125869b197232fc6c78cb7199d32e6125803905821a6c65c8cb71b5532e6125803905821a6c69e8cb78c8e482234dcd89197232ec1268cbe8583092c34d800927aa062401c82c1057e32dc32392050d2a1a3c33a8d4f07b60f843be81130b1a01aca274cb785820afc125869b00124f540c48039196e3432160c24b0d3600249ea81890072348c686807500da372c1608d0b198d348e691824b031216ec1f283db0b52191c76c86950d1e12a433a84ff02020b941764d4f99ba365c1278db89a47092c34d800927aa062401c81c7039a039465b8d0d1a03191c6a84cb780da044a34dc1890072092c0e583db07c207346918d4f27aa0ae4021913d1a023544363861f0d36044ca2d8cb7225e449c2c5856d0ad6513a65bccb71b464e1c6fe82571b3d354691194469a9f348c0c48039049607340e483d30d2a1a3c254861f241a340436382e7057e335607f811287a700e41e94caf998e32bc2878cd49a4700e4323865307a534366c9918f199d34062dd85a901aa13fa313c04102250f4e6a78cb68313092c6cc8d011a1a12bc295852f0312364c1e986150c2e0914173877d28e50f4e680824b1a1a12bc6cc81891b2600e469e8dab0a5e14ac251810f07a616a431382e7048a188430f920d1a461b0a313cd011a1a12bc6cc81891b2600e469e8dab040a14bc29584a3021e072c1e985a9039a512436386c90042189c691c04d23f633920c4cd0d0a5e14ac24b84af1b32042412583d30b52194c15c808b0d920624a118ce58efa1d920c4c18904be33920c4cdbf03123742686cd011b32092c686865305724acc1258d6d04ae097c6a88d5523ee508c6bf873d1af534366cc8d4f1b32092c6864d019b32092c00493d51a02353c686d2fd1a4534066cc824b00124f5408484af092e364c6c68dcb1a1a1454689825d1a01372e33d82db236936366fe825d1b19366601c8cb69b2b4c345974d8b9b2a47c2691cd231b13362c12c82531b11362e6cc824f1b15353e6a7825d1ad90b06160825d19c936ae6e5825d1b1534f612f8d3c9b274c4c6d5824f1b254c4e12b825d1b1147c66e582571b31463e65d82511971365612f82531b55363e12d825f197134f666782591b2506ee0bd81ba9a4719d4a254ce59a2637f428a8e2e858316ec2d885a90b6e363c68085151b29062628a8d0480cb194c16082248073062401c91f11aa100e601c8d550496093403241898072092c6aa8d6d04b6019201cc039036a35aa032cd231a9d00e61258d230072072c0e48d3d00ca062c0c4836d06d2353c672946a9a4700f49ea4ce58d2a16c42db84a1096a15ea01cc24b286a008c01f803d007200ec8c786170c3e518c14e86b90d6e33946a78d5b0c8a04446b284d91a4608543ed8827258a453423b86911ad9348e691830506224c4c6bd5463a86a00e401d803d007e04442dd85a909fe1b241e983e119ca353c6ad8d231aca13646c2875d067a518c6bd54478c8e1b1a960c6472581463ea1a8039007600f401f824b0b7616c42d48111013213fca2386150d86463c3ae86090b2e35aa8c7c3d307c2463aa23d435007600f412583d307c2511c327918ea88f0f4c1f086c3231e003c008870f077950d60ab824b0b7616a40889469020a51bc052810b241a51c4a2384ff286a1b1c173868f04964834122946ca86b072c0e69434a88f16c42db84ad0956511c24a857d040a51ac421547387a616a436486c70c9e1d92a38c1cb039a18a43158020a8df019ca34824b011e1a54a36cd4f28d735441288d6ca8d3092c9eac2b927a94b6e32b92daa8cf193413d86908fab1f548b354458caa51123efc7df22dd461e3228037230e45baa2dc2d928b551961278084a8c70c442a48c22a8c30da4120545f801203fa930d26108a1517631a82570d15516e0e681c928b301b407f4da39c22095c6d1545787e651562e38718a8a7457ca28d0b1086134662448de49a17346468553878a1635da955c07525554b5e245863b04ba4b5a68cc50f1a31380e2e993869a3314347014d0d9b2a09747174d0b8b7616c42d485b71a1a34642858d0aa89f0e0c1dd544da64e42b48b0488f911e04f2a25c6470d2150d630d861d0041129e328803f094e50d2a18d4311ab55126314861b0a561b1a3adc1370eb547ce34d91f2a88f072c0e68441007e0082a22c4a308b1510e93b8d2ca693191c9a486c6a2d345a4063426b8cea09aaa00c047280109ae135868ea87f1944a1f5441894613cc22c52ed80ae4bb2a1fc4f3011550f602b8466a8770ccc0a954398ca250d2a1bc36b0e6550d6279845ca41b))) (q (q (ReplayFast.packedGroup 6 0x441e09d9106a9bf1b5c60254dd829e04d479454db85fa0df2a62c5d329895336a668810a99f105ca6754d982ae1c6c36690eca9af1aa437d8768a9ab19cc318534f88264d3aa69c5350a9952562139494a9a308dc87654b1a9621efa992c387264943c68788813299f0e742184357883a0d5a747d41302e63a3c68c54cda15e52e2a62d4c521c1532e1fc85cd0276074aa64c6150e25531e3de81d298370974817480d80962032606cc1b181a0e646204c1b87120e3c60d5107a20e0c5aa62c8ad086a44f2a45d48b1f21530e2d684fe98ab1c9462a54c1a94e2042154c3f105510aae1f882aaa80f00240a642198432501aa5fc42303cd52e621181e8a6074c0ca5f546da97200f419a5303a60651b2a5fd30318813a5e12a8e96a97b1abc64a54bb882210b29aad3db08464d52a5cc335295608928c2c6530d8939b63a89184830306040be802086a310746c7835103cd39ae73c8e6d04a239aa42ec85d0ab952de29e85bca96b0fc421954b38f9652c63db819e8de31bc43884611a956184419a54afa1664d12987c423261d52b64519344a61f42bc3e1930ea9570cd432b8338a3ff0bdc8ff54a991761f3c6a354a78f86363a3cdc4210f3552963de88132947105c21954a182ae520aa4fc7c3293b10849a7549ba19e4312a4bc5cd292d526626b8e24a92f04d42a954958bca06140fb54798cfa1cca74ac7290a6a05942b04e8fa8f20df2742ce8f1d0a096c74a5493a9063c541be5475a8ea39bc7be82571f2152463be911a8f6b1ed40d1548d8b9a5232519c5df27de0cac3b44a09941228cc5b5548f8b9a0fcca46c13503a5522e1288f7ca59f05dc9d74a3da59e2dac1d58a3ca91304d486a54878c4618a436c4a33872a0eac519547f8cea51faa42c01304814f1e38d8157278d434620090d098ab1c8c62a4eaf88f63abaa41c2f706f152060f9806b216951fe347821f8806087aa3ec711066d51ee36b8fe0a897512c74b421f843e192419b54798cfe01b41225393884638bc0b29392a8ef51dc12c82531ed951de736824d1cd551d6a3a825504a639e2a3acf8104be39b2a39c42126e90c7618e83eaa8e3400c74b82591fe151be12d8f6c9e0701b40388f02a8db0e5c51e546ba15a4f6a903d207115d51a620b945ca8c7055c1c1545d886620443e1934ea8b7173c26e8758a89f0024120544b9d1a0944766544988220e442184a0994120e941c88b5e941328cc1c78a08a8870be408e8334a8830fd43ab54398e72361aa1ac393264b0efc40887c3082e4c92407c403101e0cd2a11c41723570e4c8d5542187b20b0aa03c1490669500e20b91aa8b0305e42348580a78f363c9c9d0ad03cd4c3e6c7930f03cd4e461d383bea70f0824957536d8b424e429b3c5bf21994d2e3a8829307d5495e0b89256a5530fd49548432a68742c40f3532ba1661d6298ac5d30802074c87b90c494df2a541168a6ea62701c4122530d8e220ce2985d1150d654c1e0a1814b00414c16388833aa6070ea41c98a32a5e7437c21952ed882a0ea4a288d46a5bb10cc85881e8a59f0e9c1d48a08a2c715248b152c58826105457e52b7a15e457a37cc14100410bee17d86f88f731ee440c49e193c2279431852af85f200823fad15f083e1fd2789d0eb1e260faa956c04325252f7e2098bdea553204c8598d12a54b437c1df4bdf88222f7a39bc6190c2a1cda947c80f06794a2e44487d6a50f51448b0527f88060c6c9545277808a1182939c06704810b361e482cca4570a4c265522388224372906c41503d1481e3cc8432a3ff109c1f551fb8fa2348a8fbc3a9086147c621482e4a3bf010c9454cf58f3233d2407c3df05851fb640787eca3af10140ef416780ba059a8e2c5b3260909a613492aea36f1984a2e51b58bae4e4a8cdc681256d3dc62428f70a31701548c54d7b8caa35ea65fc643197d342e28e8d0a8eb70fec3ad518f8a424d0a8b8c40526d944f61fc934aa2270974976509180aa4b3a812c02f23bd1e96091927e8a7310fc3d241c5887e14e2055c1c501551e26100878885eb080417a4d9787fa365a717c41d265534462008d109c4b00dc9624e1d80c24c0a708c657284537f601a92769bcb0ffc9e34dd188124c526e3c04925e5370e13b92ac9b7f01cc96e4db9888647122adc05f0ab51d561fa87548de7424439e874120490c8619086f2999f19546674dab80964a3a6d3c5df28050a06140930a9b4712b4939488d80ea22326cfc04b236d366621190af0f86363c0f3871b02ae15fa6cbc5d12841364e2e8843121be50826c8c5c707f217bc889941e9b1f108c3b74d8d8802174c3de90b303a64d9c8624d8b846e46ca6c4c4170e464fac67a4d7b88b21774a034d6da15e1f0c0f3834b0edd354606b93d69a9f171c2f74cf587520efa679ccf519e616f2447c0a7005a223a6a3c15f03cd34f62f78d2da2a21dba691c4c50b92167a68cc173084e0de2689c3f5268934462e981d49a1b17740f04d058d8205521adc03d04f24f521acc35b078a0d6242dc53510b6157a379c11f0de5141e02a8506999f01242304ccb895a48aa327c0370c8a114a2c1c64f0b05331e3008774997f0c441094cbb8ca2510265cc06b01fd32de33680610dc2466a657c0370c8a45ba1e9c3d3033a475c3ed469b8c8a4c1a1e9c64525490dde3e987af02d10b0631c84508313) (ReplayFast.packedGroup 6 0x1d3c10186310cae1f8cadb873b0ad61d3c2d785b50e6615fa3f1c74f1c6a1cec2b58e1e800709ec1f183dd06f209e41258d452b46000cace87e31a97120c2448ddc8fc709e4ade8cc4800739943a780030e66336a001c7e30006352a3f1c74f0e663532001c3470336000c43292151bfd000e3a787e30fca1ecc3d08003010e1554015873b1be1352e3a795a89a8b09e4732827b07c60f741bc824b0cb635146d68cbd1a8236846db84831a961e748b991e49a97066c24180889a8b09e413d824b1a8a19dc71a8cdb1a9a38242419215033650b43f24d4584f2399413d83e307ba0de43418d45068e352430a874f0e9a1d0c3888d4a9a8b196c13d8279049608cc3f187e50f661e8441787350aaa57046ff8d45198a066c001847709124b4c6ee55c184f2119c23b95bd090656fe969959cab7b11dc13c8cd108f64b4c66155bb8e462f724c8c723132156e66f384851c1d56de3a18e4aab6b386c3a08dc4ab6719646e355b19bb21d0472755af8ada399aad6d5ad08fe12146ee55ad9bf211ec6f055ab8cae1c42ad4c7331b6d1b8e33c86e2ab4f1d046e455a58c2a1cc2ad1c7510e9e080c22086590c61568632b873f1c65567e3a18e3c894f38842538e0eab3b37fc6f4847d19a14986969852925e1149e26b863d24c2149a350c6a10b791ace34c82a70d65566e19391bcab3339ac12e82571ed952c609a94b12919565e20b95878b8a561aacac5c10bdd52ee1c994ba871705748b0838b2965114e015863d08a53b1e763819d1e9951c6a388253049a3a32ac9c27b255951960149464ab230adc6d552ad856e4ab28cac66d2329563e7b78f7d049e39ba10ac03704295636aa993a8ab172f043578c8ca80f0054a03558982ba106c74354cda99a0efaac3c3f50bde34f4437887721661e64a20873f0861226644c9440ab0b11942ae55838862455c2f95581870e10baabfc5e90ef955f6339846ca99f17cc8ab94ceaaf70fbc1ce910689971ad426555798bd255de3be8d04a7bb1f3438493dcaaeb0fe40e9542980da50a2ab9c42303d555c62108d3caa8f0fccaa34cbf806632faa0fc3f9283d1fc612b87f08edb10743b653df80e64f7a9b4c41726d155be20e8bd6aabf0fccaaf5153a2a617baab6c56d2ab53aa675484851d8155ae19b92cb066955a62e185c11361559e1fe81d4aa8f0ff4aa3532b87ea4caaab2c01300120392ab1d41b173d55866cb8b9eaabf49040ea529582824a5287bd0f72785557620a8d46aab701cc23955598d0218c29c9cb9f27262eba7f6c4fb1fd9555e14c86a6a51f4a3c22d553baa723aa4a9d8ec0aaab101c3b45553a6be22ea696cd2d0be1554620b915aaa9f17cc8ab83be9dc7137c771554d82420532aa5c5df0ed1552620b9154aa8f10045d95545891241028ffc1c923fd550e96982b70a014c1e98381deaa83111c31686230e661612a9fc3f303a954e6a9c904b08fa4192a9ed5391d5254ee23d8eb0aa73120c244903aaa6f170c2e08c64aa6b170c2e08bf0aa670fd4a5152958a7a4a52569cad3077d4c360bd94828a7f14fc9865531a27611643c38655067554be324864d066d54b62038a32aa5717142e08c74aa53012419d5527a16252d2a92ce2f187920f641e8818957b171c2e185c115794a3e025928eaa471c9455549b58b8617044da4d9387fa364aa90c4070e1e1da2a8fc405029601140ed551d95ca365c52c551b81aa0082a85c65326114a5617c9294a917105421952778b8a171c2e18ac0a0bf522c7b750018b8a171c2e08ac68df3010437c4ff9a0ba41bc2418eb89fe7333c19b4fef8ca211627f6c65124ed3fae01d86f901492b4ea8583a707262b4a74dc14900993a2e1f983f107ea2a1a743d05f03cd3a167458e931d0e094412e8e849d273a2c12f82551d093a1e74382571fd53a2e7458e93049a09647424e93a002093c74d4e8b9fe63fbc1298e8a9d133fe4744825104ba3a4a744ce8904ae3fb27fccff91d82093c80355198caa1c42947c403008a0124947551785f2050409355158b8a170c59855138b8a170c6365511880a071c957d0eb255e0faaa87c6210c2a1c42a3ec203041251f2903c3f5240e5102686c0d91a1951f6317861d28f9437668983f521b942f620a85f1217a07a2a86d45103d1542e56a8395162154262e285c30b82323aa83c41528091bbe19c86ef261b52ac98654f1971a0ffc5f653b7802a00240a950df9b2e437ca5a5107882e4eda400c62d0c361c5a18bc801062d327e3839106986b0bbca7847138cae1c4a615cc2b193e30d2615c70518550f4e01583d2aa0b194c1144c0d9b3e08a432984fc96bf30345af8b55070e2daa1aac0dd028a076a166c22d072a0b341aa550381ce504a06fc5dd028a037aa80c8791c5d53fe1fa83870f9a53f686788a486af05941ab4c2b8e0630aaa7dc1351e6d53e61f78316a9ef2044a5a40df81be0772a7ac3ef08651d661fa87588deb19f437a54f3826e4352a78c28d07ee0f2aa54c42329524dd2a6cd3ef283a05429e3c0e729b1362e21282370846362c9e3837aa97b32a4a5e8bc89a0b102c68254ef88160faa878c3f921e153b632a8716a9d7194c361510787f2441ca654c9f8e0e327a943c423250d439e20b90e6a9d3189431586d8a9cf0fbca6754e587e610caa71c14f1e515386a6590f70f9944f61cd92412279)) (q (ReplayFast.packedGroup 6 0x11ac377864d0cb256b46ff46ef88d60d6c088803d08ee000c2dc85a7044a0adc281913b2b5a1a546ff44a780061a52083c03d08d611dc00180a5020e110430d8623044e044423b83d507c61bbcad6950f23a637fc1f3cde908f2384a083c477000600f405283e70b720f541f1872b020e331c2538d491019331e2dc83e7000611dc01e872b020e0064052846b07aa0f8c10186ef244e06d466393970c220882663c5b907ce4e8c3954107821a041c05b472b800600f423b83e30b6a080c0108dbd0e55129e23b800308d616e42d386ef1b5644ec06d85030d2a1aa46fd8e1f08fe129a395c46b08ee16e42d3835b0222042c281913b0ddf379c6fd84791c1d11ae23b800307ce16e42d383e30b6a080c221846b0dde1cac01e8069198e0d6c088810b020a140c05b913b004256e46ded1d5244e049a6a4d1d92a1d331e6eb8de92276044413546ef88d6375c23b86ef1bd244ec663826b800616e42d3826b2b22140a663c6ef1bae387c3778dd7196b1d346638e388ddf11ac245874d17ba568c65a87410e7a1bbc10b8e191c4e331c7264cb58b5e110c10185a70ea216e41f486590dea1d347148e1b198e393a5eec74f1bce2d847238df096c31d0439e8dbd042e37ba395c46b1b42330a235c4430ea20f9c2dc874f07d216bc1ee85a707c6080c21c8d490c721224a6a942f0dea18c432d867916c2013c039806f00d211ac65a838305ca32c465e8cdb19ae0d4c16581fd17ba08d4367872b24612d866a4848904065354a178477090a509c65e8751088616bc2d385b907d21bd466d8cc9199a000c1ee83e308de32d41c183530d122d82a13c2030886000c1f385b907c616d401e8225284e0444707550fa44e06d419c54d59a92122423b8612a5331d0c6e246138cae194c30a863908720cfc94c804f00e601d40348cb5197a33346698cd9196219846a68cd70d320b2c309942d19b5184e0fe86e706a6184c3f3c7e7046935266eb84771a92334403492990006375c6a48cd108ee01a401e844307ce16e41f185b50406089470f9427a3aa489c0938021272e4e8a6ebc2030c9a375a6a4c487087211dc0018e131c3e509c10b942d1c6638d432086e708de352402994d5242e36b41a9866b1a9a042468a8dad03fa38c416582350fc21b3c43d54d5a85a0f741f191db0705509e23b846f1b9a000c3a783dd0e9a0f8ca1383790fba38d439f95ab1c651f763a7867d0fb9509e90b94271119349e6e68dbd1baa458c6935479898244baa1dc02b1fed50be3a8874f08865562001c26704ee000a6dbcda9042e36d4a16873d1b6d50b63a78e46a5d71d3ca3c524788f637f2732c21719b1391e33e856b0e61381e31c848923e9341e39e8fda8e271cf472346e38ea21b8a10bc74f0e9a0ca4389400384f6341c10b80030ea21d3c1018e071cca110c31886571c66491c2bc8730a48f1cfc71a4e6584f6341c70395a31b5a085c13c824b1bfe56748f28e352b4239928f2c74f0e621ccc2aa83410ad1381e7038d0704f636b402a80030496196c30a8e650cfa19dc8f28735068208cc3f287a1248e33dc012827904960214966c4772b7d491e7188dff0202145468a51e58ade387a732cd0704f6085c71a874f0e9a39928cbc7231c9d15a62b491949c0f341c13c827b19a1375e3a8874f08865352683c21700061d3c3a687410e8656ac6834dc18ea216e41f485af0b4e37c46ee84430de9350e3a687769a0f1d3c3a68e271c9639342b792470e62390c33e8e070a16331c70c47e38a16390a39dc74f0e9a1c42336c04b2875085e00182171b7a19b46e08dc900e615b424891308ddf1d3439e950f1ba919b6336827b1b9919b610b8dbd2b46196c13c8cc11b36015412584830cda371437788850f421434683810125ce33aa377d1b70ddd19b624187510e9a19b48db87e31b9d19b602a88810dc208c416286df1ba614540848d068cd31d3466395a6842f366c10b8dc104f6373431c8279198211f4336802b00aa092c96a42178ea21d3c1018443042e373432694d4842f366c00182791982085c6eb866b04961224334923a8ddf38246e74669891200ac02a92d8842f1d3c2bc867d0e61000e13c824b0e9e0f741f1837904f6000c6608d9b1b9a350c33086691bae465c10b8dbd24761bbc6e0867d0e7615ac6e446ef8cc2015444088850dc245cc3d091e908ce05846a2421784f2330413d8dcd232e198402a824b0ea216e41f485af0b4e080c22086590dea370410b8881110a1b848b987a123d2119c0b08088842f09e4660827b1b9a465c125874f0e9a47946ea86ef042e1c4a8f2c6610c6e1a2a377cd9f07aa1d341f194010ddd465e24484831b7a370433e95a28cd309e40018cc11b3601546a1827b1b9a092c33487e50f42465c8f2847709124b4c6de51e58e7a3754a008d27004e4b328cbc27b000637346cd824b1a8619a43f0911904f2330415c82b71b9e33ac8cb8dbd1b4218d46cd8d430cd21b8444086610d15465e0128635285d461626f8450800709ec001874d0eee38e2732c73f0e2238ca001c741000538263a8874d0fc535363a891968fc70ae48c2400384f60f8c1ee837904f2092c3a780030fc651e466d47e38e9e1f8c6db867d0e7615ac6d447e380aa1f8c33e8e351a9a48540cd87e50f4235146f880891b4311dc9694d4589124baa3f1c4430ea2) (ReplayFast.packedGroup 6 0x18e432f81071a4204146fb473b87ce1b6a33bc50b1af115a605380c6894f017c1f387510e9a129c6f4864d0cee017c6f0873b094e37a4326805f1bc20f9c3a8874f040619bc318856919da13744de45698006129c9568de8894f017c6f080010006142c2868ded1a120b8c6ce8257020a330a000c001000615a46768065094e37aa2b4c001000615a4694804700be37841f393d51bd613745bd46778d8637aa2b4c05f00020f9c3a8874d0ad253ac6f5456980be00046f083e7020e000c3a6856916ea2dbc35784dd16860adc6764569800215a46f4865f020e017c23184bb0cee185432b87e31be220c48f28d9c906337bc6f48129249a1d0c69347e3800215a46de46778ad200046f4867716c237c233bc00100be37843a8874f04061f8c31886770e751f8e02f80011bc20f9c001893109ba477c67645698002000c3a8874f040619342b48df10ce224d431845698006041c000864d24121c9439185691b391cee2858dec8003017c1f380030fc62d44418864d0002017c001873b1c3215245c148318fc6000401a805f07ce041c00188310cae2ddc32f8b5b22c638625adcff7220a2d6a5bbce131c66135c2a48b7690631f8c02f83e7000620c47098b5189ae2dea418c7e3000200d402f81070006477c31e865f0d16220c88c8ff7105a33c23f1c05f07ce1d443a687e329d638523f1c00100be0f9c71c8b510fc61b6c4188e2c8fc7000c26c8b770a9238f43f18ed91c652d4602f83e71c7200040018b5109b22ddc2a48e091c792d460008e390cbe041c8b18b5096b7197c91d4b51800638f40328cfa894f042c5bc40018006129c97d805f07ce118c083874d000238645ad8cab19e22d4425d8b7c96a3000c97d8e190e9a33ac5a88e1499d7193466fc7510e9a1b0a655c00300be01945bc8e1496fb2dc43818b7496f3017c1f38463020e000c3a691df056e193425d8b7516de1abc5a14b5b8002017c5ad810b19e12d6e000805f07ce129c36d8e1500064bec70c874d16a3137c5be870316ed21d61ea85a7064e06bc0a7810b03c120b601891848db71d443a694ea8003129c00084d709b220b436d48318c9a000c8ef8cf8905b011c001864d23be000c9ea8cf88db7136426b800325f61b6c416800325f601946e7959f1c5920b66758cfb0e8633da36dc00325f6017c23181070e9a352c1938653262238f467c8e47096e06cc06b814e8003129c02f83e70006169c5bb86db00020c9c0d993111ba2053a000c05f07ce000c3a68b7d0e06129c001805f07ce1d345be85cb020e4bec3a88cab105a38cc00094eb1c79000631c865f0d16220c440911922e63fdc000850908ce14d495090d4905b375400189310ea21d3c1ee83e30406193431886750ce20dec6da8e4b06922d6a36dc00300be0f9c3a68b7d0b9624c40838b6f08c61d443a785af07ba0f8c2da8203096e193496486310cea19c41bd857b16b61c0c5bc841d2741129e02f83e7000634ac36d84a716ee000c3a68b7d042e460236dc00309ae1364699806519c5129e02f83e71a56129c3a7874d0e22017c6958463020e000c3a8874f07aa1d341f182031a6e0ce47238227002200f431884bb0a1619bc69a44a780060f543a683e30ca6195ca558d331a6e135c5bb8b7d0e122d4202fc05f094e33cc36d87e78e86372236dccf3094e017c348c4fd0d21144628888088d231d0c6ec467f80ae009c0ce80868cd3000c2dc85af0b4e16d47048690894f39043a7874d2b56129a02fc875042e017c253c4fd1c99017e43a866900be0ee627e8e4e80c31d3c33f943680bf21d425381070ea21d3c27e83b919be197c41687310e6615542b7834106d6017c0308d31232a1b6c41882c50fcd017e6ce8d251a8237f402f9266905b21d427e867f1b7619dc43a8217020e129c27e83b919be34c41a087350aaa20b48ca4d3190ea085c27e919d1a6120b669c882ca33b34e43f04d3180c221d432f84fd1a6208d269cd1191a7134c636b8e4899bf37a46988dfd103e1b848b98cdf0cb619fc33b8dad1c6201848ca8555233a1cd266fc74f0e621ccc2aa836b232a36b21dcc4a7020e000c3a78d4b064e06cc98886330c2a194c1dc873106d615540888cdf1bd233447168dad005646544169119056e114426f8cf699bf337c6dd825723c937de6fb868a90eb19a42538463020e000c3a785af0b6a387c6f38e290cbe085c71388751a5e352c30a8731234a1cca43ac4630e9e16d42d788751b5201846fe881f0dc245cc8ca855511661cd4711919d86821b5c11a4e4796ea2dc43848b4e8d2338848ef86909c83389c71cc6570e7537fe2aa85929b7b2d846f4466999e636f43348d498e7a13f46a446698cd233ca6dec4a71b7a38e26fbccdf04ae36ea6dec71b0e56085cad84d399c9a37dc9238d389a97011c9614d49842e389a67fc73d0e76389a679c4a7196b32d470f46698e3619a4ad84cc789fa3902395ce390e7a3932253c4a7095e1d343bb8e2a8ddf094c8ce469189be33ca253c109000619342358d790a2a33fa083c10708ee129a27ec6010e7111ae337869087cf000c2dc85a709fe019427e410787ce041c23592cc87cf041c235847725a6352c662847b1985041e083806308d611dc08886ef0e560f9c3268867198e11e468785151c2d331e68485151bd91cae135913a87cf56b41f346ef8222)))) (q (q (q (ReplayFast.packedGroup 6 0x207c41487a3010a094c6e682171c660e04718836b0cce0a021c0c4430ea21d3c33c90f90c610dae68a850f1c610a066f4863d0872147403782811c621a643c186e71c6a19f4a16947885030b84371427d84fa2f742bf427d80be01842bf8001020e50ec88c8883236e09f412f8db71b3509f6030805f09ae14741f3800316f501862bf8dd70886000402f810700061d443a7820300c20ee46f58e2d0056136467c804304fa38ec33c86310cae38f41408daf04ae015415b8221010a1e7c88c8dfd0e8634cc1938dce85030ee42bf827d1c76000c03a889a84fb0ee42bf8dd71c5a080c13e8daf285e195c71e8e2100ea1a04893856b1a0d09f61dc805f00c237ac26c8cf90afe375c71680010056041c12b92b50202345a030c05f0a3a0f9c03086db1bd501862bf8dd700be14741f3827d000200ac03c857f1bae017c28e8061098245ac40f86e107720a042bf800106d636bc330805504660d0439287dd1fb50dae2bf8203285e195c35542818afe000402f851d07ce097c36d8dcf042e1aaa030c57f1bae000402f851d07ce041c0018b6f0db638b412b91db1b5d000603080011bae3314140829d1bba193402f851d07ce041c00182030db6477c7008cef0c7a135c416882311121d443a792131c0a19bc4de863080c300046b1805f0a3a0f9c030836b07021b6c66943b980be147439d43818002080c25383811c72110c3a885b907d216bc2d382031c42389c329873d0dea38a21c0c03d00be14741f3810700060f741f1849f07020ee423891d5242e136469f8c451aa60d4c6c04471800635cc0328ce686d7018402f851d07ce09f636d8e2c80c3018413e8d6f1aba01a401e800307ba0f8c1b592170772226c71143b980d2127c1c080a523aa06d41be436b80be135c01e851d07ce041c001836b1b66388c034849f16de029412a81b51ba50dae02f84d71aa6017c28e83e700060dac12a8b7a86d7080c3a78751088619e4318865700d200f4001836b093e02940da8d5686d7017c28e83e706d6389c2a48c8c86d7372443a8d2e84fb018422187510e9e080c6688cd70cf218c432b8cd90e7a336ca168ccc80c3017c001869900c2334466186350cba135c13e8cad1ee2453440f882311121ac42878cb106d632f416c92aa86d7330c21c81fd04aa1e0c66086fd1cc909f602f81010a1e32c2030c0610c2a11c424f8de700c2195c24f805f09ae14741f3874d192e32343818e2680c3018401e8003044a0adc000820304fa00f40018225053a16bc22182030b4e1d442dc83e90dea18d4034805f09ae484c4458827229a3fdc67e803519fe338c24f922680c300f402f8699020e000c6f4863d09ae018411291df053a20c467b406180d218549298e1e80bf017c1b580611bae32d402f406180be01841b5c0011c1613f46fd406180c2017c6a68e4909fa388a030c05f00c215fc088865d0cee041c001836b077244643098669092e355c12f8b728cd319dc31a8001020e080c6e4825f0d16220437086691bde195ca178dc10dde3672334c10700560b0471386570cd1184e02f80610fce017c03086908773197431a810711061a2c8db825f1b36476c24b8dc886d733043a18e3919b101862bf81110cee18d4083800300c2220c44091190dc2085c1b583b9198633644168dfd195a184c65943b9842e446433b8635020e000c1dc90911b3a36d44168dfd19d23494309c2b72b350ee633b91190cba1a6431a81070c2607f412b805504660d041dc46139b3a340c416810119d10ee688c86770c6a041c395821725d637c4725843908a61bfc43d4061888619dc08387510b720fa42d785a704061cac1dc86f5285a01846d491b70c262f72395c2170d0a352439543b9877238a22bfc0011ac50dae00185af0b6a1a0490b807525be0dac8979127092e15fa309cccd092e184a33bce090cee3882355ce3d0e7a50b47ed46779c12331a253cdeb0ca609f65b08dc080bf00046fc8dd71c26017c0008df91bae384c22187510b720fa42d785a70406195c37a82172b69017e70c873d1c3650b470740018006017c1f386770db624c40008cf1008608940808d0f0a2a43e470b400180be0f9c00084a70cee1f8c709827d1c321b6c4988e150cbe10ec08380030d564c4419392988d5718e4416882709be38643a68d2b0a922edc4d78c8f0d561bf442f4931853a129c02f86770fc6384c31c81071c2a24d470b8699056e24c249ac67700be24d415b8cf0926b19dc02f8e15053a129c3f18e130c72000408387510062137c416882323321ea46d28257199204142b48d0e84fb18e408380030ea2195c36d91df1c2a33c426f882d1046222449a829d2426385c8cc8da504ae095413e49358cae000c1128e11007a371412f8cc884fb332413e8dc48fc7017c1f3864d19be193433b84a700be041c00187510e9e080c70a87e31c2e199434c89350c6219c433a8e1b1b4a2d0c9568cf0968707f431e843b105a207c8b987830e3e465249ac67700be38543f18e170d32129c31e864d020e000c0089293053a477c498ccf109be20c6985882c8fc71d448cf46778ea219dc8cf84a70fc6135c26c805f07ce1b6c67c81010a1a345a3f1c6770fc6464c2868d148fc7017c1f38463020e31fc25d81050cee000c3a690f923be143467087770ea219dc8cc84a70a1a453488c8883094e) (ReplayFast.packedGroup 6 0x18a667a88768aff0ea4257c5c70bde119e8ab8016888b105c8ac4441a50621ba1f0c3ef073610c21edc42107a71b5c8a9418b87ea1c6200fc5e50e55004600889ad003e279424a86230022186c346844308822dbc37194310bf617d486b401f8bd22f7400889ac802f0fcc27e40118022007c24a94870886005c1f487770e9a15fc0828d0a803f1df400bc011290e110c7f18fb91f9e12c468a4011831600442218441003e0f4c00b84bc87a712bc7e7418b80221df200fc77d0e25005e008866508ee521c2218441095e1df47ea8fe31f563ee47418f9b04be00ac23340118cca188c00f80170c5a125429785871a3e1d343f1818b0e6200442bf83e107b60df44c88d24802314bc68f8443088212ec332862900224dcc2229447278900462eb86090b62188c31684950b0e1cc400f80170fc6062c3a68443088212ec23b8011029a0f4c3b288011a4a26441bf82f724060cd2692d4870886348e7db8fe11a43142c7e143d38c4618b4398861b0886004422083cf079a44fc1be89911f6e3ea47408f791f323cd402b825907a5347e29787770e2534762d385af0c11345e7f18fb91a2b142c7e246659a2a110c22086230c361a3c25d852f0efa345a233c0570cca02143ce91731bfe119a68acd151a2f521c2218fe31f72142c7e2851502123c4268ac443088255fc4f2852f050a12ea687c77d1f9d34267848fc10a2a3eb2683cf851fc20b2c7874d03aaa64c9a67fc10f220533f6a25824f04ba402a43ac8751ef51e963d283ea99f74c9c4c64cf984be096c7464cf7a2a21d9a679ceeb1eee0a9c7eb48e5a93a239237fc6ff1f7133c6834909f0a1641da3dfd0690f7e427a677c47f09163a92676c5151e1d33aea43844320fa428c285906c99d3036c27f4ce7a1e64f0a671c5cb0a6a04dc9ee4ce18e464da266fd23521a5336e20b83a92abd33661c9935c99af03f4a4a4cd38b421612395c0fd0e5512de26c84d71dd111162228441096d24d620a94b48e7b24d439e909d0e7e40ba39ec73d0e8640da49ad035214a1d0484d4775926a1dd2668c385257d33367cf8ee31f7d2646392899096df110c2208d6f1aba11ec6b140a38886110405144b78bba2dba051c4b90c46186c2218441014612da664d55d21625092371c6e3088611047cf8fad08f63ef2282c0d92206141247bc5c70b8223da663c4831d4d1ed6a4681350f6933162c98fce97bb11dc5ee4cc3873a1c1438d88989983455c2184cbd8a4217c265ac5eb268e21ba1c5c137071532ce0e385dd21ad32c605c9566995b110c2f2817528325502655c3c507f5323e2e68c858e0e4352622c1d30f7a204c27e454fa9964de42a74bdd8b2e1a4a5bec44b1e552de61ce870507ea44049b788af078a206a5bbc28d0feb03c43fa4b6f81b213fa362c71b257d1416314861b088a11042ee80d90a0a37443624b61a19e50925adc1c30a6a47ecaae41e3881a078a5a8d33d27512d0e2ee93e894d73e2c73784831f21275623e8e78938f1c0c9c443fb87f64dda49ac703126926f61fa9448935f14848ae49839b0e361486b49358e0a25d2498c4171a79222e311862d138e1cc48cb48759d06093c7c34831a8ee563a3e2c7c51a4520b61d391068f4716c430344958f46188c30d84430882125434647e38bae1d3422284470fc5125629784950971028e051868e8fc707243f147a3888611043d1852f096d1f9ea4e90f31a251efe28a8f228f471a4c4d6435785de0d5a355c5e30bb2181a349c6930d560a1c22087bf0f461aaa3f1c5e30b791f76214940e8f7f110c220903b08ee188c30d87bf20ba121434690648f7f044435546938d56110c22086930f4640ec8328111090a41723d1c1110f46410423d906e8f4711fc23c904a8d2711dc311861b0d251cee922854c8d571104221873b0d5654e23bac9d50e0e260a39dc441088611dc311861b2a7a1a34760472b885242d2389cfc508863ee431486230db21bfe2858fe28deb245c286850b26a91bbe7e186e78a163eda36dc4430dce1bbc36d8d6b1ac211e41f446ef8886358c23d86ab1add1b6e36d8445088e1bbc37a85f70bfa16f237ac4430d56085a377c445088e17e42ff85bc8db71b6c1f48fce8dcf11046ae8fab1ab615fc7d046e3888611043718f9d08fe3e8a371c479090a3ec236dc44308823eac23c8fb88d5711dc311861b0d191a462448eae8cef43dc6cb4669875e4c3232bc1ff04020f2a1f4c3e91aca359c2bf8fc48c27411c300905a8aff17f42fb90d68a931efc426854c89fb105c21844a789ba3e9224ac0a10d1d11c620087bd2166516c68843e98c02361430085f50bf6361c86b43e7891618e4015845110420a021b1c4b30d290d761b1835c87c7185430f86c6877304dc0998a6a87032d4c533813514050dae033922485030144245808484fb18ec345426b8c7a20b210bcfc71f7611fc7d741078d122b7202fc11522ed000e5c4868919090006001805f1c1e000c000874d24c21dd4715400380024b8400140798802380a030c4952459000e001800080bf000428e800384d64bc2000c0030406017c28e800100f215fc6eb806125561a0403a942f0cae226c16c91db224e13042b5836b020e390c2878d1c820f041c2878712820f1cf468f406180c215fc6eb800100f2017c083820304fa37a46d6802b0c7a135c0fe805508a2)) (q (ReplayFast.packedGroup 6 0x1f0c5198845188d28ce2c38d52908b21142728d270bb211dc3bb93bc90a73134621841709ca349c51a9373174e0fc42ec840d27de04a41d48a330d521da437d8c530b924e8462b8587188e112c2a9881b9036214a519cc4d27de04a42068c43082e211427285d914661da437d8ccf18a617249d08c570b0e35246234b5b8b92112c2734a339a4e28d46218c4d14660ea427285f722060324a0e93ef0e9a4dcc5d383f10bb2071c4ca84c5016216f4299812118a6111c2e48b5b162e03e46b0910718ad2d6e20b81c30fee4bba519c8451a4e28d42ec8c430c12178c2f08c53162e2d6c62b484589ca4dcc2ec81c70a3a14bc29686010bea311c36d8c4d098a28cc62d9103278a02e43548fed0162314c2de85c9089614cc6f98844946731345d387530d5e1b247ee44e5988617646938d15082e28d49b98ba707e21ddc1d4840d2206343405c8c4d098a357462b85e10c0a14747c78431076e28cc40986a9106e13946294d618306497a6aec3a907e2441a68aca350c0e178c2f08b17031a315c0af8d149a4f314c2ec8d2718b610348818d0d189a27946ae8c570b124f942978c4708963e826aecd2718b64fbc2068d0d189a17240948c43082e4fdc60787072741356e2f1898d01f207c2693cc43082e4fdc6079373174e17643e688a311561f0c41d8d271aa74dd462b4d278b1217846934d4d883e03c4a024d498a3e112c8224d418b8232f269fd1570bdd34e620b83a90ed74dd421b80168a13142428587f7116a1daa69bc3f5270a10ca69ac5c11a671e443e64d319a26316a622c3f3188934be09487bd21a11ee60d187b9086134ae36b93509a53527c4084d278b96181428e852d0a5e313462384c50d5e112c2704d25882a347ea5981e69a2b155439a87231ec9342e20387648a9f173409d854e8fbf121c410409b8052093c02a87df0465024e04d8093004133ee015848700aa50aa67ad0b519d70f340f04cd39b56542c28040118bae178c20681df1d22507445381f3015a004247bc19711ed32ce037913085eb014495d411b82360d0c17a87b102d132b61fa948a911f43444478d1097bb14d42af4a078baa14b43044a0382da05dc246467b8cf60b6c1ae824293cb01147f684610d3b19543b440b18d3a02c42684011802242da4ecc011260d26d60089520935700449c349a980224aba4d2c0112a211be600886f8932300447f54181802206024c6c01124ad26160088f12830700440c1470f80221c3a4bac011272d25b600893a492bb0044886495580224682318c0110c6100860088020927f121ca4c461b80a6186a48fc66100aa0964014891f046624fc1cb8086927f18ec93e879e923f015431d825900521f843f291390f42084c1d18086922f01543f88832851f099c14749158a6a24462e593dc92173c541be824091ef00a4029808691db4c6c2be48e5986e2e6c3578c2491170e449434821a04a2084973487184de4a9a419c05528c91c4e16c94608deb1d3c3a695188db7350c6c3462d8cbe09f2311c6d71801186e0cd80808a8b048486d83cd03bd141697981d4892b0f7c1e88334891b0044066951a888f0044068902088873d3c73781971e510ee61dc8a07073a280a1dcc3a307522d321c0c3b907010fa600691ce81470e641df4011892a186c28289a5082e0fa44f280110e4a028c0ab817b1d0e17044c640a38146004424a8623088e110c38d850519a64332051c4950e36186c4d283e913ca188c47b9507082e3a1c0ab85ef10ee1e64438883310de1ef443687c322a6070c05180110e4a18b42f388ed130a33ec85580170a46144c28a874110121514246462d934a0fa44f288f7082e17bc43687c30eea239224ac9a5082e0fa44f284951a79188e30d862d0c461a4ea4e90ad22bd188e051895d0c462552316c61b0146269420b83e913ca18b44d4896d0b820fbc8a995070a1e533a316c9a5082e0fa44f2862312ea565443b82e70f3252d449f462387d227944d283ef1321186e28280a3134a105c1f489e50c36004448b891f0b82565469e886d0e36188c3e1817b0a46527448585e712220fbca6745e7875e4a72282c0a307d2186c2f38505122d179e4d2841707d2279431693a926ae22dc45d910b10a2179c69e85f30b3214342ae462d8e46179e1f480a3135614162c786928147141431680110bce14ac05145e78a0a18b41f489e50b821df430d80110b1623dc44585e7196518b61f489b513c9188e30d8725122914161f48d0f07d22794311851d0be221b43e180110b161412311c3e913ca0044051858b0bde21b43e18505934a4eac4ec449587d227944da850511ed0fa6311862d092a00442c487310e26186ca4384430db60fa448b89ab0e464d5c37a850f20d5264629194ce91fb17bc43688018f864eaa3f1c79907e652ea30dc61b0fc6279447b8011195a17bc43687c3134a20049d588fc9003279447b89a5082e1dd62f788770f32539230dc0110c364fcc3f188010efa369a30dc0110fc632b400886230c3618b439887790e223fa47f389910eea0bdc1d7917096df14d43919375130722dc88595848fc7125400885890c4618b439893590bc61f8c4c88777130617ec67547138e2600424d6c0fd28251dbe42688388e27163424a46e38e46144629a85c10bd621b43e188550ede1dac2ae83c70a21199638185cb2741) (ReplayFast.packedGroup 6 0x1e420783cd07920f0421988130f7a08cc78682cf05ba2592119c2031eee093c7f182f10c561874007801b04660bce775810f1f820bcc36380e51fae177c9f78769199e3e9c26b8cfa85e7043c7e08029049e0bc426984fb19f63f5c7d388ef1fa2122c14091af236d08ce7f182031eee0bc405c910304650bc631f8643069a3f5a163c29f058e24b417489368467029c1018f770052093c02d8fe30ea618940fc834f0fa61f643ed823311221e847e8808125ca230448184770f02523c86082f105e61c2c7ef434f8422084c7eb8309069b1d747ef42338cc2016c3e987db0dc21e8411992e5069e0d3423b84831fc23d5c9178fb489f7134c08584fb1cfa3e9c1278cfa91df47e4465c50d1f690a9603c840f079a204448d82031eee18ac30e88cb12820ff415288ef1bb23f5a465c62b0c3a082410188e3077e0fc4465910327de34341c28337021e333c36389451f823e9c26b8fd6923710cc4d049138c56189410282df1f05238e1f883f311c52436297858d2345241e3228cfa91bf1744aaf48db870e0bbca7c48d187e65542466c5f110ee1e64436915b077e0fbc6b6896a918f0cac1db48c3874e364a44ec541262d1e8e21283828e6308141038d6e878b10cc40887c311fd01e61e6820704060bac03c82c30216189430e820504061a3c6e0893280f30f14173840f00f2240c4d083f308662044857896522be2492388c20504063e0c7bb82511fa11b0e1f985d103a50f1617382eb00f2240c4d0893307e6109c2078965132a52741c7887880f318ac30e936b01c61b0a00ec079078a1c4430e800f003a18bc101814d26091c4638880791186366c4b8471180f2236c1d484170f46230a1e2c38500f2230c1e28079070a1cc438888db118e105486e88d08f4737244e84711882e1e8c1c287310e36230c1f98431102242bc6e480790c3a0814007801d0c5e0824101814d0e22246c19e94bf079a518c49d473191861cc403c87a3070a2274a0c84171b921c944c4489da83223323d1c3851186105c9f58016878b25dc44e89d10b9a311203cc731120e230c1e283af121a0e142c483f30c3a18bc38888df13a2174c03c84312abe1aa440980b90f7a074c09487a3129219dc47c89b091bf187431787110e62241c46183c5075e24341c285890bc20fcc2e6843110261ef40e981290f46244c9cc88de9227230c3988907078a0e141d790dd121b103ca078912878b0e146cd83f3078a27446ea840f082a503c48d43c587e624344bf94cb193e1ef41e292ee921b0fcc6ea94e1081e1054a07890c920f241c461841707e624a44bf839d085a204c3de94cb13a124a620b85d31b36481a483c73111860fcc102947d079a4c34a078913120e263c4944907840a1cc4a3e83cd261a503c48988c30406174c1f98433120e481a4c7c4331022265ca5349779ae625c644e93148f47082410192208b5316a43d149538222182a483c6fb102634bc19d48ffa93a259247cc52d1b8923a609494c691bf254c6c989be8ed7178c0f947319186237c20b862f0c4a1cc410282090ed60e141ce837f06f6055c1e6842728fa24344bb9375215a52fa3b5c41711d21dac4ed48f38f32005a474c41711ce43744e148e787e6441a46fc8df0726265246fc41711be4dd4993898e91bf105c46183f310f1233639288cc9187105c46f88c3075225c244cc5cb0e06226246fc9071bce237c4748393120e10444e388f291bf241c47f88f902f6330c46f84151a32239c1ce8dcd1bce4e2268cc205075e520c1e6947c96c317141fa839d16c24402661c8ff283223e247fc907040a08246f088df1a324d640b98427075e23fc1c188e70b8a330a6f0c90707ea10546f083af11ce373487a89071bcf172c4794de1882a241c6f088e711e60e741fd4de1920e1874317820311e61c442e585351a261c0c19d88a902524ec26eec5870c15376668686c69baf1714a204dd5a93610c26e4c3f32482523a489c4150822244a6ddc5c50bdd24eea128811102642bc3de893a92e323cc86e89069277523c8b0898891970fbc1f8893a913b227446588d0913b36ec6e4897083c7177c0f14749913a1d226e9c6d701e24f424cbc725132d373e312861d0d1d366e6cd8d738e0a35ca6e6c705120d232e465813b1185372609988f29b8b17549b04dc1ab3239ac7c0824f1ee936f64bd83fb139936ee09a813711cd36de6db8dbb1e92121c7a14dbb88fa12047a24db79cbe397423c8e609b6b055ca5f4db387964bba6d7c3f9227936b6a7482e49b53071c3a6840d21d514a6294925a9b4b34fc1df4d9d902654ca6cdc97f0e0e27426b9c70312e135be21282e49ad719cc9194d678bd24be45224d659aca39a47af819d1e4d35966b28e6103363cea6b2c199032e3a623d2c0b30f49106e0b2838d0e52106c8644d63a8a2079a6b0c2f7275d356e00980091ab5357617b83af067134de271859d0a9934c62f18a068997104c86f4297852e132a272cc531886139462c959510de42cc6988d372205354eaa9949c9a9310a407e81ee9a6f139462c8c4301ae2e9c1f880d9189a170c29095509a4f1abc69b4d158b8632f262dcd29114928ce22585c90aa5214e858915e908b0ea4a1244e59a4e28d462184e51a1a10342028c5b181e0e6c3bb83b70e0a4efa272cc43082e13949b98ba7189a214c62d93c31146))) (q (q (ReplayFast.packedGroup 6 0x8cc1128fb700da0ab4787804f8cf613ea019cfcd044e3e1413682f11d0204f47e9825d009e3bb4186889b1fc20224019849109461bba044c13d1fa63f3413682f11d02097479a808909161ec47e1913909ea32fca228fe48067089c7c2826d1f9a0bc4740830d11363f8409e8fd304ba013c77684f91fb61a6431d8f35006607ec497827d110644e443d8cbf04261b947f2830529d90c3609e8fd304ba3cd47e6806d00ea01c47878fb71eb2120c28688f71f861e7c2519139217e1fc2178c03f095606d4953404f844e3e141368fcd1e6a013c7f291d91d020bc436e88f725ca3d647878f030e250bc609e8fd31e6a022424587b11f8644e4186404f844e3e141368fcd027a3f4c79a8cbf0fa61ebc02780891d0200fc316408988ee09b42418fb72486485c44692111eb1013e79a8cbf0fb61e840fd82271f0a013c74088f701123d640ca9236844f04f47e98f3503fa089c7bc82510cf2013c74087d705e2011477681fd044e3de409e8fd304a219e40278e8100aa4b9c36ec13d1fa63cd4019879f22722184108829d1fb647747f442f183fa089c7bc813d1fa6094433c804f1d0201547e68d7d0dba3bb43748fe50caa117c24884a31f6e3f0c285850d05e24b9a374c13d1fa609443748f348dbb07f41138f79027a3f4c1288679009e3a0479a86dd0faf3f94374ccbf0fb61e8441946dd827a3f4c7e6865508c2117c27a84911f863edc02fc7d90949013e79a80331f9a00fc25591d9050604140da912b014a042c4978fe51e1e3d640278eed197e029c02f4679844e3de47e6813d1fa60624740803f050618b20c4c477027a3f4c128822b1f9a0154241848b1f6e3f0c0c48009008a50cc776830d0fa61b8411881091a0d0c367e6821119763f6a0c4c1891fb60c34153836b821e3bb2186c1891fb604f47e982511e6a00cc11588610fa61f5c370888904620b1433c8fe11a0e0dac18684d30c2a117233cc6790dba185c22f42279b42089a316c477036a029408880691f8611fc7db4227809609dc7e6813d1fa6089c12b8e81095604140da80a50927044478780690925089e025865904ee08946bf8227054a4b6c7f28fcd027a3f4c79a862d1d0212ac5b9462d8c6e18b444380888c5b06540cb83bb06ca3d62307c6610cba3e147f0807504da226a252c50d1e1d123e8ed8f8488d7143c7f0434f82223f0a186c48f067d083e241862c82cf476c7db413d9f9a12a409e921f1d0104f679a813d1f9a083c7e184a91e1e1a54013805104960a141388f991f0a22fc04081671eb247442868fb6841f12a478784a525fa3bb47cc802d069e3a0445f846b049609ec1388f79061a083a235c64b08d512b67878ccb1f6e192c256886709f5083e7c28f0f00a2129477680810f3e1e7489c86e1041e084c108829d0c1e3f6c118943f1a0d11ae23592010dd113ee28a8fe089273edc2868fc2827b230409e8f791f9a12a413d8694827b3cd409e920f1f0904f60828e81049e238c7db849310fe4c0424c85551fc23f0c33381011dda13ec7ed92c1050a3e648e5813d1eb1238e47188ef82123f0a471c1051d02093c24081011066142c776879f1fc244e417091f304223f6a460c64b00123f34254845e917f06747e691e71e69224628591791fc11fc665f8fe48fb31f640808eec8fb3039c6be81051d02015424592d7122d1c468ec86fd8e863f9209ec56d1f99001612587111e6a00147f28e1126320cbc18f8f9928da00d612f8e80800b00d432e863908721c0c37e87050e86217c7e68f9903fa00147c2813d222e3d640cb912d1d011c4697d93111fca0c9c3a18f988e17498c7f08f9904de096c7bc803d06b63f6c7e684ab09623ea47e184d70e863f9497d929f065e0c7c79a946d006a0a747fb911506d51ba67f085151f6d167e2e784c50b3d1b1e00491308d731034aa546b383e207bc2d08cea8d370ca494f46918b7a158c2fa85908c870034004818e8c7f04541a5819902d113ee26e863f04224a2c35944ef8bde52bc437449b873a02a2147c001051d0f0609d8c8e86d718d49094363890a1a42134c5ab04d100466d4801084e709cc1b5434f850e0d8a10ac64504290d362728aae816313bc05843098d7248aa179c49b24a10bc602a87f0859b106416642df9fde4a3a167c40513b10b1e15c9542854b000493f42a3884242e214fc2590d3509a62db91c4846700041344219870a3a4a104c3b3043107e69cf886c822f17142e08b84818b0da417240a9998217ba03cd2b710d900be3a694ee80371b5c7f1400fa9d23f8c3bb862b0c4a0b7c007824b1b9e1c42007cfe300f2003c73e810b1dd604447e0801b020a3c3405382031eee00bc489805b05e20a946ba8753081e0f340fc8209058e02a43ae8fdf04660a8c4d08433100e204c1a786e906121ef43eb87d90fb61ea444880c50e1617340e98129022e0cf445f878a846700bc1a640a9840633cc4a7401b8c561874167400f9fc6080c7bb82f100f2244c1e6862b0c3a003c00d824f01520bcc4d080b92206244c1018f7700f202a412782c7054a35d420782328153080c7bb80291226093c7f182f100f218ac30e8f0d021204047e08eeb053e02a4167c4d309ba1b1c7eb429f9e1a040488182dd054a1fbc03c8d75081e0b3c4ad82338466238c40340a9853e02a41a6d16922dd08ce48982a50fde) (ReplayFast.packedGroup 6 0xb0426982728117017c7e980331f5200f4740865f01163e1412b8fcd045e48ea139c5311fd108be32f8057110222148b987a1287a35142aa81950b29022e02f8fd300663ea401e8e810056018c88c82c109a6022c7cc87431fca3fa40908fdb287609f47e141218eba160a045c08b1fc234840458fe1021233b2045c26d00c64464171808b1e1d019612e80651ef1022e0198fa90a1a372c1478fc280c700f4740805f1fa635fc6c087e100c6092c12f825704ba3e647c28f7923b63edc0ce8fe10242022c009800926fa370c351835c833b145428588ef1e1d062602a80531f0a490c7ac408b80be3f4c16282db0a0e3e12044c05f01123f4a031c8830f3e00cc7d4805f1fa618e4345865f0cba3edc7f080331f5200f4740802b26024b8c787403d807a018c7db403d891e017c7e9808b1ef200f40c4824b04aa3e640318fb700d202940da8fcc8313022c7bc818906b63f6a0c4c0331f52017c7e986610c721a2c441911904d6089a045c05f1fa619840198fa904a2022c441923a8117018c7db80331f5200dc02f8fd304a2446489c82c110c2134c14e808b11021b840c48fdb07c606747e1914d044f042c776419d84560bcc19f8f0f00b609ca0c4c05f1fa600cc7d4803722323fdc1a7408b80be3f4c330803324763ea2031c08b069d017e02f8e8100c612cc25081679f863edc045c50d020a3c3a031c69500be018a043c1011e1d017e0438f991f9a022c7bc828525fa3f0c0b38fe100be4ac4373405f80be3e14333824f00663ea4322802b03fa10e432386491fb63f9449f84d70d32207c41188290f0622243c786b10e02084a0b3cfcd010e3e6402f8f8501163de497e8fc3050a093c0198fa90cde3b648bc8fdb0d2a185c49f849d103e32dc7db408b810e3e647e6864d04fe4ac47db80871f3209fc32692fd11223f0a043c05f1f0a01540198fa9005635f4129808b1ef206240b387e10fca44643d0882f010e3f340ca819d03363cd47ac811d23a244cc7db8fe5232a190422891f5098a17242a18cde8313022c7bc80331f5211dc23e8fb70ce6519a0b3c05f1f0a094c02a80331f5200ac95e81671f6e06247ac91d11f9906260458f7900be3e14129805500663ea41a392a3045e199c1628fe123e63f6c13595931dd9059e02f8f8504a601540198fa9005620ac02f8f8504a638741628865232a059c7ed91f328f5059e0198fa9005635f431e845308a214d42e488588117017c7c2825300aa00cc7d4802b1afa19140b381890f3e1e7488c91390dc245cc712864f195e084c18785c9053a0c1c18582271f86022c24c8fb71c3a47a48ca828d068a14d4262880a81173f94324829d00663ea471284d30dc2017c139808b051f3f6c13ec26b06d509ce7c28fe11a0e4ae2113c0331f523894269805f1f0a01540158821127e3bb47ed921d02023f8495a8f0e8313017c7c2805500663ea40b38253005602120b3c05f1f0a094c0198fa9005611dc23e8fb71f9a19cc8e88f5921823f9418787db0f42186a02fc27100bd04f69318fe080bf017c9598fcc80bf3f0c02f9429255604f202fc05f1f860b6c235413d894a3eda02fd20f1e1d00ce02f8fd300663a0408284ac80c70a1c740405f80c600cc74084ab1f9900ce019805f1fa6479c7e6405f80be3e1409e8fb703123f0c2868f0f00da059a0c4c06309463f3202fc06300be11540c4803304e6089c7bc427384e61e8444282570cc2018c23b827c80bf018c7e6849109464bc47db8fc300be3de2139c06308ee09cc4198f7884e706240198659044f09dc6a5418984ae018c23b80331f32247c7bc822703123bb415b94010df9089e019879d0dc248543a18f591fca0474667940101c619b20c4c05508ee4b9a0b3c13d1f6e059c7f0889b04ce444c7bc4167827a3edc7e680630946348209ec06309223f32090c24b1135018e01992cb1fca1d0c1478f9900c604841368f8482433e64031828304e6018c0198d7f1b020a0c740848309163f347db8fc3036606243c3812109d213c4348406380c63a041138f85027a120c0b3413d844e3e14102813d00664b2c7f2804905e23f343c3845f27162dc430a86170b2e1754381870716ea26d45a742278066089c178c1b31f99089e7e6822700c63a0401980491afe36043c3845f0c2a0bc4241848b1f6e3f0c2b3847285e3018c139ce8100aa1984014813d00664b2c7f2863725a9089e0198049002a45143c3814d064a34320c4c049228a1e1c0a6832509ea13c40f04063806648940318492827b00cc12582f11f3204f47bc825d04a23a041398f84827b19646a54033827a3f4c0198f99044e0624178c25b051d06260198f99027a3f4c37e822703123edc0198f991f9a04f47e98f3523b23a0496984830cfe1f547bc422783123edc11380331f323f3409e8fd31e6a11dc2558e8104be19fc3cf87a1227222148b387431ef23f947f4868b0c6a3f6c15c91dc83133f342488189051f4b4c7bc41899f9a00cc7cc813d1fa606243888e808313089c0198f99027a3f4c1478f850312247a147cfcd0922476a113c0331f323f3409e8fd31e6a35fc32f86610cba3edc7c28fe109220a3c6df888d24c60b6c7bc8f590aaa3a04890916700a6065c08a834106ed00ce09e8fd30066022632f860f1f6d00ce6bf8d81044e3e1413680331ef2012c32c8dc3051e)) (q (ReplayFast.packedGroup 6 0x1fdc68981c111e9183e4d1862512c21f9c4e244f38c56268c279892b082e183c2c3861b1241183e297860f134613cc21f843d0382174c3fc88ad1a262472315c4f3124e175c29785e30e56013c4b389d70842186a312c4170c35153e383854e8a9310e421f85cd026a1524a47461d825204dc8eb8980840f1cd4103461b887e10ec391885d26e9183e4d184f30c1e496c27d891c8c1f13ec47a45318fee14c2294c4f30ba6173c2e589b311ea14a448e45518e4615442584599a7861abc45585679076139a2adc5e30bb218222a8c55d10aa21222a2c6a90d7113ce2798545137614bc2eb81c3009e4fc44eb8905273a22d425285cd139d12ce21184b31a8d151627985d7038614bc02789d7273a22d425285c9139d150e1d4801689671f2c88584b28a6322d49ba45238bb21812283c809295913ce4f589cf038613ca27dc439087e1c0c2e5917f1a2513e61fa94410e7e5092250c43f087610f43fb84a089e7172c27944f58e06172c2a544f3887210fc21e8703096f4cd442344b3887e10ec0af855e8943215c25044b18aa216642a9409b86a6026a256c417051a0fc46d944a7a05e3b34129900a894b10f421f87f689431c8c2ae4499915a2144aca44938dae2102247c393072e0e34512448d9f123e4423d8f8a88d70fd4911944088a7175c3b4419d864a4a0405b418983120672223c13f064906062f1818103e50f162798fee86ef071c2a285bc86d7042c1a7c295016d0d1e9b593f107c64f12007c00f1ab5024e0078092868b003c5014325801e111a18dc00f09190b3e00782ce861f003c4da430d801e1be2185c00f132106060078180860f003c4c64183801e060a179c00f0e1d0bc6007897485c7003c4b642c1801e2572147c00f0c610086007802080bb01748f7428180961a6a13fc5d50c0a16b406c827da71a23e2139c1db03ba0f342d081f284a31b5c5bb42438b8a148c65a422f884242ea110c5d927c9081e3948004840b0a34209940a8407446c3b084070e2d04f6073940c803b1014686400f8c56189430e862f1342007400789e104064dcc6d4894f07e204f4110420393420814103890307e608841748933040604f46d642219342259420983c4801f2684007822f12ca104c110422f934218ac3128205040e0ba44998203027a1b64172422192060fcc219881910a256544e6413d884a50d44ca400f803a26840e78da90bbe103c0078925027a259417482e7084a24cc4a7834d07e2222c1c788d721ce5334866850f27e255a4466413d803a36a40078925081e177c4d0915f215e2044a5a8dd1129d003e214800f0dae259200ec22f126604f44d0841729d208bc49989e907ea00749b982ed0442249412188d71116080c39889948487268400e822f126627a49fb897b073236f2117c9e913420ba447f88bd0f3254ca113c8532285080e1028203020a373c6e0413d8c4a1874347877f02790886102820701fa47c20cec4b71dc1062666684b7094d059ea3890031fea093c751413d840a080c7bd808b9faa09447c34089849a402a043d02f200609447fa407599fa512c7f882571ff901be2e291250f9901b61d389c680cf1c8c00240659a2620044514063a02240b4242901c80bf0e749c440538bb61da2027c587239100f61b9836f07d500d626c84791c4a47842ad4033822a01643c0400580be3f4c0198fa9000a12247408485069d00160198fa900be3f4c01a8e810056014c7e180651f3200143cf9119058250ec8a684d31fb63bb47f482bf0d921d7437e400580be00cc01a803d00a6130425d8fc31f523a0401580051fa60a04787806f00c601547c28681009d019602f803d006600d402984bb1f523a04015800503124b6402f803301123ea4002923b1fa5018e01980351f523a0401580050109014e0198fa9006a3a04015800500c63edc02b808500be3f4c0318fb70cbe00cc7d4800500a5018e01e84971f99014e3d088852475013e02991270ada3d6201ac00500663ea402f8fd302223f0c01a8f71044d00d602f8fd30cc2197409e8f84800b00147ed804f006a3a02027c04f1f0a092c02f8fd31afe360412f825d1f32018c7bc4035800a3f6c01e80351fc23f3424f84b10ddd013e02f804f1fa500d602f8fd3006a3e14027c25704a23a041ad8f78806b092c02f8fd31afe360401a806324c63de412e8e80800b00f402f8fd3000a3e1412b8e811f9a127c2588166800b00f402f8fd3000a3de412e8e811f9a498c24f84b11a45001601e8035049600cc7d4805f1fa618e46bf804f11363f8434c823300863bb413584df1046209441388890f5a484c358829d000a06747db403580be3f4c7cc870b0069013e125805f1fa635fc6c08013001201b403380751e1e3a047db825f1f32370c03282ad009d01966e18221044a0c6c30a861705ae090c14d835c80c7194c15c93d50446002c00483230636091c16b861f05360d74120403d845e3fa401e8e8100663ea402f8fd30056018c88c82c11f8613647768ff71fb6019431c808b1fc2197434588850f420a04043406580be3f4c1258064811700cc7d4803d1d0200ac031911900be3f4c7e18ff71fb6022c7db8e070c7235fc6c0930122da3c3c7f280510e8637f438187071f323cd46438c2101121d7c19392d523363702117cfcd007a3a04031805f1fa600cc7d4802b2232) (q (ReplayFast.packedGroup 6 0x18742cc4439878e15441a584a527e210e221dc04925964e2c35c44398252124c21c843f087610f42cd84e70b8617ac436886f101220dc27086a90d72333c6f18ddb1bbe125c2cb459b82521484273c59913650f0e1d483c2894b4fbc1a543c7869615441e384a50b3204a49f789a6894b26741e3c55106960f1c249843f087a166c25293ef13a6170478c87791b05129609481470b3225cc25284e727e2274a252c4a5078624741c394191315166621c843f0b31166e21c843f13ba4fbc09489c50b33170439d959484e705d4a07941107ae0f342cc827303be03442d181270cd916660a2813f0cd916467f686b88abf0fbc383863d086115360648182896f53f49e1417f8a7a05fc0a1926e8697124c480834b0b8223d21a5c8f10926240425288e1078e23ec21f843d12623c641e1834b075223121a5c5e502ea430c69d834b11d50f1e1e38904894305b40bb8324878f128430d8625096e4fbca0e813f09ce157c1e393ef220604a405c8439087e10ec2a68849109e215441d855d0b22207448c4591a7de04fc88180b9283a10e4337872d103a261a2afd3ef027e04a4a0e8493087210fc21d89c91246153433788490b22264a273c4930cf227242e489b6896f124c27385bf0b36542486684b713cd139e21c843f0876157c0948145027e139c49589d30cde15344cc88490b232154396855c89cf157c09f8145025210e421f843d078e1534424884f10aa20ec31d80b901ae139c48c85911211139e06b80b90926166432e84e7136d18ee0a3813f028a04a421d8bdd02ae197c317c66d0d650f1e48e866f13161cb41e3455f892610fc21d862f1392274c48e89b30b32076c139840902ae252c2af910f278518be249862f13ce26dc491863b09ce267a31dc493087210fc9eb81db12f21024384894d0a9645f46f244e7892610e421e80b901a2032406b8307129a3524357896309ce1fb49e4462f887218bc49589c10c7602e406880c9060e352433d89688c7710ec21e81dd03b609cc2d083cd02ae42d4073852110b518be21f843b0b324f5c0ed84090c5e215c2af815704e618ec487462f887210fc42590b30a961c244b793c31279166605c80d10192035c31783071a9216644a3895f078e0a3436b872d045e540c4c345998872166449c867b903a4ce4a4e4599887210f42cc462f887210f448485991231189630d84a10c4a18bc33cc5c10b8626ca317c4a10c361294312c6250386124c21c843f087a279c4e489b727de1724094862e8c4b070c2498439087e10f431290cd27ae35442df80b9101220d4252894d0b2226da32ec439087a250c2c8899a8c4b070c32e84b78926272425b89788c37128424985dd01b243348818b4301be04fc259861b1246279c4e48979038612da30dc1290c36197c31244b383c20f3433681ef19ea05c425983068cdb03e4336466fa826169c336c0f50041197e21f891d1222243a312c625134d186e09481c30cba186c4e9465d8b8a129231dc5cb0c7512de21c843f087a172c38484b68c3710e421f843d0b8218ba250c4a1118a124c469861b0b8a23742e193f1119d169e07c9408894b10fc21e81c31e310f1e21f843b0aba129488583c727e90f0e21f843d0bde169c43683c3101119361c286c489431284312899c8c6317143c891008b4f10fc21e80a9078e3c622c8c6af09cd154624989e2896716b40ce44a1892612cc250890112461934249865d136e15444f385cb0cbe16842d385910c7625e22c8d2f1087210fc202951f23521644424854d02520cf40ed83d707be0324a4089a48b2315542c886308cbf172c2498439087e10f46e8894d0d5e1d6c4bc840523ae078409480b90a9a1dbc273465d892615444f38d0d080a338c4bc4551887210fc21d85df081a193c0ef910302523fb402986fb0aa1193e20685df13ca078c0248ccf08c2194435c464d8c9a10e47d0464d8aaa1932250c4a10aaa1642250c5c10941193624985928b23124c21c843b1ad2357c6ac84910b2113d6aca886f109613d21acc22d06b118e609b86388c3712841e3861a894b10fc21d84a48c6b14b48d14631887e10f440444f5887210fc27a4549878a51143b044fba7b6143ca5c4493934618d42f084fb092616242a444938926175431886048c7b20f425844fb8c7a13ec4e7463d89264fc44f546398e0e12c2249c493137509fe06f827e8c6f4cac45a4631892614b44dd457d879a3a42279c57d0cfa0cfa249c9cf09e618e421e86370c62175c8d1851d082e18944eb9411281e039c214849312cd18ee21c843f0f9a1c248bf44f38c72134c2798439087e10f44e789270b92070c40487bb1092152c37d863b120a532c6cb897d12a20b7c7d0463b8872172421f843d03862024424854d0252152c2ec91d727de25f438489ea894b129497b46398c6a16244e786378a92172420b8439087e4dcc46c863112a20ea49f783f10252206c2a645498a92241231ac62513ad081e1a082068c63273c27d89ea8c5f4a842a6454991b215244e7462d8d521bec35c462b89c21dbc2a5460f8b0e013c294c3670c1513ce31584f30bc61cac4d1843b087a105c2948969293a1b5c45b88b9117a200c3ca87990a36039c453925f084e055c4cc8725072643ba294c52f0bc61cac4d1860f0b0e506492d85290c5a22d4a4e932712ad18b621f843d2166) (ReplayFast.packedGroup 6 0x186c29c41198aa614e408c84150386113c50d88c90b8617c485e95492b1a21b443786630e3a42bc41b884b143a079c02c84c503c614dc3fb45998b8e170c54745538aaa113c29c81190c36105450d88c913da170cac685f1217a21b44378877215e1ef43cc81e7215654fc00b811500b218fc01680bd0e15046629c844f0232186c4fc4539889e2faa0f1c5c301d61b3c2269383103a1aa405c86b903c61bec0948552889f14e430d81191aa6170c3498b1a889b113c22686e48a731f6408c8693096e27f2235ca3722c230ea233ca37148245745074377aac22a9208cc59906ee04642338bf71436105c45f4467aa12354a08cc3770b3204642e1814b2832105c25b846708d64d7c40c446b87c22f344de8bd488cf288450e8a1508d6285a08cc555096e04642e18cbd10ee1e642338a990f5a0fd420b958d07c210c421381850e36334454444678b86119c65e41198b8627b44648a2103821314aa4958d197a1b3c369886d10de20243de90b30dd642ac3ac944102321ab42a38538917f0fd4455c3a92b051eb654c89bd1515166639c85988c9b104ca5a459986ee16643d68a1b151e171c20b85f11b5e21b443b8bcf0f861e6432647ad8f5a5272448c3f1082e47da2ccc3770b8632f425b8a1f152e119e1d48466896f170c2cc4377896e544c1bb484f8296213a29cc5390d1517b677a84df202112de2f484b70bda2f8c55985c71aa517b62e183778bda21b43e1941906ed1fb609a8c168fb3286451b85c31aa51f5e1f888a48e7317a425bc73901610f1e1fa84b682ff344c8888d40829717940bf814b01a20324336818303e1052e2f2817f029618bc0c1866d0fad052e202814b03b50dde3ec87ec816317943a693c50bbe440ca0e80b106ee0f1a39cc5e5038e1de439c85df22064fbca0e83c702860ddc29e881f8162207a447c725145d22269938a0c910f1c94ac647d7a16a0f643eb8cf4899f133caab40438452011c02181e283ef4f840fb48858de6420a335c1a91b8107dea4a948503ed026e335809a8f1f1e3c7b0488199f23b3243dc707166d1a5e30c869683ef5254a2781f68d8b0a4405b425588d201da126d05f049a0954a37424d9eea09347c04089807e46a2043c0870112095412d8ff0894f129c3628ea304ae400a044c0891ff906460c88e7690cf072c89a40cf8042033c05b449989324d02070c40301c121961fa80a890c319f433884be85bf116432a82de90bf1a9c187464d87e6217c00b93a9084e0614326485fa9762f6242ec5db061d216642c94ca90b7105c05448598f7a21bcaca48578b8e170455a44f382ea179427991c6909f50641db848f1f35211e423884f08f62752427cfb1091239ca423cf9d1f46120c738483da0f6407c39f907c9077072ca5b4835807e01240dc482f8092054a415d2d327160b0a414c64b08c1209620a94f490430edc2478f8e903f4ba435c448f9042123c40f4821891e0ea41ce8a22903f28bc1d18c08903746ec60f8703182d202e2d1929a8b2f165c7e7480185ee0e0a3f8c41707c11b1636284a6863b000418e47ed8ee21b5c9938bd68fcf410c1b18cc720711f8e20b87d9884255ba3ebc5a5016d0a4e14982c28a7b006429e93168fab05ec2f347b38f9a22bc3cc8cac81bb05e43d940cf819e03723e5c39b01511f1e2e085c3165916062c585808f831c24596446b870e1c2423542cd8e4a0b323d9c16f0041024e2c5802101264ff23d7c52119ee5272037c52100dd1eb68a885f286070c8418186b90f4718649dc4791802a00240a8478f832e3d023c6d4e716151e2e11f87a28f0b0ef4987478387521e06952948e8e971c1c3a5476f87520e745134761884e00423adc6cd0e361cee11e90ec8e6310a40084713857e3bba2afc39b026e157a282c3f30a091c462e085c31911037606e80208e1f05a4385c7b3000d1c06383813729f11bf63928c3e8df31c9462b46ef8e4a2d720eac3f903a91ba622584e28dcf115c280435588120d52372c6810d151b763928ba487132aac550838914d91b663e3915e8d8b097c74b46b3855a0ad41f546b18e4a56ea351c72518950d2e093802080670d2c019469b8696223a003c34b000d1a661a5878c8d230d2c3c0468b8696217a340c34b0f1519fe1a587848cf710542098afa8cf3457c60041898312333232fd15f17cd197697a8787113d19263008fa080bf1c1402f463d85ee3a3a057c0af07d518ee36b822e8083176474881df008202b62138181015a229a09ec13d2825189636b852126a1146629084c522be03c436b85188c3b0ea46e4461b8752553a2eec41707e251722cdc4992689166629086d72a910d4621181c3215e1f0c1a888068b230bdc1d68d8a8acf0fd4a114435a97e52e41a5870500b253148709315115a045409c843502d2344492c87b08aa3115ca0a454d85f60a3a29dc7e310ed10fe2058d0508b23fbc32a8762887b195422c434b8aa20d2c2e3843f087a070478c44f58ace1f0217dc53b05f507de2f2818303ed139e86c88da89670fbca5d44a58ce2124c347443b881a10ec6bd859103c5125e19291028927192432386b888732d0c06c85dd01be04fc25943c3870e11aa117c28d045d0d2e2a883c306950f1e2f2866d03e2153467a43c389ea565c4ce434b878e15441a58439134e237424989c10b860f0a249c9d30bba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23401048958e523a5442a889491b704ec46d49078282052401048db8e0e236a482c5df219a240e9e292ff1b4d240619d875d101d23fea12843108262bf22a7c5350a9d23ee1d38b548aaf07fc1008806899730142658c7a8a37155c28d48f79d0a282a47ac54703ad141e29a850691e3339c9ba48df8f12001a458c3a7085d0f0642583c090074dd445894d28feb039408946e98b92131428f86e88fe71b5c3fa47c583824c8c29a87c4859b22e43f988b710060b32233c1c308ce36620f0c3bb049903b62e8841711be030405e8017188a204485787c328e603b20a1c40523ae050c19281e08a6314d429848efa9960e6492048e1870e0bbc25647318b9e349a0a8c151149d11c617b833c82a311c44708a3f082e2844522815121be27ca0a8ca1102a2287c2ee8a3e82a328fc39889ff11de42bc3e194bf29724f6c6c7815701ce1b3438d8725146a1094a6890ed047a175c9f79103283a032416783bd02a123be20b94f7142123ae51585911415238e2e8953e91c30b9c1758a1f147e282c694939081db52fca5c8d8f022a03b4392870e91bb14bc30748d9800a438c7e548d7a5e20b0a467c6bd08a51a6e4f78a3902762892339c4c10ce612e233bc1150d3511c62388a45147e293c52884170b9e4dcc6938a1088e3233c5228a4f147e105c4f98a510cee27fc2139321114e287c07384c5293a1b5c2388840919f29144678a4f14a227cc9908a1f147e07042e784c5293a22d43de90b30fee1b0ca2085471491233e46789ff0cef29444f986770d2628441738a1e919f291c51b8567146123361bb8d48918b0464351c5e90efa3312299c6a30009058671781610a6522ae45b910b21a5223e85887d69113119461c48458202440a380c3ad2905151637d8545231d125615684948dc70a5436746ad81fa1cac2d38d490b4216b40be819d059d18a62e18d3e85530fbc10582a907920c4a2b0c3ef088905468d694db02a114ce39693a689fb0584394856089f31484371446ba7862f12227c5210e5a1442220c8bb0a424d7a1bbd41d235a4fba168c7232ae1046608c8377148906661f883ef1729046608c801f03320b441bb844f075211049b5846b07e22e8457495890b822eda235c46b086220448578b2f22c21392235c411082a2c4a227c5e902320b44220936b03320ddc5dc83f1075213f459788cd102111060cc8377118a11042278199082e22aa0ccc37718d502a61f985c7082a17bc05481991d0d0b4608c837705a203f4a4a82e711110b461bb84f905a22af429942d185a221b455e85ee85a304642f494390efa11ac2128423215e1f0c0f481e71b1e1dc407381570e361b34a6890ed05a218a2235c4230bd21df408c837724ee17bc436887708d642bc3e1879903d2079c6c7877101ce055c38d86cd29a21c5494e838518d6005c380446b90ee1e6443690af06ee11ac3568844911314cc2e38ab3154e29f41d486e587e2500a299c5ef10ee1e64a0d8c3b0a862a9a27cc6e5163510d687088a3215e10d2233c53310110dde1bb85e50e5604621bbc37713fe0ddc6b388c506ee233c43687c31b1e21dc3cc886f0f7a04642f4846709f22334447888889f328446cb89f288cf233c43b87990b86119c49a84f8907720eca6c48cf8b86359c2f8488f926a223a27cc423023217c4696886f10ee42cc3cc82e708ce13e4509489195e21abc59e46cf884a4642314cd8524721c521bbcd15119e21dc3cc862906ee0464367889126d62bc2367c5c305ce105c367958715e5233e3148b22918303dc07d80208c53170c2f7862910da42bc8b084e506ed18a668a862906ee23044678d1491a7177c9e283e30aa5233e08c85e910da23363e190af081a1d340e382e7297e52e49ed8d8f0efa055c07386cd0e364f146d390ed07c608f4123929d25fd230608c82e70a6e31f48ae8bb086ef231446683771181233646288cd1183345443787bd2a3a0ea446048cd8232109446285e90efa3454436886f10ee1ef43cc88c905ee0ba44668ab7082a0efca5a83a514c923364668d97002e2ec2466c385261d23261748714918b0b9c08c43778b8617bc43787bd289a0ddc1d485c32b1217bc43788770f7a1e641bb801709fa0fc453c48c18b8617bc43788770f7a1e64a8e8417086212bc45fc3f114a51c561de8f9b073f0ee41cf871490cb14846a9484f8a42340a40ec42118691f66a0d8ba88f5b2cf49e18af08d4b134435283ea88830fc41fa8bba833306642204701ab2e2b02067c955019d189621086248b6b0ea4380432d849e241a18ec32d063906062138180840f1554103420f84ba083a134c5b504d11ce620c937a8e1710546b14381832a0e02372c57f14b518fe209841515ed14e6209841515fd113e6b38b2f192e0ea420a85c510c9046629c81190c7e10545fa80f1089e501231fc5390c7e2cba369c3a91b491b3e1f891588c7f18fc29c81190bd21de442786ad24ee1112356c3f507e62b0231fc5390e72046431f84170afe2a3c36b8abd22a5198e2e383f3015118fe39c8119143627c430dc4130b8e0f4a238c4711169046608c861b2a2614841ed8be28c37186c29c8b1b0d262f8a30dc53917c6108439c86d71566171c8a94553880e0bcc3b245398a42046229bc52118d5113e2e185c11919046622785390232565c60341e387360fbc87341198232) (ReplayFast.packedGroup 6 0x1df468293f1121e15fc488c5dd1421243e48785c10bba29fa487c41307a5186e462861b121e038c2099587159d243e462801d1d1651a2373c52b01f219b418d86e692172afc1a68acb089e2b12481c77b00350c3686693d701a2032418648ff8ff605243fd8175012a06e247dd59717a923beacb8a988e531ca444c48db8bb61b0436848d78bde4ecc43646d38b821b4a469c72d115638ba463ce2f14f11dd62e387748c5f107c9b84033882a00ca1a5c095035e0d2a2efcc7b18660174654862f05d6177c31782e711b518be46388d705d2234c1cd862f16bd234e20b88d291af231c46b838707362f246028a4f18b204f6146813c91b70fbc62d8c0491af301420988d2918f231c174839d258a234e1fd8c9c918f105c46348c9884a4c3a463cb8912263272461c8b52939224e2e5850690eb0f3c93a47ef801a00240c9478f850a0ef2340c06b228232e22e7cea91d71164e005800919a91616005945e8a0b0264047802083fb0bac36440b1985640d2045c11d23190176058957700b9020e9f092730225017605882e70efa022c0418195147a02c402e936b0a0a0eec0fe86810fde400c2f2912127c6090493980710b0a0024751954d0f1d141604585050efa02c402e936b010621d4a0c86fb032a28f456685930b9e40a409a832b1e99173e2e78c7090eb01743be80b10a0a102c3a691ff05621d8a3f7c1950e6a1c942c990268e27242c1bc4681832a28f434081fd045a29bc5b5878317011a065f48a9517f62f7c6e441fd98822f7c0fe405d8106065402e808b14120eec3be8f9a83fb2ab46e48c5081170bac058405d81620b9c04181950efa1fbc28280b105d628f47cd88c3159a224c02e80830162102c158876306563cdc09a8c9c80bb3e6c6c2850501620bdc041840b0e9a00bc1b0835d06ca00147ad815b02b20c14205805d0ec60cac1948f370586065c0858e8280bb3e1c0fe829d05721c4c7bd80c1017a19fc34087e10fb6017410a808b10ea368c7d548c3964229843c08b32912731a431f889291473fbc46b450598f6020c20b87ef192a30cc2828acc91273724645488f837a0cac0dc480582ee201242ec16d0dd920160b682f0810702c4abb80828ff7504494a866c861b0c1c2d185a103e607c41eb80f90cda0c3409347efa6d602c22e7c5cf082e2b24391937507524cf2151c0e705451e8e0db809d28d91dce1c987728f130ea46c9434387ee0a341a147738e4a1d623b6c725083a207445a93328eb3530400b40b1816231ea39cc72f07051cce3d187328ddb027486346e5a82a01cc25c41618a6a0582154c15d072e52c2058c0b118b20e4c5e480b10dca3162058c6ed0162325415489ad01fa4fc45279495159a173e69c8ca285531bb4212841717920fc459d82a90b9e0bdc1d7930f0b2220444588b888b9f02c464a8c3327e22b34a7388130f7a532c64e42a99676105c3768a4f05522b342e78591147a372464e45cf8b9e293a154ca4f0dda10940588c950bb6071c206889302520aa417b8e6d0b221df42a98a3d1b4e349411f832b29410aa661994e701623254206889302521bb42ed8bc9149e204c3fe87eb07361034154890e8e1f1b5c3e187ef0ee6201a376cbc90bba301236ac77d11911b4620394908d17027c29581128c5f03f4a09862e8d0f1c6c3ea463d847e47b217dc70d05f504be097870e8c6f0ecc0db4297852e0a3a154c2a929ae4f62317c39d1451177e1ce88fa87971aec42e40b189a6020c0ca83cb0bbe4c0c5e48c5916761df439286371b4e02c49f78735118e40da2efc3cb09a6020c3be862f1676177c31bcacd0ba2030c66d462f8efa0f2c269808315de0ea420b85df150637245df45df8bbe169c0a189028797134c04183cb289a31621e5c3cb082a134c041877d179230cc1d485dd080e0bdc6c98c05159a10940e38e6d11a50f2e1e584d301060c142e7c77d032a2322021c40d0bbe4f3402145058ba236ba1e5c3ef09a6020c1cd8c0503ca0f2a279c4f328210f2e42988fe878f1fec46d438f8e464cf4a394351836e15bc0df43438dae1db2165cd290fad0b2607a809d120e06da08dc1c30f86201c6c7871d023503b6447915e8107325463d808302a203b41648ca91676173c3ee89ad05ce328c62c94bd0c6e38ba164c0ed01061dec0a88ca9167630141fa82c905d62e241658c5a859332a42e783f5082e1b24a5e8bc91c7e1d641e3828d114604f440387c318b20d0c7178f6702ea328a067c0d70cda18bc0b880ce81db020c07682e7297a24445e4420d828a0772076c0830ef60832041cc7b02a2020c1648b8906a20e9c076435185ce0b22076d36b159a0fcc5c48c0501da2cec452882d1022328c39c941918b103b64ef80ec85932e245e482c906a22b321acc4172a010d4620b88c285970e141c7839918b230cc213863c85934fcc131c77d1205020e174808302a109862e8850481070bac041420d980a006e36f801a81071df4482835880670fcc477400787e6105c21994a51022204c40b88e30d8642bc3e187e9017a0304a5f81e927b6363c08a805900661b5436882c905961a04003879d07960d44376868b0f1208341cc826304c21a1c04144cb870e364a1accbc909962b320b2c729072a059474a880506b1244e1cc83fa9223105465485cf07e21d6445787991162243e1748b889213)) (q (ReplayFast.packedGroup 6 0x1f54a36835082ab009c14f86d302aa2964013825882ab0554013829f047f1b4c12c4155804e0a7c369825705c217bc436886f10aa1ef46cb8b1d01aa009c21283af05ee101c2f4877d163605542ed86b50aa608fc1bc866902ae4fe458f42e1853e009c369941b16210b5617b84251aba179c31e8378853f0b5414f841501aa0874a5a88110f864eac9938d8f15861a1c554429f853e0b5616a8ab50b820b5406a84231a7a506c743871b154a055c2f342d598e6171c06a81950846506c46b82d485b70bdc1d788c885ab171c2f7886f0f7a0ff40e194051d0e016432b80ba853f0ff4a2a4257804e095c14f8aeb004e2bcc013849914a50a7e12b829f05aa565c53d42d5853e095cacb84010b362eb214fc25717662a1caa390010e31095e14f9597053e095c0138728853f095c8008027164a096620b86fc84af40042f788770f32095c12c89351571096612b900118fa0ff438c4257a0020ffc38c8c7307fe13ba0f2c2370cd1073619b800101e5045e08b88811d45045e08b8c1b1fe9045e12c8cf91ff903ce17b92cf120e0734371402781aa009c040cd490e5616b407e809506d60c1a013c0d51a9217a401381ad1a1d009e1748027080e03546a481710e5616bc2d08429039217a404081bf120e0a5412d8ce48103009c20380d50e5616bc2d08d490852503c07e81c90bd2069c3be86d11d063e6c3b28f3705aa163c7bd8477053e3eac2518fed0225009e17485e90ef23f3c06a85e90ef23a0c07e8f1100a23e6c4d68429281e1cd4002872b0b5e352418681e503920b140ca81a71e6e009c16d86fb05aa3dec12c811704ae29c404085ef0f3a21bc3d587bd196203ca16acf11065e0c7c1f5861102260b54237851485b73e6c39f8fe684b70cc492a42579682336459f40d5860a214c17380d4846b454c69e9405278e3a1a119c5c50b82292a0b3c425047a200208cc23f10010356462957f01aa17a42cb40d5aafe14ac7e28fcf01aa041424f82db1e210356abf8e83060a214c17484771b0a361c00e86a3058a035408082d905a60b847778f871fc60154333811906821b3c11a87e50f4220cc9738f7b04a60c8c7cd4119877604648c58f9a81ab3a0c7e782e90a563f142698f11022603540b383e704663f5424e82da84670ba46c2825b04ae09747cd8f871ef608f411943e787ce3f5424e8f050dfd0f9e1f38fab09220b6e2868fb882cf3a0c1dd81191f36066c2878fe314160b6c0b341198232185c2118e8681ef0a5407b84cd019a02da46dd41b174d185ea0d8b168797185430b83ca8a2b3ee428a8fe2917f4bc4a9444a78902419212dc25b04be3dec741810b19a5059e253929302cd03ce7888e8300a203cc77746a3860a214c00f86a28e532b941ff8728910f1704168485380f21554351484fa83629e2097c12f03cd1fee04a89088c9b214c32647298b362c7237ed1590eea22fa369c5c70b822972358c5c50b82328233bc5c50b822cda03cc0790c6f1a4c30d41198b8e03462e08ac480f3038430d807901a2104c3ba8a6281a30384591407980f200746a888c480f3034403c841f256e204443694b52b2a2f0203cc0790ced034659c86d301a2354408c40d18d624a540a393d701a2032419280dd011a18dc17646b196461ac440c88512b2a36ec65046d3a7e6046600e81188d63104ca5a83bf075227da33bd59518e5186e0548bd28bcb0bdc202814727ae0f6e25087a282eb07e42f740a98bca565c05485e50b8a17bc43790b307b61d4c6a88174825f016433b81d281770ff4ab380bb03a600b409745e581c22bfc60380a927e62faca2b8a96815302a45e945998b8a17045ff40a981c202a227bc3f10e310f6e546934117c902a6462801d17d602a44fc945713d902a61ed80a90da62a421edcaf90f06295210ec3f10b821c620c5c5c5031505d65f28bed29e2166a070c0e102ea2faa104c621299103860708175183903860ba83db0bd21df40b986df01c21cd428884f681c30c340e485e90bca1feca07814907ae0f341ec88570412354c29b82ed043a038419e45118e461bf2284c5c7038214d428884eb8a121572220c7231a590f6e0ba83db118a007455b43db8b8e0f6a1aac441275505d60ba801b06aa2f3c2e1859902ea006c1aa8bcf0b8650645e68521110d0d5600d817506aa10e454485c709d6166647e8bd089d7006c0ba835508722a242e3941928362f321aac01b02ea23141aa8a8927e223ea1aac01b02ea15fc50a401b8bd21df400d42c987261ca2067d3651ba20d5409f85a5019d05d616484eb02ea186c1868599151e0c340b9884f1515186e27588c482eb13ac4628173082e186c0ba87fb012a05240db83850cc5186e39a86b1000913ae30d801d09d617a454885c1088a0fc446d8a748c37007447784eb882e1dd2164c2c90bd21df430d8173061a13ac39a86df0de21b7c39a95230c46428a378c72309ef1b5c85144eb83921fec2f2940f11fe02540a483d7079a0f642c5820905da087419e80e101a60b7c74d40e1843a025406a88db01c23a6c35f84f709d61bc2164c5e90efa186c0b982c90df31cd421fc6f900090b262f487fb11fe243c04a80d3043a240c2c5843f1d3505ce21382f728260ebc0b98e8f0b4e0b22487c7fb281e05d40a483d7079a1e8c1c284ae8c37186c46246f98e461be230dc61b0bd2) (ReplayFast.packedGroup 6 0x9562e183f1060e2c141ce885a820721b443b87c30f321f5c57c88c1264e105c3b893a90eb62c52049d3ef2206111c046941d0192037409f864f0b1616040498469097212f408184a504ea0952183c5c30a4a112c1838837109634da02fc02700b2079416a805f07e2542418a832f882a126a18acc270b36308a170c17b0dd9017e5988b07165a0b8445487ff062a2b5c174805e862b1c241f8820b073232ac18a432389ce0c8a02fc63f2a2a2c1c02f8b3086471044ac0431fa76a24d2189c05907e207940138313063e1c4438c431f804e079418f805909ee0c4a18fc5c10b8655ec61143138f8e17bc43b879911fa1e32186c6af194d0b869e18dd70f822c1a16ac1e502d20342131c3a116d90966013826283cb03449f881e52a56009c6398c7d1a6630720f2c0d11a1a0f441f68b43027e037c9f880d905aa105412c81e505c2039c96e42599a1a0f441f68b43027e037c9f880d9082a1ac417080e704b10b86170851d22b50b560688b4302524fc402c80270cee0b545708b7915e50b5602c80d127e219dc68683d107da2d0c09f812901be036416a8b3d004e2cd458687090a72481a16ac05911820b84174851d0cee009c18682d5115a21443b38b34861b2c3c59b8adf0ece082c1cc886f10ee1ff43cc93ad06250b8690d890902250b560138757166a1c24586429f823a054a131d595172d0966a9381e884af3454583423fa2be2faa10ec69317dd067634a8fc682e33454597416ba15e1f0c27d40d182e2034442b85ef10de1ef40b540d1833a10543ba80d1041b0fbc38c419d80b208fa0b8c027183a01640b885c707e61c6412c4171804e2a7c53b821d14ad05ae55b94cb18e504f62908cb48103171c46b405980b210e4040816b027a54dc5f2886518c904f602c816b027a05c42e0808101c210e4432949d116a42cc3e68c9682e30204070843904e605c45f9806f180505c627c808108722f8a09ec5c102d60164040827308724fbca0e813f0cde04f42889570827b2f9c09e8bd682d7016404080e104e610e40b8817f02d65424209957b00be326a0bfcbf917e254d41aa417182e2104c2e0805901020384139843902d633843d7805f192505c602c808101c209cc21c816b19c22fcc0bf8c0282d7016421c8169804e17a4131413d889e2f8a040c72b1a9203f42d085ad02e205ac192819d041a008202cc1692832020402c813d177a2fe42ee8c6e827b095c5f2813d1759095eabd80e082d305a404080590382038414f825705aa2f9212bc0e105b60e1c12b42dba81e103c331429f81c2070414f82db17c90a7e0e0829f189e2ef44708bf8853f07fc12bcba30bba2f6a0ffce2f086e12ca0b4c05901022a4453f85dd1569020602c87dd0102352407e89ad02e205ac0b485c7004e07fc12b829f189e32245de8c6f082e132a14fc5c705c2171c6a7886d10de1f0c3de8e2f2a7e2e8c0618c4884af302c6148c23083a1cb42908d2c83ff171c18d81130a3a17c443687c311a2095c61e41699552081c561405980b2038442c829f00b305a46a4816b02e2055c3ee89ad01fa02042e081ff00b2105c1f985c122b107fe2e0831b0d16044c28e88d103fd05a66a4816b02e21f744d680fd0102170448580270636044c174851d02d217c2170cc8d0a42354c2f58be510da26b43e1952480b30164186802705c2070419783230a420c7a197d4132832039c633862517cd0c8e61d8bab0eda2f8a18fc5eb1aa621bc5f1831f17190c3601382e10fba319c5d793230a421ef4183c86f0bd50b8607087dd18310166183802700b20c3401382e100b10c7e3de9322861b2f8c3e28b8c860f009c02c8d49135a055c4698c3b0f8a2e7a02cc0e1135a016460442e1a93a0f0445a42d585aa230a16dcbad18de0d0c61e42d5975a207461e42d1a93a0fc420b838710f10a7e55b80e1082e0a7c9fd88bc853f527454b41ff83fe21b42f541ff8f86215412b81ff187d095e7178c7682d32adc43688770f861e640b483f1082e10bc1c48e2f069907fe4448bdc82d3231c54041558252200a08dc7ef2aca44a407240a987e222c202cc7251c5e22dc8858508804f0c1401380e100f202a408d867700b1046e18280d5015205549b3900081530c14013807901c205a408d80a901aa4fcc4438a5c82d3046c1828027015203549f981690b82215c3268a7e82d30c140aac0271a9a02a208dc5c7060a009c03c805985a202a2013c0d500b205a40aa81ff0236009c12b82e915a5095e06a81471686204c85987ad165d07fe08d802702aa062e3948b2482d30ebc2f2411b80b203540ff816901aa05540f285ef0236062c16d886c82d3035402c816903ff05540ff936709ed07fe06a952b0bde21b485787c3084634f4a5f871b02ae179c99384e482d303540aa816903ca24c4343818a83cb17142e08bc28317062c3ec416981aa54ac21195630d0e34f20aac0d527e60166013815500b22bc208dc175175d016602c815514fe170406a84231a7a235c427871b0faa2a0202cc15504ae101c0f283f30b8e17bc43b8799284a0e1443787bd215654fc0169507014e21b485790a9022a04a40ab8059082a0c1406a81950a76046c2aa82d511b5046e0b487b10cfe07fc08d41e58b8e17bc436815501aa079416d939283cb095c0aa85c701aa558c203874d05ee0ebc21280f303ca))) (q (q (ReplayFast.packedGroup 6 0x27cc0b8801f01020b5407180e10b8a30da071c0e3003e020416a8b9a81c303841f8844481c3007c04082d5183903163a6883a803f05d4070808100361fc440c88512b2a031400f8b34818b0384040839b07de439c36682d504ea065400d85e902e21dec0f1842901fa07bc6868b431f3604741e88791018a063a0f1c171010203843f8881910a256540ba8389166d05d604080e107360fbca1288110f864ea438d90e70d9a006c20a950d01ce1c2c0ab82d50bd21df40ca87151f3653441db40e381c60202070c63101c2020413a801b02ea4fc40f1417582ea02045918c43071631ca0bac0e10102065400d8175062a078e00f8c7882eb2c8c63e80810bd21df413a82d51b4e4f1497494170d760a3c17f8c730846006c21282d5032a1704aca823510da08dc3c240e198e605d4040c171004e03540408a2d2b2e2892040c027046615845208d351471006e0f1801b01020384106823f0fe2204c40c87bd10a2507caca8a90847f08340f1819500360f0a106c23f041a078a11fc1e30036020407083c10b320de20f1c01b004e287a040c23f0102009c4fc861b15ea1fc440c88512b2a2be2040c081084208fc013827f03c62c242e083d283c710840f185c107ce2c8a0f1cb1d0dae078a040c081047f0954349823f0b822ff211fc42317fa186caca83e710da42bc11f42558d26009c50e861b004e095450c43e787de1f2a12ac3ef04a9038e07182748787186c50c8d9115190f0630d8bed1a6a2f921c7ca5f152603b454043898b8a0de61cd8da486d71c8ca9141dda37a4c440ee4355a7e24dac48243518d361fb4099813715690d0e98e86e885b71fbc41a4257a7e22412121c16d24d508369f8827483b71b0494b41d5a7e229420bfc0272af628fa0bad5950b821c1c92294f282e34fc401388c48103009c4ff4079884e190a037c6d715fd00b660e8773181d009e01382e700f218dc03c8423010200b403785e90efa009c21185c703aa341429b9155019f1b5c5f5402d80de0fe4412839d019e2044409870b0f7a00b2040c07902ea01ba03cc02702e2186c0bf8079084202020bfc24316190206040806e82e305c420b820c82e305c4037885918e505c60b8817f00de2164878839d167a0b6c64d417f80de05fc9a690e118f905fe1fc85c7093505c60b8840f02fe105c2108c01281e2bd20bfc171004e17a43be8d0500de155442c820d082605fa0b8c5e90efa009c68281db00de2164639839d29ea204440c87c310a201bc3b8862305b605c20edc06f07f2171c24d81da841b10845f541db8b8e14dc22041d58d2625641068bec819f105406741c58e461bba016c7c31b1e4f6c2e381c107f221640ea95750aae00b409680d681d7131428b40d78a2603bc07588090d32156437581c4819f0e74a86406f804e095c6a8936b00de31cc60e8d3518f901be12b802701c64dac1738d51019e035c0ed8519180e01bc5fe41db97ea325c64686d90f99035e30d85191849033e12b802701ae10240ed81291ba216fc9b58d51019e2c345bc8b3c84af2adc12b802705ce2a5c2f4890284af095c55f802705ce12dc54b40f3875e03ca198d2f511450cbe1d1874a862b1ab446643138b9a5222183c0010d6505ce4d6817285ab065406a427f860a214a13ac1951189072e0e5853c84bb128c2a442598a5a09fa12bd579004d090e17380e082eb171c0ba420da63e10d20fcc4b91ad613020f2c20b0d123dd20c5d311251206fa0b4c7ef036d03461ff93c3268a308a049c3a1071d017e9db81bd00b304740c9402780be009c02c8b91175a07945d582d500de2eca02cc05f03ca009c2f4953702d2024c365881b1f9601642c585ef10de20dc42590b32786318c292824280b3024c02f816903ca54dc02c85ef031621bc85993c303f1024e0b4805f03ca03449f79103025202e4106809318e60c1c630420d81a207940b4805f2a6e016401385ef10da21bc85787c30ffa212c1068c6f273a2c72106d3ef025208346428707163e4f6432f82e916d105a6068805f03ca009c60a8c6507ee166c0b4424398ea307c22587070d96152c2ce84e309c20a9c3bc905b1b3e3ffa0b4c16918d907e663c81f918e908365818c1903f307e46a041998d5e31f209ec48904ba4b5202fc13d00be07940138199041a090c2e18415004e470424d4243804e47045ce859b172d08365ca8b611775066609e805f03ca06642e1820d03ca017c09e80d10332170c9f79103017204a40138259172e090c4378093106e212c5cc854521a906660138199172a2edc12ac5c1065d090e0138b97060e2e4a09ec05f03ca016457485c3004e2b8409e8aed04aa2bcc121870516f22b9c1e18129013e162c8748ae284ab03440f2805915d24fbc881809315d604a405c830715cd090e02c805f004e2b841218af2827b017c02c81e515d2170c0138ae101a2095409e8af284ab170c02c802715c24fbc5758129190a212c4378d40814705ec863405f80be0954051410387263042051c10300be0c4c0f28059004e095c4d783f1073a028c59b86cb0e0e3e5c7e583b10b162c6459594bb22ae09d2051cadf0c52028a13ac5250be5095e58793c3115a214412b410380be040c12ac5c309ed040e06893ef2206111c189941d0192037405c813f0252017c0f28059004e024c12a8b09164e0e7429281030be5) (ReplayFast.packedGroup 6 0x308411f8aa308763e2422593f1184908fe0ca81cf29b9081e1e0802d161a04e461b8d39040e2a8c3b08c0e827304e4618823f183904e609c8a2b005a2c34a0c8c0f26b630b209ccc2d183a0f040168b0d26b2303c09c8aa304e60b2461841398b9630741fa83c1005a2c349ac8c0f26422f4c20c81c1039e04b4a08858901ce05ac36b8c25293a131445a88410f7a42cc3fb945b11ea4312016c02d027209fc5158aa3185a053ca7d427f86862e6c60e81391546070c1e0812d0bc216245038c2d0c16181c612852f0bae308461b844b08021b0c204859f0fa209fa204c5471f4210f47e544018f7642bc13fd15f04fd0d0e60e813915460f042008a2b025a17842c48a07185a182c612852f0186365c1a18c20880304e455183c1032a100461885e1140e30b40a78c25026a030c76d84090a5e3772204cc25185a308497a8b7c8803307409c8d391545006e00d94de80bb006c02e415180360542001c01b00050ffe00d852687ef006c4ef43e7803632a21e9c01b19450f1e00d8b3a8787006c63d43c1803630ca1c6c01b149d0e2e00d8bc88713006c5a4437980362b6a19fc01b18090c8e00d8c94862f006c566425780363272128c01b18b104e660e813904a230c209cc423027228ac61683a921ba0c5c61b4251803609445e98c330bb237445cd83f1027228ac66483a505d22d5a128c01b186617646e88251173504e600d8c330bb2108c1918c31063e374412b8c37003630cc2ec8dd1173623c46128b43025204e2191c01b186617642f085890c0e0c7e18f802d16190c7e00d8c330bb230b4486800f04e610e4610865d226230c4612844b08ca147c81c8601207500b6016877700363074619831f0bb237445cd83f114564bb418b8c30863f30b460e8aa3082a18740168a2a862f006c5158423185a0ea46e48aa3186617842eb80c5098616cc00d8c330bae10340ef8129220602e42f08dd11a1a2e6c61283f1284a20444098d99106e212c2c38c2116b618b4519402d985a1ddc18b8c31003630cc2eb93e50b12178461693990a5e3094610844b005a2a8c3278fa0805b006c6168c330b1217849cc8c250a5e3084225802d02f6192441a845a862f3074211937511761f3caae8a2b0aaa070c09693f1266e309216ac3bd07720a3e1c08f2884ab044c1748cb8846f1d3c3a8828e804b29ac8ed8e6f1f223e3c2448f8909163e345359475004a3c1c19f82370c2a4b441444025a8ea3df47378f911f1e12247c4848b1f1a29ac6aa8d5704aa1f843f280250f420a2489d886b2b6613c42748edf0ac60bd4733844284ab198402a823121220b1436f8f94804b1e9c89c80251ede09541e28f92804b56446d5913b1dbe0a7426980250ad10956108810f1dbd08de7be833f0c2a19f4ad78dc7000a3d3c1bf8443036e281211ac5d923ad08ce7339131245a4edc0dc416b8baa18d2097c4c5293a22d445c88bb0fee1e543e782d4825b006c18a812d00ba30bc5648ca5073a438447988ae825b0c540969359046a30c2096c3150466105c6188acb16720e741f880171b26204440990af0f7a532c0968c890ee61d6487394bf297214b4627871b0d9a055c07390ed02d608da096c7c3293a2fe2068d57b01a1040e297858d0a522432068c12d26b208cc06885d7121a0952068c0d10eee34c2068c41707e2040c9a680d0825b55ec11983f1062e070418f841726ea04bc88388b5116e2c3c1c28393074e1ef4425910b0bae2c04568809d161217349fc853102ae130c37681b70b1a04a409681d729a614b405c938e863f105418f431787e2105c3919375220e22dc1c983a722162a6c5338a9f0a6a4fe42ae81570dda16342328a9c862b08cc20b9375117a1e6420b94b4825f07043a98195082e1c8c9ba8065116a22ec3de90b30cae1f3c862812f04190bfe2ea8ce8846708cc13ac01b0bbd04be20085d3082e04ba11bd1231a1108ce119823704e90b5631786d701e2146a097c12f26ad09d661b8c31047f01946164237846608dc20b957b150243c45e342378eee08fc9ac8735046a1b2c39190a519c21c146504233846608dc13a427f85ce2f4a13ac01b00ba175c13a8aa318622c343918759074e0bac5ab4275a6b224346188255882e4dd445b910b185a30849978c0e846f08dc11fd57b16721a4c1738c00846f006c02e93592af608d662b8acb19324ca41e3423384662e6453b801b0382017420b872326ea22dc45d910b172e14d42e687f90aba13ac2628465172a2e4c296858d1f7508ceabd8bc4841b08345848703161d0836382887a83df221437d88630de642120f1c5cf03c641bc243904a83c7122caa240b180361b2c058417f82fe2e143828b5282ff1c0c3838b5882eb17842c493e682e30fbc19141398cca30b2081c103220d04b65838b09160a105c22585c9100503f6a9d8e8516c5038e177838d062e106a070c707212606cc81a40d78386224a06ac72308461d1a013c01b18a9007e177838d2701006e00d802701a9006e06b801f003615fc60e40d7804e28ac00dc01f0b8e17bc43787bd283e006ca0d8027145e123c257401b8036007c0e085c707f217bc436886f0f7a532caba8139025a0204a0f88770f32009c06b817f19ae28ec3b784ae81af539c4fd40818f8642bc21194b9297e4f6c6c7855701ad007e01385e9003e1b5400d401f804e)) (q (ReplayFast.packedGroup 6 0x18c1318138858f102c0858111092a2404415835b058e0df60c480e284ff0a8c082810b02220b8c3bb860b0b1206d40d881ab06b21b141be840304fd0df6365833f1fcd0d662d29270867f04b440d43238baa281c9b685ad27190c562d292648603202c9f242e18baa530c9cc403d807a4f3a13fc095011a1fec4d5827e85970a8c088860b035606c4082810b0bae102c304911b0eca16ac2d686bd056202dc3fd81272a2e0c0438b42a3813e0bac34a805d013e0bac1514227878e10dc1e18227067d0a8e3bf820780063f52102c095011a26ac088809f05d60acc0da86950b4616ac302805d0efe000c84341e58b12055655b80b11595038e635807d864605540f28b2f040a2afc9b98bb907e2176407181510386105c4dc8d89075232444459425086a1c2c2c38c4d10221c6c38e815702b6056463f8c8d215e437409e920d192e04e49f781430252059c3dc8bf500fa12b407488de840b105c07181510c3a32320f2c3232642079455f83f3040a038c0a88c4d0722316c5fa420581c605440f28abf283234e464841e586464c845fa9373177207946268427040a229a0f2c0e302a20e44191932117ea4dcc1658bb882ab3234071815102aa105c1d490dd192e187467f8abe82ab0c8c64681550bc2081a0aac3230a462afc071878302a1038e0f28c4d064631ac0aa813927ee2afc0588c910b1223fc07141e5864631ac0aa813926b20ebc59781e5192e1d3420380b1192216240dd80f30d262fd20f2cc6b0646055409c83af0ea61ddc7cd80b1074e32440f28b7a84e7162446e841a840f02c46484155860a055463541e58b120b820aac13906460fbc0aa8abf0bb24dcc5dc839d016232442c4827327ca2cbc2978c7f0e16055c9928c4d0dda07745bd869503c9055609c81cf025a05542078415281e2cba0aac39d07f210b440987bd29963232071c773165d03460688b38816302c406881551b12038a0aac0d107e610543cb937482630fcc20a870b03ce0e143e488e9037d0346032813102aa4d640688c53072602c44738ac481a30554032813126b2178c99080b10aaa034410382a305a314bc2c6836685471b7c2aa873515762fbc36b8c4707e61c8c416839316e60ecc8184207882e2dba0aac0b100ca04c459a8a630a6a173420b872326ea22dc88593f90aba055c231815508ca2ca20aac52f0b1a027c25c81b908920552098c065016204c44ff8d3914c504c60588131149234e456241318262058669c81608263178c99080b113e6287c1f984130e464dd441688b71416442c9fc82eb02ae28440f8828d054502c6058806580ba019412b40b18162073c6c4937301ae04e41038131166a2f049ac9321069a0b445fe420782a227fc6988163a7e21dda032c06507cd04c66c480d719c204e2058c1cf1b1202c406b957b0271038e07184150aaa27cc56283150a6a1c8c9ba88b722163a549fc855d069a055c23283af037a027c55d40e381621054abd813901ae27cc562858d0a6a1c8c9ba89831575038605880e114a22b3c9fb813919c23282070c0e100ca2b12070c0b101ae03849b983f502720e74071841507f61054ac5875481c704e4382852d1a1a2d0c8dc83cf079a1b2c09481b10b1a06cc0d3891501c63a84640901d069a12041be8db9202d038606b813902a22d0c09489151491035e9fb801d02a102c60e18317071a01741f383f5016243348d385bf0646095c2628506816301741f383f50efe0fdc09c839d0e0a095c05886cb0a6a245444c85cb1a2604c406b80e121261c7c39388a9168606b442683231ed6152c26484c702c611320e5c139026e2b120b0c1610802072c103842700222b12103c40102c20d34562839126e62f041f8835883971ddc1d4840102c2065421c93210aaa1b7c0e586f1040d072e0e586aa8873155439a84270ed60db48148ac50397072c2ad440184ae05860328723080205840ab834d084e1dac21bc05d07cd10d620b93ec827b04dc383839b082a0fbca7393691a3e204c40a855f0f721c840ad87fd0f2600ac18c832f0c8a04f2214c5d71a150b060468095035606c40858105058110762c4841a86cf182c1b386048837504427985a30212468a208c00f0bc6176422381450cda33d20e5c52f0b2903160a585d90bc61d349f894d9018a440c40f81ca8813175c2ca91a2880b523c0a8440191564ea20e6c2f7039a4e521edc4a50e750f060798f168697224459743438d9e1fbc4d440af86424ba4057424f849e1f7a0a3c2f727ae051c6a8840507b50c7e1d483c286270ca41de42c984361532159c1a9069509fe29f9516846b1ae420682b32205081e54b8d39143d0466212872f0231010620387650df6446c354823518e631ac63b85c9098a14d413f8c610b1a0544103885509fa310c9fc93ff02be07045918041156d081e2e4884921aa0c4c103427f898a1724225851f0c5508d620387650df6446c35485e10b12161c0a886090a3a31cc6358c610b92112c9c18839109a525c2588207956e04a411a4139983a00b609c8c37040e28ac0168aa3063e0d52016c3c1005a2c341038a2b26b2303c2088139186e175c13f8c310fba4f94a088bd30a3a039c2968d2b184909fe0e7820714561554096420784fe081c618427f875209fa102c0e7040909fe0ca802d161a50641db8c2d027230dc1e088210b0e) (q (ReplayFast.packedGroup 6 0x1d400082b9055a0ad492488f9252e140c9b6804b101a16cc2dd835903f2085408980f90cda26ac4d481ed024e0ccc10341f9800605442ea852d00ea0ae406d850306b20bac0fc8313040d08b6027845e83f30b9c175800302a214b42ea80db00ea0ae4281835903f24a5c47c91fd24921ddc87291d902265164a3a4227ab5e47540e24079801244c40e28105114e01e40f84075800605442968075043f175406d84ff06b2076c3bb40758006054429680db05d60b9c03a85e302d647f410a811301ea03e410f8457030209041dd88f6843f000c0a882eb00ea282c0fbc52d01b60bac2f1816b042a044c698821903da47f400182e70b2a06140fb80868433036c0f987770d82081210ac105225607c203ac00302a201d417591fd042d01d600182eb05ce07e40018151043e01d4043c00305d6085c1dd80871d0a1ddc8ec90e480eb087c00181510a5a175406d82eb05ce08549cc8a070eee01d40fc840b21ca492410282c30df647641ef8113043232e41c1871b16a227ec50c841f0e8d085600181510a5a036c9b6807580060544360821f042a0bac17382170eee07e48bd8074843f000c0a8852d0baa036c17582e70106087c3058d1d06b2281c28185b105620af41ae81f9022e00fc2558870843f0b9c001815101b614b42ea82170eee439436091d92492516408942178a5a46d48dc42158006054429685d501b61afc94b85030caa0d64103d0e50eed08161e6942083f327d43498a0083d7053c16a41c584be1f9c1b18cee82cb3e9c10a8f7682633d5473d81971e65041e7a981971e61040e10f920481d7397473084851cc5024e39a81c5000901b61d483bb22ca018c14740658e6a024a031c3bb0669017e644872d1891001e34a8206800703ac02f840300da019400180070a5e0c5403182e70bae46d49f286df0206279415782bf0ce6217a081d1b50a5e044c0fc858508c246a446740eb80060194003852f2371017e036806526e6001c001806305d6237407583b500be06fa075c2e700c6000c003806526e6237429780eb2372102c8da810303724edca0a89e5009248fc10b4103a36a102c2978177100a085ca0a800b05224bc423086bd058503ae00380650b420b42036c0650206001a019cb23083e03c40f586d728d5003e2e5806c800f000c03182eb05ce019408380e3000e31846398b6d08961a548ba904b25a6116c3c384591d12002441a81bf0c2a452a003c03305ce018c0018065020e0b7c00382eb01d6003c89886952a76009a075c13105ce018c0018065020e001c071853901d60342098c00700ca4dcc0aa410782d60592003c03300ca4dcc001806305d60b9c47f85e12732038c16f8007020e2aec538844b0d2a1a24825410791fe17849cc80e3000e14e40758b2908961b7c0378695020e4142075c3f30866204440990af0f7a1b0c0948db50371001e0ca8b83166a2ff44e58ac50386001a019c06526e6000c17582e7025a04e420d83ef0a7200cc5c18b3517fa0e64a29403385d60b9c031800300ca4dcc096841b040a4aac23185e12732038c09c82270a720b0407593e503c6175c22d8787106a06fc0bd8385045a0fec5c58033167903ae2e4853902720fbc28e8131070a10bc4088813107e1ef4a658a63152e03c40754131837e06f408e8153008e055c7428add026229c2160c2eb0d29081609685e127321a5409c82272a76116c3c38835040a06fa116cacf152e0d34a7f8ac4844f32045b98b2900662aea032c2e704ea000c11388ff00c9079632a845282cb14b406d8dc505c2044c2c2938a80a7102c06d81db02261614029400385ce0bac03180030b1a1a549b981e5045a0b046308c7316da162463b8beb16460594621854f058e0ebc09c42c18b1a1a542c4812d004e02c45c382c7075e0b02163d475237e4aac9698846845b000c2c6858905d60b9c9ac800f048208b4160c0b10c46315c6008b87059a4d3a116c7350d2a31845b68beb188614448ba822d20110a8e73c8fbd090e3e8a149c52d01b634c408985850645097e3f3825f090e11e4759425f9d56120481e40278162320a001c2eb05ce0174013858b0efe000c34a801b2795009e13a805d00c60bac173877f05460a4c00d86df1daa009c1d782f72066097c129909928fe4032013c735004d0a8e02e877f02e61cd400d86df004f009c8514065878601941e9429386f21a4c1c4427f97d62c8c63b8dd3188504be0718ab717d62c8c63b81c10ba204ba131c66d24bd07e60fc81128467102c35b8292842f468c66a420582f60ed2031c2a3022209fc2eb93e505c608140968062840b09fc165809f012a081410b81b1058d085e10282a304fe175c160840b02220414085809f012a023417582e706ce0c542d585b10d8a1fec4d5830b2a2e05b419a842b060d08161518105021604440da8205062a1b12031c2a304fe175c175809f0d2a0444082810b05c6023410b8063076a06d41b383150b561b143fd82fd0565085e04f93e504c606c411982168583044416091a2812714440024063812a027c13f840b00a60a8c08885d727ca0b2c171806280a74e2c22d91cd00a5018e131840b0222041408582eb05ce076c03186fb08a60d6c42186950125098e5588c5d18be153c609409396da04e4188917507423cf2031c69506fa1d740318be116c6317c0498c1280c7) (ReplayFast.packedGroup 6 0x178c1b382e70062033c175800300ea000401b93310d2a089c03c941907760ea42464037806e0b9c01880cf03920bac001937300ea000401f84bb0216041404c804b03ea229c15882b907ae0f74213803d03c201b201fc5e306ce0b9c01880cf03920bac001937300ea12d401f81f5114e044c1eb83d907ba109c06982b7007a0eec418806c807f178c1b384b50c1e0b9c175800326e601d4080806b03da50a402582b105720af401f83bd077647fc6a18d1c8097000494b837c807f20c401f839f0702538a01fc4032886451c0c740378bc60d9c0e4803100024dcc00182eb05ce15bc39a817d084e169c1b68371114e0bc418381050cda013401b84bb0206053a01bd3310d2a0712018c001006216b401f80e3006e0b9c36f804b1f82135c26c8fd7057e3baa025c03105ce1b7c2fa8fc8807f14b417f403780620b9c36f8001209e17dc82c403589b20cb2018c2e70dbe0004175829d1f4e35dc01a80371f2a00c47e08111021214bc7e48e7d1e1a56bc0288fb508fa00fc7c193cf00e20dbc1b99149060e46fc02540319f2a35dc17582e7053a00c473e8487007e3e0c95593cf00e20dbc1b991491f6a0c1c8df80570097461c7bb403f80560a7402a8253010a461c3cf8f7722320adc15c8eeb04d63f5a01bc00105ce1b7c7d3829d006e3f0401f803182160414018403f85ce1b7c1758003000200d401b8fc11af235dc7d38e7d077a0eec91b835f06ca3e0c15291e300aa3ddc1278eea806f1b7c01b403580020b9c36f8fa700ea0a747ab803f006a3e5201fc19b1cfa044408581051f8200c67758f0d0062136405380c70f52208c8a68fd12432232a01ac2e70dbe00d401bcfc90c023f8a01ac2e70dbe3d5c1b38fe305ce1b7c7e080011f4e000c175829d0bfa0eec3bb83bd0816076c1828035009e1a547e88485006e114c15f82b91dd63ddc0b29109204900de7e08485065204847bb8fd7006e0ffa01ac3051f4e0a7401a832902423ddc0b285951fae1f6c23b8827293100d62058d791aee0a747ef84530c820afc15882b91dd60d841ae8f77000a3e0c01a809b1f6a39f4017c49f24590006017805306ce0b9c36f85e1007e014c000807526e6012c7e4806f0c46057c7a8404b8006022a01fc02f00a601d49b9800305d60b9c04381050096085c1de839f007e17840308062807f368c1de880d007e181430681eb08b6093430a808f048902b62d1929081134e2c47c404b8096100c043810b005e014c18a81050d8a085c044833b067244ec17c85048097021c029800305d6085c1dd92f10112012a043c001005e014c03a819105ce0bac0018087042e0eec97880cb0096044c2c291a8810f0ef40c8405380ea4dcc00182eb010e014c25580db029e0ef405640db80a612ac017800126e6000c173812501f24634a038ccf0032036c66a40f981f2014c2558087000201d417582e708860eac1d48ad50d262d1a092c0f90806014c2558587010e00bc000807526e60bac0928443272a0eac04941258806000c173918d280e006408f80ff066e0adc08940f98806014c2558491005e00049b9800305ce03e4024918d0656501c00c80ff0226036c15f846108a646c43bb8d1681f3014c173802f09221b7c68b805305ce000401784ab00060bac1dd80cb0226161407c91a90dbe0c2432a860d05021bec1c28403095212443bb916d061e0b0c924828b28b21a0c38d8dc116a22b543f98b4681f3000c17583bb0196100c017804b05724bc49b684530eee281a065c0db01a60adc8d4804a80c73e347c5850d1e0d014e029803f23b2042c017845b21ca1ddc1914053805e000417380630526014c3bb40ad873e110a043c02f00020bac173912b015a021c2fe806301b6044c2c28cb927164922056c00326e6022c175912b005e000403a82e70b0e12a40c683e9015a036c3408112815b4bc48d48461009618540f583bd26263a12043c2eb225600bc00082e70526018e22d92f50b25012e2018470805f14bc296913b022201d49b9800305d60b9c22c845b05be453c30a8009048a37040f5400180020424296852f114e07d41ec83308003012c04381c900060bac01783bb084e0ef420182f7269613442f181f300020604024833d28320b9c36f83670dea165409284910bfa345a017c04b0002178c03a937300060bac1738087005e0aec08580d30202032c05688a703e24f3c1eb818325ea12a40328e8500d900be043804b0002178c03a937300060bac0318105019600bc2fe85d701f208140f9808b101e1c5207cc5831a3622fc38a402f8bc6072430487770e9a08cc26885bd01f20ac43288fef024211842c388bf001a01242a0839f0dee110c0f6802e81f3102c3a685e30392081422981f30aca0492065c5e306cd018e2f1811300c607c2043c5e305d6002c00c80cb01ea098c0898063a2560d9a025c2e70dbe036c17585e302d634c4000807526e6000c10c877708161b0416183df0116012c20481f72b5e06141dd806307720e0479d8f390a163cfa025d3730002178c6988219000605ac3bb80db0d82102c16183df05d6085408980f523fa01d4173858708ae0604041808700da0192000c5e305d60b9c00082b705720ab415a865900962034306822d23fe468c304808323fa1b7c22f92f109220c243bb87350d060c3a03ac00305d6054406d85d50a5a))))) (q (q (q (ReplayFast.packedGroup 6 0x14c59e8acf2916204440987bd010208645284081a91e3282029c2f700ea0f2c079808114e2055453189f3074a1c2c02984348103020406040f3880e1d342ea852d05ee0ebc0c280f3031e18446d584ff0a021d741ac40c187960bdc50589ff074e441c3ac8a4d0e16014e02990e68103032c1df8781102242bc3e183cb05ee2cd406994bf1b1e4f6c029c1570e361b343c582fb052d00e6031802701c614b403a82e9000231f45b68ab716460ff401c8a3f18e61094a548c770756101c1e582f7026a5234a5885cd00aa1eec0ab87b50e3642bc3e1811900fe0bec029858709f6383201cc0751646108c0e084070e9a175429682f7075e03cc0c793e518e618446d58c770b9a13fc2618530804f109403a82e90002020401c8c7d16da2adc5918423080e1d3417b8d970f7642bc3e181e703d2363c9ce93db02ae039c38d8c770d9a009a01cc00105d201d42128081082e00e486f8ace8073101c3a6841707e20bdc03a82e921be29c40aa8a6301520e9c40887c31b1e4f6c38d86cd299a1c2c0738157004f046401383e50b7600e435486a7009d020626982f7168a2ec45788a85038610542e883f304c2522c1d380c11022204c3858c45261e1ef408a83af080a020210cc3af261d085e0e28f90842b0e946e442078b1204b20ddc1c5170d043636486cb009a05fc8454007800e027c086928c800f001c04f8694800f001c04f81b5245a06be7e38faf03a23e820d4cd930db9064663b813916460d5c6214007836a06a404f80070222178405688ed0375020e2d28082821b001c0da808d012a027c0d481af273216ac044831b2a2e49ac1da408981120642012c1af0bb2077c1e7889f036a043406480ad004901761c29106800f027c02e877f000d08168078f6b06a64292042c477010907e623b8450802f122400b41f78a3e005a0f8c487002d07b6242801680f701ec00b41e58906005a0f1c481002d078623f801683b711f400b41d188f6005a0e6c479002d072e2458016838b1a2400b41bb8b120c020c8c52d05c1063e1d783c0831b073c1a84185875e073202dc13f0821012e02d804a809f013c1874173885201720b5c04f2aa902ee2e680ba82cf1064387414d8012154201dc5d9113e00ec43940f98b0a03e40a6416580020bb20b0c5710ad615dc07584ed199d057e297809f0442051423086e482971a942de413b96ce29a409d8b4c828f44c473381bd280d04f60df819102a104ce00b857b21fe54ea093c0170d1a11b4a9d41258b6e16cc9058573070502966008d8917d5005636f80cf0a224232006c00d002a0292081ca970d26298a01ac03501d503fe34a809881f3006400a80fe81d7078c260801681b7005c34a81e281a731cc6c48c9881970eac1d48b6c811f005c047887f1b6d031e2e884f503a1031687d81e508b9029e232801680ff01fc00b401b897e006c00b40998976071400b407daa76005a016c44b002f005c630402785ae43b200bc063014e14b403e84c5004e17840628b29013205442c48c810b92119c3dd8811002e209455d93f7005902660628b2900c6029c296807d0132029c20b8c810c3a33fc55d40c5804e018c990941926621b7c62380c514860e447ca83b72806052c1f98aba818b10740314099990e02640008bb4814f105c03180a7190e175c0638a430752362464180cb15764dcc9f79103176a04a406483f1190210c440888150f861edc0cf8157018a2ca4445813d1b1e311c016871b059e059c10e40cb814e321c0638a43082e187464040c780c6175c9f28026814f029c01380b580c617842c48366814f105c52183a921ba320204dccff0eed005e26987730a861b0c00b8c4702a204a41c281ba81331054398408f81d6023c7a2848b1e8d023e24484871e95021e8988013002a2272041c5ad0c0d01e6969956a80eb4c84031405780ae04e2033c0b507d5018e21b83c300c6159c128406384ea019c03a8317028e018a03ac3c3086e0bdc0338083078e105403c8075297e363c0ab871b257e0f346c68d9c810705cc031c063071901d621b88b50f8601d203cc4370f9242bc03acd8d29ee100c1c5406d874604e2033c063071a0ebc13a406380ba0f9c1e1831f00c60f1c20a90dd04ad018ea0c816107a5009604682b280373fe400d80251d61018630c95a480af1c1499640559b1e531c45a4053846e2612027c5d700b901360718b450d5e2e2a025c667247900fe09c8133039500f622c8fef0d3900de815901909ba3bc201ac68f0ce61a52018ca1f0d2627fa012c47f1d81006e24584a680030b9c000805d00361b7c3bd8fe2800714e41f9842d1022204c85787bd291e2cd48af8bfc80030bac0008695004a000c17380750062033c03784170c1e00f45a54001804a000c17382eb00ea000401880cf00de105c01a8b4b006e4cc4307803d8c46351c8578811272100de07186891f7a3e8c15184d902163b9a01ac0250002087a012c2e705d601d400080310222043c296852f0d2a4cc442392ab01c62d2c6e0807f057239c472884df1cf5000e17382eb000601d401880350222042429788a726621a54067842707760ea401240358bc60b9c175800300ea000401880cf006e07c40f98101020a109c02583bb01060ea415c8edf1f123e347378f7d006a3dba01bc2e70062178c1b380370ada188c23a8066806f) (ReplayFast.packedGroup 6 0x35c88186c901ba024a00fcc771646310c5f5801f027101be0a88031006601ba06ec6df0fc6043c008800102fa06641a588e52382070c272838703fe12cc1778623178a204440382a11de501be17480630dbe004421587e30db617fc2fc810f013a06f409e811d032601c4009815700021cd43bb9103008e04b4a98840700ea1da4134832102ce052c0378b1702fe39141a48db080eb0f8c9a481270ca60a22023c735002900ce0a88031013a0ba40318011000217842c481bd027a05e401981750302175c9f29363085614bc0c5816f02f21e1c03a857b012616dc1f181212692092414480472a0a07a406e82990591062e89092c7225e0a2430a83e3008e50040b582288303054401882e9013a00cc0318589037a04f400086c90eee182c297878701264b1c0c08ed083073b0c0c0d04d002e41fa049c787012505d60b7817902ea018a019c0630b1206f40b78179006605d62ec849702e900ce0318589037a055c01985d702f900ce0318589037a055c008800127ca043c36f818100662faa0c0c7e302ae059c037817f07262c5a0bfcd951de5059e122816682fb00440008199069605a6122841502cf4d0c219406780ce16f2049cec3209a076c8334087827e227a02dc3d121f20b92018c15100b6021c018402f805e02ea043c111013e1a540468001251a024c05d888d08e6093430a93088063016c0318151002200c42c680f50d2a021c0f3411594d22da45b28b6716821f145a640fd8c4218541f18202810f018c0a880310b1a1a5436d805b0002223407e85f50c0217ec898846d0012188430a861f07c6089410180871d0a01346b840fd80c60544018858d00b61b1c0a8806300b600c42c680fd111a1a540318001226232cc236801302261854072822501ae0d1c742820902fe3f9a07ec15100b600c4031858d0db600042fb85fd01f904368298ecf03e241d207ed131196611b400981130c42187c07281c7010d03d622d878702d1034e069903f03c63ab2069c1f1044100c60a881bd00b6004409e811d032601c403980d30e6a00c2069c0630002176406b81dd01a61a5400d8e85021e440c08640d380c614bc25c80a58c9e46e2018c063037a004409e811d032601c4039806b0002046c089852f0d2a51d434a813d000200c4052818b066607ba018c0310279029634a80fd01622e1a02dc06302a2162405a852f022206f42c4813d0bc21e1c03a858900b501d634b85750af204ca02dc695045900c666781ee8023016c06981510022038c2e880a5283201d43f181c1000200c45d88beb18e6310c1fe80c3051a04d40eb81670f75034e052827300c500c63c48030814b018c37c8427114e039c02d935902a2004403a8001014a18ec08a40c99cce0262036c3a50101016e03185e3273203242c4800f00da004402d83fd00ea1f8c069843310261ef4a4785dd17f9034e03a817d00c6178c29680c90dbe4e642c4800f00da004402d83fd039e070462180cf17d631cc0c6828d0b9a04d431d816701ce1eec43e40c98df201b603185e32732281c29680112832109c9ac80c9114e003c059810101ea06042ca845701a6447c3bb85b90ebe47fc0e4806d047d05f603a8164819305f4064405b8002018c00881cf1762091403a8b8f0bc6527445e8799114a150c1c98a1121862e9a018c61d178100460008031150a004402d40c98bc609449cc40a9838a02a41d3874880630044031807500b62a5c55b842107e20554a0c841d069a00c41cb842f10224cfc3cd405b849e018c0c7925b0ab61ddca0e910327de032402d81830b2909469ac85948023018c297860f02aa156c3bb8011084e1be2127c06324be1dac080857c83e70cac0b5417d8bc6109c45381f302fa1b9a0e4c0630bc6072421385a7114e1e940f941f59d3e406c0f19014831b018c2f18105050609e404b925f03ea42d41eb842722ca0cd40c6848f1e7d06660008bb10332038a122c3f307e22a12120c21d1ce9075683890612ada3d8a060c0c11d9107460168fa480d301a403181d10bfe3f3a0e8c0690a52018a034c0630bfa17ec0ea81d11f8a09040f68069226e3f52120cfc503e23a0a0eac0630bfa17ec2ea8fab1f8a453c9468fd503963a0a0e8cfc5039a3ee205dc0bb03a23e8c0e68fb083a307b40f08f9c81df0ebc17b81b70f4602741e6871281773eb47cf81d11f7900c60a8806313e64fc451f852d0baa1ddc05893bb1499003e0078a3f00ea287c0008910801f0004508800f03aa0d044ff82450aaa23540a8803127e227cc1208811102642bc3de94bf297203bc05d8a48848328fc20a80a929ce23aa007c1d513fe00c45288a3f048228fc20a8a4929c204e42c8800f1415075651a89ff147e05443b9856703aa27ca122ca4d016228fa120c06314a227cc06b81390f66292211bc02d1ce108ce78d801703b63c7c89b8f1c845b00147c787411f8d089e824906303b63afa10ecfbd002e3e7a0f3c1e70439088675b81cd1d79087e39b90fe843b39c473c81d11ce508660e28e7883d30c740a941e783ce3e8c0ed8fb083cf079400b8f9c831f018c2ec85e3021e042467a41859f2a39f40cd8f56823355940894115976234e45e240c19d76137472b408180fe1ed201cc02705d2018c00080e300722f2c5d88a8507e6014a01cc02701c6018c17b842500ea0ba4000803907e2)) (q (ReplayFast.packedGroup 6 0x1c06b82f700861634a98805100b20264138827b269202bc3bb840702d60cd493681a706fd0166031860100a20ec42c69531013a02ba028c0630b1a027401883b1111a002c2378db906fd002e000800a80870014003806301ae0544031809d0062010c17486df1f9202c4311404380c602741d8885d2782024417b80310086027403193c10a5e46e4a0a840725e23fca021c787028e014403e40318b12028a012c1a70942227a003c151000a0ec404e80630002001c02c858d0b12081c32e8031004a18043bb80990086223414440258062018c0a8800500b2001c103858d0cba162404e82e900020d540fe805d004a3b4400b9054804b00040a88005000e018c02c8589040e0d540e780110049017636f9099212e0174472403180c605440028059000e081c0e7858d0cba16241d8809d00220004138934900621ddcabe802500e90176abd862280b3001c1d8809d00c6024442e80a3027a04b424b8325028a3a4401083d12372042405b87770105001e1d8809d000e024442e80a300b2018c297860b013a04f43bb8497105e505202cc09d0762001c09e80a30dda01643c38e6700f90166003809d0762028c42e8091013a04f4028c87f013a0ba400880012692024c0cc8497025d00c60288671282e00c2028c68d21820184018c453079e432a003c01100c616342c48b23000e108c018805102721c1c639405198ee1c8c9ba933b0e8900c63a180e318e631dc9ba85350b9200b48c1400780222c8c2118c7718e604e438393d2800b0544018800700a20014031858900c9001603185890b1a0e14000812d07661cd420b805900ba0014299405d950a29b41b580a8800b06a400240598002091402e405182a200c400381b3036a018c2c6801101ae227c9f783b5021e1b2c14281fd00a201641069075212a072c7674059800e0544031858d0b1200c40d993ef01ae06d444f810f0cba034c2ec81df07da073c1c28001082a10bc40990b301c603842358ca680a3001c0a880630b1a162401881b327de035c0da889f021e197406981cf00220004012c34b01c603841868bc4800f00c403181510002001c06b802500a214bc087889f220604a43c386c9076a0a140c18071033101460a880630062001c06b83b500c6182c012828501d600f63278776800f001c01e804b91ba018a01ec063000e00c40a880590bae4f94088810f021200f412582e9050a09dc13686df00a2012c7fd8f211d8a3bfc17a879f22720f141089088809739dc7858f7f00961f943d082f51dc901460358e77002e413c78d8ef700a24012035ce771e3e3bf4840900700a3012c8c482f4807b018c02c85d700620ed434a8407007a06bc02c8151000e018c01883b50bae05949f28109021e0444000805103720cac0b583e30e661a5446c4051a42e05441da8407007a0b1434a8179225e196c1f1816b03060ca473b8ee50cd608cc17a80510f3e1e7489c86e1042208c47b64007800e01663bb8fce806741fc73d81e51f65001e0a88031006601640318011000e0ed420382db0189001e0008151006200cc003811100b201ac34a81e680d7399c23681b907c607cc1da4059876604b41748046800f0004003809d050a006c005d13119660462003c011000e002c22d80da806700c40318151000214bc04f803300d618540378059097101be035861500c614bc04f80010c96016400d406b8022018c297809f00161184339868f01d5002e00580090fde06e448383b4806700c41c28151076604b4019405f8c2a01668939233023100ce00881908063018c0a88011000200c404e803300be14bc2c690a7037a016408e87ef0972006c0c9864b002601ac0af87f480bf00cc037805e81a71b2c00086c90332206c086407189ca015c0b8813880b300440de813d00e60162037d353087d019e07e846c80bf00cc0a88031013a0ba40318011000201bc07a807101a6175c02f80fd00ce1cd436f8511019e41ac82b81db1da5019e09681732182079a02fc0630bae004404e80f50db60ba400086010bee026421587352692017c6b88fdb0a2204b4203816b0e1a430430f80dd036e0504190825b0a82019c14d40dd8022000408d405f80c6180400880f501ba0004008805f025206dc08dc11b2452044a06ec7350fc62c8c28881c3044e038c26a84db18ee14c4639405f8002091439a94a3000a204c1b587bd03a61b0c2e6805e81a700440a880330062027407a8777015f3a0c7d581db1f7101d6768906903b64152038c15100c600cc018806f05d2035c038810f0c02227c88181a70d961cd403a82710e7901d636f87350d96000436481090f7e1394472820510360e1c7cd407182a2018c0198031013a004407a8099043e035c03893ef0eee43f441e805701a501c60a8806f000200c404e8011006603d404c934904e2069c09f807100ea040403b844680eb018c018877705d21b7c3f18e9107da33c427291ab033101c624b884500ed01be0198151006202741748063002200040de813d023a064c009806f04aa55940ec86db038e035c2158071060602bc11a40718dbe0004364809309ca0664472838703fe188c0fa406f80de018c0a88031013a06f40198011027a04740c9807102ae0ba400080dd024254c403a8093223a05f2090c12d008d0376087815100620274031813d037a055c01982e90002) (ReplayFast.packedGroup 6 0x3c0058063000a175429693e5000e04b400884170012055459c8c990ee64aa401c8c568013018c00780050baa14b49f2801118021a4c59c400780c6001c007858d000a4fc43bb80088017018c003800f0b1a00142ea852d27ca004463b8b2318e61c8c9ce8535116e442c053855c801314b406f80d90645001e0078063000a001c06b800905d2018c29680150026033400f800b0baa4f9400091b901e605ac37d888f02ae05a400c8073120e06fc1c280d518ed006600d868518ee2db46218c73072a2252004c0630a5a004c0668101003e002c2ea93e50002059436f842327820ecc0048907037a02440ab873502ce033c2888f2520f2143483540158026018c296860b003e002c2ea93e500023fb4075959323ba191c8dc8035080e0ba41d98337084606f417b815702ce011a009c0630a5a007c2ea93e51b8a044c00a80b302ca0ecc00981bd05ee0594031852d0c164e642d885af0002006200fc0630a5a0c542ea810b013e025413e4019a3724774203833707d609ec1ba81ee802b018c2968dc5022602cc9cc85b10b5e17549f2801101ee03ec16e890703720d0c20391b88027004417483b3245206f2005c01100c614b42ea93e501a200445914009a7820ecc9cd8906800f018c00285d50a5a4f94003809f029a00240b2800b1686036409f88c10d15002e0b2800700c614b418a91b90016004c22a86bb24f1002e04f80630baa14b49f2814d273216c42d7860b0d1637143af800a8027018c2ea852d000e059404f93e5029a040400981bd03720ed49db80150036448c93d912710c243b200ad20523d645e48764013868a0ed414f81be80170b4c16e88c107d6219c09181b88013018c00285d50a5a4f94005812d0011002e031852d02c6182a004c2e900c600142ea852d27ca004400486ed04fd00261748063000a17542968001062a001c04f93e5029a3034004801b224611d414483b100290026142829f214d001e031852d0baa4f9412c812d000e49a400482e9050a06f40ab800b068a011a005c063019e14b400880010226039c005946b2ae5002e57a822f15c9002634a800780c6001c08580950111001e03185d50a5a4f9412c812d0036476c7338cb3037a001c0b280310769001e00d8e67037a004417483b1003d0016000806302a2001400380430016004c01080190a5e04440848165005e04b400480450066476c018403380fa43ec019404582ca018c0cc8045111a01f422e865500c22362022c425006201f422e805b018900c69a9925d1cce43b2004c009226201f46cf8835009204f41b48e8916d900be0bd81b9005e0024024807d23b644bc927872f21d900be0bd81b9084a1e1c03e91db02a64edc17e8739225d00660108013000200bc08580eb008a039400c803102f64dfa018c02f0026008408580eb008a006c075800100a100be0b28021005e044c04f808d251a02d489881ae805f008400980630002041416c80eb003600bc0dc88350f0e1184307805e805f000401080eb1b3e004c0bd812d1d120452010c06300421a543078013000204b4071813902aa31cc63b87c5176100867ae80628027004c0109103004b018c7ae91b880430084031810f020212840dc84471e0a05941ed91b88027008403180130a5e0294075401380c617640e3865d01d601f4087810923b63a440b283cf079a0f441ea82e5249e497400985e1024a1a82010c063020a042c0888095011a3a44043831500420f4405b400b8086001c002806302a200042c685890016044408786010bf6059434a8025005e07748818e91113e1b241e781b3006201d408b804c805f0544003804300160094031858d0d2a17ec30081110b120004017806703cd00be00086cb0d920172012c0630b1a17ec300865d1fde511412e805c8017018c0a8858d0086001c002800b004a013c01784591fde1954942805c805f0544003800b00c61624017858d0192018c2c68694809f018c2c48025025a06b40d38177005e16340008695009e0264047888d2ab604ec30a82231d09013e01780630b1a116497a8fef0caa044c02780630bfa16243b48061079e0f340b282d906f5013e031858d08b219547f7805c801705440028007008600bc031858d0016013c2fe86950132197422c92f51fde1954089805900bb018c2c4833f025a06647ec405980c616243b4806102ca0b6443a404f82a200140038043001600bc031858d01fe018c2c4858d0022116c32e845925ea3fbc09686550226161416c806110ea1d8c19f81992141002e031800b0bb216342c4888d009e06cc0ef935310e9013e031858d0b1222349a9837e8017018c2c68589001600be03185890b1a4a3434a802e8087001c002806302a2000417b83af0086044404f808d009e16240d581b1251a03bc01886950175013e0468111021604140318001015a0c5402787fb120e090a027c3af05ee02dc1a783d907a251b40d294928087054400283af00c6035c0038043037a04f40ab817b02ee016402e91231136241c0a480010036340433a84cf009e05f4049882928290176031852f2a62399c34a807c80b30ebc0de8177027a241c0a4816d02f6059421288c1052a451c45982e480a3017c230404382a200141d78063000e16342c4953105ee1a540b281e70063109444693df2365001e002806302a2000404e83b10062))) (q (q (ReplayFast.packedGroup 6 0x3401080090216018c297801880130034031852f0012006c010802527e2124c32780348043007400fc00f0006001c002878115950076001800718ed006e1748285001e000c00386df0c46408a006c003000e3262004c0630a5e182c031852f00120004075824b1b56006c00191231d110026031852f01d6000c0038005001e003400480d900790036031800d0033440c8dc400d801e000c003800500130024174800c802b000c0038005193237240aa400d8006001c63b8003000e00140088001077e0e3c4088781215e2fe48af8b3480132da4536878116fd000e002800d000600240ca814f007e3cba006c00900c617842ec85230136181a001c00900c617840018523021e2282001c04b001e00240028011000200341748003019e009a006c0050022003c0008695003e00540e28fc68013001400880630b0e00242968111021e18042fd800f001a0064450801d05d200545b6401d800a004400780e30002018c00184c5008200ea00cc0630b0e0024088800d001e04242968005032a0044000801905d200740a7803f00063c0459180f117d500760318009001e14b40718601021e044428e85870002197488186c90d96015c00e92fd1dae184c00b909a803b17b47ec4019801e038c002819500c607ac5c183bd0cba00b47c4400d800a092c34a807f04310026007800d00c6161c002819500220004010801d004600640b2801f0776005412282f7084a00240368a63082a014c021400980c6161c0e2800500fe00440008b351782509420a8817102a1fa43db8265001208ac0ab83830e3602a200cc023001a008400e80050022000417483ad00062c8c5d88c73156e0064621402780062c8c5d88b7717d5000e0018a8514c603b454b4023800a0044031800d004200742c3802705d2008a013c0050022000434a801f042e0052011c6df0206008c7ca402180c6008400685e10baa058c304402180c6161c0028195029e00fc0108f290f1e0a0c01b40238006033a010c005032a0ef4794400d801e018c2c38005032a0004018802301c61b243a980210506003492583bb004e0592010c0630b0e00040119349004209040178e7103da39e2011c0310042038c01180330072018c2f085d90eee182201cc0630b0e1b6c0e38005032a0044881941d27de2114206952d0d720ddc43481290f220edc3c78139282e047c123809902c20e0c207824100720fbc3dc802f839600ba01ccb2318e600b431c884910961f0c44b93db065e072c2878e588067008c0718021006200cc0318039050a161c0fb824080731d4c002819507760ef401c816480874aa46e48ace807700140008bb118e62adc0cc802d018604d406340338042038c0318587002200040c480b900660ba401d8c730332074201dc2450a7210b440987bd2166238c54293c3159d00ce07180210046062405c80630b0e00140008033077e204c3de90b311c62a149e18a73158e01fc11b403380c6161c0028001003d008e071802102160622010c0e300c6161c22c8fef00664b4c3c383050cba1854319845b00464bd4946914f000a000401d80211ee6010c03f807b032e084c3e991391106011c1078efb008a41ca023c1d5008a3b742b68ef8808b07ec1538a85017a04ac3484043a51a39d2010c0630b0e001401081cb03c2010c2b68e5109ba04c2021ce5509ba3ad2010c0630b0e001401080c08077018c2c380379e5a3cc40e58e5a8067018c2c3865d08b219543c392d3251a453c0028139007e00cc79881cb1cfd00ce01f87871e5900c60318587000a00c48a7928d0f0e3fbc97a80e3006e00ec74c8d6503ca00ca01dc1cb1ca6137474e403180c6161c0188f8d1f1207b40e68f9124323e2a018c0630b0e39bc0188f8c806715b4809403183e23e22010cfbd020e078c2b68fb0801b00140ca80630216003401d4015970629c400a8adc803f2ec45b68c73156e032c1fe808080330ff41544015882a3722007c005074604e400283a9000e31dc00283970752310c03185e1001e00141c2819505ee00541e68019021604440508279050e025c13788a106ce0cd4ab5916506fe15ac05d4019801e00541e682f700c60ba400283a9070a00642c38079003e180436f80cf030a56bc057401f85d21b7c0318587002a0f3417b838500f20ba400283a9032a00440678185030e56bc009809904f60cd48b280f90c4d006600782e9000a0ea436f80cf1f91005617b8005070a065403180150e02451c0c385750ade1cbc2bc8013003e1ddc01080191d8e00c429791c3015d00c62f08603011612e4034402192a6018a00fc56f00c617842eb801f0222181200fc4070af215bc2ba8005032a018c00c827b2a5e0cd487f808b0a5e12e200cc5e10512006c10d852f0a5a44ec099401585ee0ba400283a9070a08ec1378267047209c400a8c7d080e0cdc17986df000a0ea40318013002a31f41c282f7080e0cdc19a8019003e00847e386010b0e55ac017cfa303e20872010c0cf1d95007e17b8385066a04a400283a9002200043a08b2317622adc63983fd0b9a015200cc74d223a1ad434f8ccf04b616a471b8cdd1bea161c00b4015800a0ea43a987770dbe033c84c8ed50e82066c851908f0ade3da2009c5d90285003e065800480170ea40024009875601fc0d040078022001c0588b22800f52a4002c00b0162) (ReplayFast.packedGroup 3 0x4dc004839b082a0f8440a87b7033e056c0ac81a31026212c3fe8817002a0fc40018007032a165438386390b6a0c64015864507920804042879f223219fc0fc84c9017e02ac0748c00802b000c00380011789003e007801d0006001c0028011002a0ba400b8b3515b20e943c04017802a0ba4007801d0006001c0028415170e085464c4015803a004400180070cf6002c00a400f800e000c5654009801e007c004801b003a3e3c00180070032000c003801105d20a14141867b1f8e39dc9548017194e10ec7d0401f8006001c63b801f0037001c0018c6f00222cd40008bbd0012003c0768bf905d200660dd819c8013)) (q (ReplayFast.packedGroup 2 0x12746e040158006001c000800b178a0ba4001800707e2509440890af0cf1003609c8015001a10540028063001e17640048003032a000409b839b07c2204c40a87eb0ffa212c3db819f0346056c00b81dd0b2a0ef42978f8d1ede00a410580850f3e18e42da91190fbe0f2449f82aa802f0ba41258005001a) (q (ReplayFast.packedGroup 1 0x3c00688a10216040400985d923ae00140048003000e0654000859500162f140b2812907e2509440a87b7033e055c0ae8b8718ae08f46b08077064e) (ReplayFast.packedGroup 0 0xe000c63b8011000e000c59c801500c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30038 : (runProg 6 (evenMask 217) (s30038,get4 s30038 0) p30038).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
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
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h39 h44 h56 h60 h63 h64 h72 h80 h88 h96 h103 h106 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s30038 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,Z7582,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4938,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1510 29),(R (R Z5573 u56 56) u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2478,Z6584,Z2478,Z2478⟩⟩,⟨⟨(R Z162 u8 8),Z3793,(R Z7819 u44 44),(R Z162 u8 8)⟩,⟨Z1031,Z5096,Z1031,Z1031⟩,⟨Z1825,(R (R (R Z5770 u56 56) u106 106) u120 120),Z1825,Z1825⟩,⟨(R u113 Z2617 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z4171,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R u93 Z1299 93),Z5235,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1973,Z6114,Z1973,Z1973⟩,⟨Z2953,(R (R Z7038 u16 16) u80 80),Z2953,Z2953⟩⟩,⟨⟨Z555,Z4463,Z555,Z555⟩,⟨Z1411,(R Z5398 u106 106),Z1411,Z1411⟩,⟨Z2239,(R (R Z6344 u16 16) u80 80),Z2239,Z2239⟩,⟨Z3317,(R (R Z7417 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,(R Z7712 u44 44),(R u65 Z34 65)⟩,⟨Z930,Z4977,Z930,Z930⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5613 u56 56) u120 120),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2512 113),(R Z6636 u44 44),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u72 Z186 72),Z3868,(R Z7847 u64 64),(R u72 Z186 72)⟩,⟨Z1105,Z5121,Z1105,Z1105⟩,⟨Z1854,(R (R (R Z5848 u56 56) u106 106) u120 120),Z1854,Z1854⟩,⟨(R u113 Z2719 113),Z6836,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4231,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1343,(R Z5263 u96 96),Z1343,Z1343⟩,⟨(R u39 Z2032 39),(R Z6168 u64 64),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z7154 u44 44),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R (R Z4538 u56 56) u96 96) u120 120),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u60 Z1428 60),Z5445,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2313 109),Z6416,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3357,(R (R (R Z7446 u16 16) u44 44) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3684,(R Z7741 u44 44),(R u65 Z66 65)⟩,⟨Z983,(R Z5010 u96 96),Z983,Z983⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5658 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2530 49),(R Z6688 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z265,(R (R Z3959 u56 56) u120 120),Z265,Z265⟩,⟨Z1140,Z5163,Z1140,Z1140⟩,⟨Z1870,Z5988,Z1870,Z1870⟩,⟨Z2780,(R Z6863 u44 44),Z2780,Z2780⟩⟩,⟨⟨Z488,(R Z4326 u96 96),Z488,Z488⟩,⟨Z1360,(R Z5316 u96 96),Z1360,Z1360⟩,⟨(R Z2133 u106 106),Z6244,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u60 Z3061 60),(R Z7247 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4615,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1469 29),(R (R (R Z5490 u56 56) u106 106) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2330 45),Z6500,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3455,(R (R Z7464 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3735,Z7771,(R u1 Z104 1)⟩,⟨(R Z1010 u24 24),Z5068,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R Z1763 u106 106),(R (R (R Z5713 u56 56) u96 96) u120 120),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2579 49),Z6756,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z292,Z4123,Z292,Z292⟩,⟨(R u88 Z1184 88),Z5209,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1945,Z6032,Z1945,Z1945⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R Z6936 u16 16) u80 80),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z522,Z4399,Z522,Z522⟩,⟨Z1390,(R (R Z5359 u56 56) u120 120),Z1390,Z1390⟩,⟨(R (R Z2212 u44 44) u47 47),(R (R Z6314 u16 16) u80 80),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3205,(R Z7352 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4694 u56 56) u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1494 93),(R Z5532 u96 96),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2409 109),Z6540,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3500,(R (R Z7484 u16 16) u80 80),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3591,Z7621,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4947,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1534 93),(R Z5587 u96 96),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2485 u80 80),Z6596,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z166 u8 8),Z3813,(R Z7823 u44 44),(R Z166 u8 8)⟩,⟨Z1039,Z5102,Z1039,Z1039⟩,⟨Z1834,(R Z5796 u106 106),Z1834,Z1834⟩,⟨(R u60 Z2648 60),(R Z6799 u44 44),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z4195,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1316,(R Z5240 u106 106),Z1316,Z1316⟩,⟨(R u39 Z1978 39),Z6132,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2965,(R (R Z7074 u16 16) u80 80),Z2965,Z2965⟩⟩,⟨⟨Z559,(R Z4486 u106 106),Z559,Z559⟩,⟨Z1415,(R (R Z5408 u56 56) u120 120),Z1415,Z1415⟩,⟨Z2275,Z6350,Z2275,Z2275⟩,⟨Z3323,(R (R Z7434 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3641,(R (R Z7717 u44 44) u64 64),(R u1 Z38 1)⟩,⟨Z934,Z4986,Z934,Z934⟩,⟨(R u93 Z1593 93),(R Z5632 u106 106),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2516 113),(R Z6648 u44 44),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3876,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1117 u24 24),(R Z5131 u106 106),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1858,(R (R Z5864 u56 56) u120 120),Z1858,Z1858⟩,⟨Z2734,(R Z6841 u44 44),Z2734,Z2734⟩⟩,⟨⟨Z459,Z4246,Z459,Z459⟩,⟨Z1348,(R (R Z5273 u56 56) u120 120),Z1348,Z1348⟩,⟨Z2067,Z6196,Z2067,Z2067⟩,⟨(R u60 Z3009 60),(R (R Z7191 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z599,(R Z4564 u106 106),Z599,Z599⟩,⟨(R u60 Z1432 60),Z5452,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2317 109),(R Z6424 u44 44),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3375,(R (R Z7451 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3707,Z7746,(R u65 Z70 65)⟩,⟨Z988,(R (R (R Z5038 u56 56) u106 106) u120 120),Z988,Z988⟩,⟨Z1712,(R Z5673 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2550 113),(R Z6700 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u72 Z275 72),Z4065,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1164,Z5178,Z1164,Z1164⟩,⟨(R u45 Z1880 45),Z6000,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2784 u120 120),Z6869,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z499,(R Z4342 u106 106),Z499,Z499⟩,⟨Z1369,Z5335,Z1369,Z1369⟩,⟨Z2156,Z6272,Z2156,Z2156⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z7257,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4655 u106 106),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1477 29),(R (R Z5499 u56 56) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2334 45),(R Z6508 u44 44),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3462,(R (R (R Z7470 u16 16) u44 44) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3741,(R Z7790 u64 64),(R u65 Z118 65)⟩,⟨Z1017,(R Z5077 u96 96),Z1017,Z1017⟩,⟨Z1800,(R Z5720 u96 96),Z1800,Z1800⟩,⟨(R u49 Z2589 49),Z6771,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z314,Z4142,Z314,Z314⟩,⟨(R u88 (R u72 Z1233 72) 88),Z5213,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨Z1951,Z6052,Z1951,Z1951⟩,⟨(R u49 Z2902 49),(R (R Z6941 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z536,Z4415,Z536,Z536⟩,⟨Z1394,(R Z5367 u96 96),Z1394,Z1394⟩,⟨Z2222,(R (R (R Z6321 u16 16) u44 44) u80 80),Z2222,Z2222⟩,⟨Z3209,(R Z7394 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R (R Z4714 u56 56) u120 120),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u93 Z1498 93),(R Z5537 u96 96),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2435,Z6548,Z2435,Z2435⟩,⟨Z3512,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3614,Z7694,(R u65 Z23 65)⟩,⟨Z906,(R (R Z4962 u56 56) u120 120),Z906,Z906⟩,⟨(R u29 Z1554 29),Z5596,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2497 49),Z6606,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z175,Z3847,(R Z7830 u44 44),Z175⟩,⟨(R u93 Z1076 93),(R Z5108 u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1846,(R (R Z5803 u56 56) u120 120),Z1846,Z1846⟩,⟨(R Z2677 u120 120),Z6809,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z4204,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1327,(R Z5247 u96 96),Z1327,Z1327⟩,⟨(R u39 Z1989 39),(R Z6142 u44 44),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R (R Z2993 u106 106) u124 124),(R (R (R Z7081 u16 16) u64 64) u80 80),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨Z563,Z4492,Z563,Z563⟩,⟨Z1419,(R Z5432 u96 96),Z1419,Z1419⟩,⟨(R Z2290 u106 106),(R Z6374 u44 44),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3331,(R (R Z7438 u16 16) u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3651,Z7728,(R u1 Z42 1)⟩,⟨Z959,Z4993,Z959,Z959⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5639 u56 56) u120 120),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),Z6660,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3880,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1125 88),(R Z5138 u96 96),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1862,Z5960,Z1862,Z1862⟩,⟨(R Z2755 u56 56),(R Z6849 u44 44),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z469,Z4280,Z469,Z469⟩,⟨Z1352,Z5283,Z1352,Z1352⟩,⟨(R (R Z2077 u103 103) u120 120),Z6212,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7196 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z606,(R Z4594 u106 106),Z606,Z606⟩,⟨Z1447,(R (R (R Z5460 u56 56) u96 96) u120 120),Z1447,Z1447⟩,⟨(R u109 Z2321 109),Z6434,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3424,(R (R Z7455 u16 16) u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3713,Z7755,(R u1 Z89 1)⟩,⟨Z993,(R (R Z5052 u56 56) u120 120),Z993,Z993⟩,⟨Z1735,(R Z5688 u106 106),Z1735,Z1735⟩,⟨(R u113 Z2554 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u72 Z284 72),(R Z4094 u106 106),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u88 Z1175 88),Z5195,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R Z1920 u103 103),Z6008,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u63 Z2802 63),(R Z6877 u64 64),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R Z509 u106 106),(R (R Z4355 u56 56) u120 120),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1376,Z5343,Z1376,Z1376⟩,⟨(R Z2160 u44 44),(R (R Z6298 u16 16) u80 80),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7300 u16 16) u44 44) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4666 u106 106),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1486 93),Z5515,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2338 45),Z6518,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3467,(R (R Z7475 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3761,(R Z7798 u44 44),(R u65 Z128 65)⟩,⟨(R u88 Z1022 88),(R (R Z5084 u56 56) u120 120),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R Z1814 u103 103),(R (R Z5733 u96 96) u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2603 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u39 Z320 39),(R Z4147 u96 96),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u29 Z1260 29),(R (R Z5218 u56 56) u120 120),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1961,Z6072,Z1961,Z1961⟩,⟨(R u113 Z2927 113),Z6986,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z543,(R Z4442 u106 106),Z543,Z543⟩,⟨Z1402,(R Z5375 u106 106),Z1402,Z1402⟩,⟨Z2229,(R (R Z6330 u16 16) u80 80),Z2229,Z2229⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R Z7402 u16 16) u80 80),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z772 u80 80),Z4912,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1502 29),(R Z5552 u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6564,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3538,(R Z7500 u64 64),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3618,Z7706,(R u65 Z28 65)⟩,⟨Z923,(R Z4968 u96 96),Z923,Z923⟩,⟨(R u29 Z1564 29),(R Z5602 u96 96),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2508 113),Z6620,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u72 Z180 72),Z3860,(R Z7839 u64 64),(R u72 Z180 72)⟩,⟨(R u93 Z1088 93),Z5113,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1850,(R (R (R Z5839 u56 56) u106 106) u120 120),Z1850,Z1850⟩,⟨(R u49 Z2682 49),Z6831,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z415 1),Z4219,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1333,Z5256,Z1333,Z1333⟩,⟨(R (R u39 Z2001 39) u47 47),Z6154,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7094 u64 64),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z568,Z4507,Z568,Z568⟩,⟨Z1424,Z5437,Z1424,Z1424⟩,⟨(R u45 Z2298 45),Z6406,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3339,(R (R Z7442 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3674,Z7733,(R u65 Z62 65)⟩,⟨Z970,(R (R Z5005 u96 96) u106 106),Z970,Z970⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5653 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2525 49),(R Z6672 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z247,Z3884,Z247,Z247⟩,⟨(R u88 Z1134 88),(R Z5146 u96 96),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1866,Z5974,Z1866,Z1866⟩,⟨Z2770,(R Z6856 u44 44),Z2770,Z2770⟩⟩,⟨⟨Z476,Z4315,Z476,Z476⟩,⟨Z1356,(R (R Z5299 u56 56) u120 120),Z1356,Z1356⟩,⟨Z2107,(R Z6232 u64 64),Z2107,Z2107⟩,⟨(R (R Z3050 u124 124) u127 127),Z7239,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4605 u56 56) u120 120),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1463 u124 124),(R (R Z5477 u56 56) u120 120),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2325 109),(R Z6446 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3437,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3719,(R Z7765 u64 64),(R u1 Z99 1)⟩,⟨Z1003,(R Z5062 u96 96),Z1003,Z1003⟩,⟨(R Z1759 u106 106),(R (R Z5698 u56 56) u120 120),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2558 113),Z6738,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z288 72),(R (R Z4107 u56 56) u120 120),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u88 Z1180 88),Z5202,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1937,Z6020,Z1937,Z1937⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6887,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z513,(R Z4377 u96 96),Z513,Z513⟩,⟨Z1384,Z5350,Z1384,Z1384⟩,⟨Z2205,(R (R Z6309 u16 16) u80 80),Z2205,Z2205⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7305 u16 16) u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z714,(R (R Z4680 u56 56) u120 120),Z714,Z714⟩,⟨(R u93 Z1490 93),Z5523,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2359 109),(R Z6532 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3493,(R (R Z7480 u16 16) u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z141,Z3765,Z7813,Z141⟩,⟨(R u88 Z1027 88),Z5090,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1819,(R Z5741 u96 96),Z1819,Z1819⟩,⟨(R u113 Z2613 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u72 Z331 72),Z4166,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u93 Z1286 93),(R Z5228 u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1968,Z6084,Z1968,Z1968⟩,⟨Z2942,Z7001,Z2942,Z2942⟩⟩,⟨⟨Z547,Z4451,Z547,Z547⟩,⟨Z1407,Z5384,Z1407,Z1407⟩,⟨Z2235,(R (R Z6336 u16 16) u80 80),Z2235,Z2235⟩,⟨(R (R (R Z3313 u96 96) u124 124) u127 127),(R (R Z7409 u16 16) u80 80),(R (R (R Z3313 u96 96) u124 124) u127 127),(R (R (R Z3313 u96 96) u124 124) u127 127)⟩⟩,⟨⟨Z830,Z4923,Z830,Z830⟩,⟨(R u29 Z1506 29),(R Z5566 u106 106),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2469,Z6572,Z2469,Z2469⟩,⟨Z3559,(R Z7546 u44 44),Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,(R Z7587 u64 64),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4939,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1531 93),Z5575,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2482,Z6586,Z2482,Z2482⟩⟩,⟨⟨(R Z163 u8 8),Z3794,(R Z7820 u44 44),(R Z163 u8 8)⟩,⟨(R u88 Z1032 88),Z5097,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1828,(R (R Z5775 u56 56) u120 120),Z1828,Z1828⟩,⟨Z2626,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u72 Z383 72),(R (R Z4174 u56 56) u120 120),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1304,(R Z5236 u96 96),Z1304,Z1304⟩,⟨Z1974,Z6120,Z1974,Z1974⟩,⟨(R u60 Z2958 60),(R (R Z7053 u16 16) u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z556,Z4464,Z556,Z556⟩,⟨Z1412,(R (R (R Z5399 u56 56) u106 106) u120 120),Z1412,Z1412⟩,⟨Z2240,(R (R (R Z6345 u16 16) u64 64) u80 80),Z2240,Z2240⟩,⟨Z3318,(R (R Z7419 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z35,Z3635,(R Z7714 u44 44),Z35⟩,⟨Z931,Z4979,Z931,Z931⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5618 u106 106),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2513 113),(R Z6640 u44 44),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z187,Z3873,(R Z7851 u64 64),Z187⟩,⟨Z1112,(R (R Z5123 u56 56) u120 120),Z1112,Z1112⟩,⟨Z1855,(R (R Z5853 u56 56) u120 120),Z1855,Z1855⟩,⟨(R u113 Z2720 113),(R Z6838 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4235,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1344,(R (R (R Z5264 u56 56) u96 96) u120 120),Z1344,Z1344⟩,⟨(R u39 Z2035 39),(R (R Z6174 u16 16) u80 80),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7166 u64 64),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R (R Z4539 u56 56) u96 96) u120 120),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u60 Z1429 60),(R Z5447 u106 106),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2314 109),Z6418,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3359,(R (R Z7447 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3691,Z7742,(R u65 Z67 65)⟩,⟨Z984,(R (R Z5017 u56 56) u120 120),Z984,Z984⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5659 u56 56) u96 96) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2531 49),Z6692,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z267,Z4050,Z267,Z267⟩,⟨Z1146,(R Z5172 u106 106),Z1146,Z1146⟩,⟨Z1871,Z5992,Z1871,Z1871⟩,⟨(R Z2781 u120 120),(R Z6864 u44 44),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z491,(R Z4327 u96 96),Z491,Z491⟩,⟨Z1363,Z5317,Z1363,Z1363⟩,⟨Z2144,Z6252,Z2144,Z2144⟩,⟨(R u60 Z3067 60),Z7248,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4650 u106 106),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1471 29),(R Z5492 u106 106),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2331 45),Z6502,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3456,(R (R Z7466 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3737,Z7774,(R u65 Z115 65)⟩,⟨(R Z1011 u24 24),(R (R Z5069 u56 56) u120 120),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1765,(R Z5715 u96 96),Z1765,Z1765⟩,⟨(R u49 Z2586 49),Z6758,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z293,Z4130,Z293,Z293⟩,⟨Z1193,Z5210,Z1193,Z1193⟩,⟨Z1946,Z6036,Z1946,Z1946⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z6938 u16 16) u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z530,Z4403,Z530,Z530⟩,⟨Z1391,(R Z5363 u96 96),Z1391,Z1391⟩,⟨Z2217,(R (R Z6316 u16 16) u80 80),Z2217,Z2217⟩,⟨Z3206,Z7372,Z3206,Z3206⟩⟩,⟨⟨Z722,(R (R Z4695 u56 56) u120 120),Z722,Z722⟩,⟨(R u93 Z1495 93),(R Z5533 u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2412 109),(R Z6541 u44 44),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3503,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3595,(R Z7622 u64 64),(R u65 Z20 65)⟩,⟨Z894,(R (R Z4948 u56 56) u120 120),Z894,Z894⟩,⟨(R u93 Z1535 93),(R Z5591 u106 106),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2486 u80 80),(R Z6600 u64 64),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R Z167 u8 8),Z3816,(R Z7824 u44 44),(R Z167 u8 8)⟩,⟨Z1042,Z5103,Z1042,Z1042⟩,⟨Z1837,(R Z5797 u106 106),Z1837,Z1837⟩,⟨(R Z2651 u56 56),Z6800,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z4200,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1318,Z5241,Z1318,Z1318⟩,⟨(R u39 Z1983 39),Z6134,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2971,(R (R (R Z7075 u16 16) u44 44) u80 80),Z2971,Z2971⟩⟩,⟨⟨Z560,(R Z4487 u106 106),Z560,Z560⟩,⟨Z1416,(R (R Z5413 u56 56) u120 120),Z1416,Z1416⟩,⟨Z2277,Z6358,Z2277,Z2277⟩,⟨Z3325,(R (R Z7435 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3642,Z7718,(R u1 Z39 1)⟩,⟨Z936,(R (R Z4987 u56 56) u120 120),Z936,Z936⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5633 u106 106),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u113 Z2517 113),(R (R Z6652 u44 44) u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z218,Z3877,Z218,Z218⟩,⟨(R Z1119 u24 24),Z5132,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1859,Z5942,Z1859,Z1859⟩,⟨Z2743,Z6842,Z2743,Z2743⟩⟩,⟨⟨Z460,Z4247,Z460,Z460⟩,⟨Z1349,Z5275,Z1349,Z1349⟩,⟨(R u72 Z2069 72),Z6204,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u63 Z3011 63),(R (R Z7192 u16 16) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z600,Z4568,Z600,Z600⟩,⟨(R u60 Z1433 60),(R Z5455 u96 96),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2318 109),Z6426,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3382,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3708,(R Z7748 u44 44),(R u65 Z71 65)⟩,⟨Z989,(R Z5040 u106 106),Z989,Z989⟩,⟨Z1723,Z5674,Z1723,Z1723⟩,⟨(R u113 Z2551 113),Z6704,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u72 Z276 72),Z4070,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1167,(R (R Z5179 u56 56) u120 120),Z1167,Z1167⟩,⟨(R u109 Z1905 109),(R Z6002 u44 44),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2786 u120 120),Z6870,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z502,(R Z4343 u106 106),Z502,Z502⟩,⟨Z1370,(R (R Z5336 u56 56) u120 120),Z1370,Z1370⟩,⟨(R Z2157 u44 44),Z6284,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z7266,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4657 u56 56) u106 106) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5504 u56 56) u120 120),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2335 45),Z6510,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3463,(R (R (R Z7471 u16 16) u44 44) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3756,Z7792,(R u65 Z125 65)⟩,⟨Z1019,(R Z5081 u106 106),Z1019,Z1019⟩,⟨Z1811,(R (R (R Z5721 u56 56) u96 96) u120 120),Z1811,Z1811⟩,⟨(R u49 Z2590 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u39 Z315 39),Z4143,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u88 (R u72 Z1239 72) 88),(R Z5215 u106 106),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨Z1956,Z6060,Z1956,Z1956⟩,⟨(R u49 Z2907 49),(R (R Z6942 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z539,Z4422,Z539,Z539⟩,⟨Z1395,(R Z5368 u96 96),Z1395,Z1395⟩,⟨Z2223,(R (R (R Z6322 u16 16) u44 44) u80 80),Z2223,Z2223⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R Z7396 u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z750 u47 47),(R (R Z4715 u56 56) u120 120),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u93 Z1499 93),(R (R (R Z5538 u56 56) u96 96) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),Z6552,(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩,⟨Z3528,Z7490,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3615,Z7697,(R u65 Z24 65)⟩,⟨Z907,Z4964,Z907,Z907⟩,⟨(R u29 Z1555 29),(R Z5598 u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2505 49),Z6608,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z176,Z3854,(R (R Z7831 u44 44) u64 64),Z176⟩,⟨(R u93 Z1077 93),Z5109,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1847,Z5805,Z1847,Z1847⟩,⟨(R Z2678 u124 124),(R Z6811 u44 44),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4206,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1328,Z5249,Z1328,Z1328⟩,⟨(R u39 Z1993 39),Z6146,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R Z2994 u124 124),Z7085,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z564,Z4495,Z564,Z564⟩,⟨(R u60 Z1420 60),Z5433,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6378,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3333,(R (R Z7439 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3656,(R Z7729 u64 64),(R u1 Z43 1)⟩,⟨Z960,Z4997,Z960,Z960⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5643 u56 56) u120 120),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2522,Z6664,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z232 65),Z3881,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1131,(R Z5139 u96 96),Z1131,Z1131⟩,⟨Z1863,Z5964,Z1863,Z1863⟩,⟨(R Z2757 u56 56),Z6850,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z471,(R (R Z4298 u56 56) u120 120),Z471,Z471⟩,⟨Z1353,(R Z5293 u106 106),Z1353,Z1353⟩,⟨Z2083,Z6216,Z2083,Z2083⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7197 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z607,(R Z4595 u106 106),Z607,Z607⟩,⟨Z1453,(R Z5462 u96 96),Z1453,Z1453⟩,⟨(R u109 Z2322 109),Z6436,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3427,(R (R Z7456 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3715,Z7760,(R u1 Z90 1)⟩,⟨Z997,Z5058,Z997,Z997⟩,⟨Z1736,(R (R (R Z5689 u56 56) u106 106) u120 120),Z1736,Z1736⟩,⟨(R u113 Z2555 113),Z6720,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u72 Z285 72),Z4103,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u88 Z1177 88),Z5196,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1924,Z6012,Z1924,Z1924⟩,⟨(R u63 (R u39 Z2804 39) 63),Z6879,(R u63 (R u39 Z2804 39) 63),(R u63 (R u39 Z2804 39) 63)⟩⟩,⟨⟨(R Z510 u106 106),Z4362,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1380,(R Z5345 u106 106),Z1380,Z1380⟩,⟨(R Z2162 u44 44),(R (R Z6300 u16 16) u80 80),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3158,(R (R Z7301 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨(R Z694 u16 16),(R Z4667 u106 106),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1487 93),(R (R Z5517 u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2339 45),Z6520,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3488,(R (R Z7477 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3762,Z7803,(R u65 Z129 65)⟩,⟨Z1023,Z5086,Z1023,Z1023⟩,⟨Z1815,(R (R (R (R Z5734 u56 56) u96 96) u106 106) u120 120),Z1815,Z1815⟩,⟨(R u113 Z2604 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4162 u106 106),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u29 Z1273 29),Z5220,(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨Z1962,(R Z6074 u44 44),Z1962,Z1962⟩,⟨(R u113 Z2928 113),Z6988,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z544,(R Z4443 u106 106),Z544,Z544⟩,⟨Z1403,(R (R Z5378 u56 56) u120 120),Z1403,Z1403⟩,⟨Z2230,(R (R Z6332 u16 16) u80 80),Z2230,Z2230⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R (R Z7403 u16 16) u80 80),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4917 u56 56) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1503 29),Z5553,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),(R Z6565 u64 64),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64)⟩,⟨Z3540,Z7516,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3619,Z7708,(R u65 Z29 65)⟩,⟨Z924,Z4970,Z924,Z924⟩,⟨(R u29 Z1565 29),(R Z5603 u96 96),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2509 113),Z6624,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z182,Z3861,(R Z7841 u64 64),Z182⟩,⟨Z1091,Z5115,Z1091,Z1091⟩,⟨Z1851,(R Z5841 u106 106),Z1851,Z1851⟩,⟨(R u113 Z2708 113),Z6833,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4226 u106 106),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1335,(R Z5259 u96 96),Z1335,Z1335⟩,⟨(R (R u39 Z2003 39) u47 47),Z6156,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨Z2999,(R Z7130 u44 44),Z2999,Z2999⟩⟩,⟨⟨Z573,(R Z4519 u96 96),Z573,Z573⟩,⟨Z1425,(R (R Z5439 u56 56) u120 120),Z1425,Z1425⟩,⟨(R u45 Z2301 45),Z6408,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3341,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3675,(R Z7734 u44 44),(R u65 Z63 65)⟩,⟨Z971,(R Z5006 u96 96),Z971,Z971⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5654 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2526 49),Z6676,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z255,Z3885,Z255,Z255⟩,⟨(R u88 Z1135 88),(R (R Z5153 u56 56) u120 120),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1867,Z5978,Z1867,Z1867⟩,⟨Z2777,Z6857,Z2777,Z2777⟩⟩,⟨⟨Z478,Z4318,Z478,Z478⟩,⟨Z1357,(R (R Z5303 u56 56) u120 120),Z1357,Z1357⟩,⟨(R u109 Z2121 109),(R (R Z6233 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3051 u127 127),Z7240,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4607 u56 56) u120 120),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R Z1464 u96 96) u124 124),Z5479,(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,⟨(R u109 Z2326 109),(R Z6448 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3451,(R (R (R Z7461 u16 16) u44 44) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3721,(R Z7767 u64 64),(R u1 Z100 1)⟩,⟨Z1004,Z5064,Z1004,Z1004⟩,⟨(R Z1760 u106 106),(R (R Z5703 u56 56) u120 120),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2575,(R (R Z6749 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u72 Z289 72),Z4114,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u88 Z1181 88),Z5203,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1938,Z6024,Z1938,Z1938⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z6902 u16 16) u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z517,(R Z4378 u96 96),Z517,Z517⟩,⟨Z1385,Z5354,Z1385,Z1385⟩,⟨Z2209,(R (R Z6310 u16 16) u80 80),Z2209,Z2209⟩,⟨(R Z3183 u61 61),(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R Z718 u80 80),Z4686,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1491 93),(R Z5525 u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2363 109),Z6533,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3495,(R (R Z7481 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z150,Z3767,(R Z7816 u64 64),Z150⟩,⟨(R u88 Z1028 88),(R Z5091 u96 96),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1821,(R (R (R Z5743 u56 56) u96 96) u120 120),Z1821,Z1821⟩,⟨(R u113 Z2614 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 Z332 72),Z4167,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1287 93),Z5229,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1969,Z6092,Z1969,Z1969⟩,⟨Z2946,Z7010,Z2946,Z2946⟩⟩,⟨⟨Z548,(R (R Z4454 u56 56) u120 120),Z548,Z548⟩,⟨Z1408,(R (R Z5386 u56 56) u120 120),Z1408,Z1408⟩,⟨Z2236,(R (R Z6338 u16 16) u80 80),Z2236,Z2236⟩,⟨(R (R (R Z3314 u96 96) u120 120) u127 127),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R (R Z3314 u96 96) u120 120) u127 127),(R (R (R Z3314 u96 96) u120 120) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4926 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1507 29),(R Z5567 u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2472,(R Z6576 u44 44),Z2472,Z2472⟩,⟨Z3563,(R Z7548 u44 44),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3578,(R Z7590 u44 44),(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4940,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1532 93),(R (R Z5577 u56 56) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2483 u80 80),Z6588,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R Z164 u8 8),Z3799,(R Z7821 u44 44),(R Z164 u8 8)⟩,⟨(R u88 Z1033 88),(R (R Z5098 u56 56) u120 120),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1830,(R (R Z5779 u56 56) u120 120),Z1830,Z1830⟩,⟨Z2628,Z6793,Z2628,Z2628⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R (R Z4175 u56 56) u120 120),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1307,Z5237,Z1307,Z1307⟩,⟨Z1975,Z6126,Z1975,Z1975⟩,⟨(R u60 Z2959 60),(R (R Z7068 u16 16) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z557,Z4476,Z557,Z557⟩,⟨Z1413,(R Z5401 u106 106),Z1413,Z1413⟩,⟨Z2241,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2241,Z2241⟩,⟨Z3319,(R (R Z7421 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3637,(R Z7715 u44 44),(R u1 Z36 1)⟩,⟨Z932,(R Z4980 u96 96),Z932,Z932⟩,⟨(R u93 Z1590 93),(R (R Z5621 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2514 113),(R Z6642 u44 44),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z191,Z3874,(R Z7852 u64 64),Z191⟩,⟨Z1113,(R Z5127 u96 96),Z1113,Z1113⟩,⟨Z1856,Z5855,Z1856,Z1856⟩,⟨(R u113 Z2726 113),Z6839,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4238 u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1345,(R Z5266 u96 96),Z1345,Z1345⟩,⟨Z2041,Z6184,Z2041,Z2041⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7168,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z593,(R (R (R Z4540 u56 56) u96 96) u120 120),Z593,Z593⟩,⟨Z1430,Z5448,Z1430,Z1430⟩,⟨(R u109 Z2315 109),Z6420,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3366,(R (R Z7448 u16 16) u80 80),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3704,Z7743,(R u65 Z68 65)⟩,⟨Z985,(R (R Z5025 u56 56) u120 120),Z985,Z985⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5663,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2532 49),Z6694,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z269 u8 8),Z4051,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1148,(R (R (R Z5174 u56 56) u106 106) u120 120),Z1148,Z1148⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5996,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2782 u120 120),(R Z6865 u44 44),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z496,Z4334,Z496,Z496⟩,⟨Z1365,(R (R Z5323 u56 56) u120 120),Z1365,Z1365⟩,⟨Z2145,Z6260,Z2145,Z2145⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),Z7249,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4651 u106 106),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1473 29),(R (R Z5495 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2332 45),Z6504,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3458,(R (R (R Z7467 u16 16) u64 64) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3738,(R Z7776 u44 44),(R u65 Z116 65)⟩,⟨(R Z1014 u24 24),Z5073,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u39 Z1770 39),(R (R Z5718 u96 96) u106 106),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2587 49),Z6766,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z298,Z4136,Z298,Z298⟩,⟨Z1200,(R Z5211 u96 96),Z1200,Z1200⟩,⟨Z1948,(R (R Z6042 u16 16) u80 80),Z1948,Z1948⟩,⟨Z2893,(R (R (R Z6939 u16 16) u44 44) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z531,(R (R Z4406 u56 56) u120 120),Z531,Z531⟩,⟨Z1392,(R Z5364 u96 96),Z1392,Z1392⟩,⟨Z2219,(R (R Z6318 u16 16) u80 80),Z2219,Z2219⟩,⟨Z3207,(R Z7381 u44 44),Z3207,Z3207⟩⟩,⟨⟨Z724,(R (R Z4696 u56 56) u120 120),Z724,Z724⟩,⟨(R u93 Z1496 93),(R (R Z5535 u96 96) u106 106),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2421 109),(R Z6542 u44 44),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3505,(R (R Z7486 u16 16) u80 80),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,(R Z7629 u64 64),(R u65 Z21 65)⟩,⟨Z898,Z4954,Z898,Z898⟩,⟨(R u93 Z1536 93),Z5593,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R Z2487 u80 80),(R Z6602 u44 44),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R u72 Z172 72),Z3823,(R Z7828 u44 44),(R u72 Z172 72)⟩,⟨(R u29 Z1044 29),(R Z5104 u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1839 u44 44),(R (R (R Z5798 u56 56) u106 106) u120 120),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6805 u64 64),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u72 Z392 72),Z4202,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1321,(R (R Z5243 u56 56) u120 120),Z1321,Z1321⟩,⟨(R u39 Z1984 39),Z6138,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2979,(R (R Z7078 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨Z561,(R Z4488 u106 106),Z561,Z561⟩,⟨(R u60 Z1417 60),(R Z5420 u96 96),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2286,Z6366,Z2286,Z2286⟩,⟨Z3327,(R (R Z7436 u16 16) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3644,Z7720,(R u1 Z40 1)⟩,⟨Z941,Z4989,Z941,Z941⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R (R Z5634 u56 56) u106 106) u120 120),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2518 113),Z6656,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3878,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1122 88),Z5133,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1860,Z5956,Z1860,Z1860⟩,⟨Z2751,Z6845,Z2751,Z2751⟩⟩,⟨⟨Z465,Z4254,Z465,Z465⟩,⟨Z1350,(R Z5278 u106 106),Z1350,Z1350⟩,⟨(R u72 Z2071 72),(R Z6206 u44 44),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u63 Z3018 63),(R (R Z7194 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z601,(R (R Z4576 u56 56) u120 120),Z601,Z601⟩,⟨Z1441,(R (R Z5457 u96 96) u106 106),Z1441,Z1441⟩,⟨(R u109 Z2319 109),Z6428,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3417,(R (R Z7453 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z87,Z3710,(R Z7749 u44 44),Z87⟩,⟨Z991,(R (R Z5043 u56 56) u120 120),Z991,Z991⟩,⟨Z1729,(R (R Z5676 u56 56) u120 120),Z1729,Z1729⟩,⟨(R u113 Z2552 113),(R Z6708 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u72 Z277 72),Z4074,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R Z1170 u24 24),(R (R Z5183 u56 56) u120 120),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 Z1906 109),(R Z6004 u44 44),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2787,(R Z6873 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R Z507 u106 106),Z4351,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1374,(R Z5341 u96 96),Z1374,Z1374⟩,⟨(R Z2158 u44 44),Z6288,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7277 u44 44) u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4658 u56 56) u106 106) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1484 93),Z5509,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2336 45),Z6512,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3464,(R (R (R Z7472 u16 16) u44 44) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3758,(R Z7796 u64 64),(R u65 Z126 65)⟩,⟨(R u88 Z1020 88),Z5082,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R Z1812 u103 103),(R Z5723 u96 96),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2591 49),(R (R Z6780 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z317,Z4144,Z317,Z317⟩,⟨(R (R (R u88 Z1249 88) u96 96) u120 120),Z5216,(R (R (R u88 Z1249 88) u96 96) u120 120),(R (R (R u88 Z1249 88) u96 96) u120 120)⟩,⟨Z1957,Z6064,Z1957,Z1957⟩,⟨(R u49 Z2908 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z541,Z4432,Z541,Z541⟩,⟨Z1396,(R (R (R Z5369 u56 56) u96 96) u120 120),Z1396,Z1396⟩,⟨Z2224,(R (R Z6326 u16 16) u80 80),Z2224,Z2224⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7398 u16 16) u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z767,Z4907,Z767,Z767⟩,⟨Z1500,(R Z5540 u96 96),Z1500,Z1500⟩,⟨(R (R (R Z2457 u16 16) u44 44) u47 47),Z6556,(R (R (R Z2457 u16 16) u44 44) u47 47),(R (R (R Z2457 u16 16) u44 44) u47 47)⟩,⟨Z3533,(R Z7494 u44 44),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3616,Z7701,(R u65 Z25 65)⟩,⟨Z908,Z4966,Z908,Z908⟩,⟨(R u29 Z1556 29),(R Z5599 u96 96),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2506 113),Z6612,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u72 Z178 72),Z3858,Z7834,(R u72 Z178 72)⟩,⟨(R u93 Z1082 93),Z5110,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1848,(R (R Z5807 u56 56) u120 120),Z1848,Z1848⟩,⟨(R (R Z2679 u120 120) u124 124),Z6812,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4208,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1329,(R Z5251 u106 106),Z1329,Z1329⟩,⟨(R u39 Z1996 39),Z6148,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R Z2995 u106 106) u124 124),(R Z7088 u44 44),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨Z565,(R (R Z4498 u56 56) u120 120),Z565,Z565⟩,⟨(R u60 Z1422 60),Z5434,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6386,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3335,(R (R Z7440 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3671,(R Z7731 u64 64),(R u1 Z44 1)⟩,⟨Z962,(R (R Z4998 u56 56) u120 120),Z962,Z962⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5645,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2523 49),Z6668,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3882,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1132 88),(R (R Z5141 u96 96) u106 106),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1864,Z5968,Z1864,Z1864⟩,⟨Z2768,Z6851,Z2768,Z2768⟩⟩,⟨⟨Z472,(R (R Z4300 u56 56) u120 120),Z472,Z472⟩,⟨Z1354,(R (R (R Z5294 u56 56) u106 106) u120 120),Z1354,Z1354⟩,⟨(R u45 Z2084 45),Z6220,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7200 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z611,(R Z4596 u106 106),Z611,Z611⟩,⟨(R (R Z1461 u96 96) u124 124),(R (R Z5469 u56 56) u120 120),(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨(R u109 Z2323 109),Z6440,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3433,(R (R Z7457 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3716,(R Z7762 u64 64),(R u1 Z91 1)⟩,⟨Z998,Z5059,Z998,Z998⟩,⟨Z1750,Z5693,Z1750,Z1750⟩,⟨(R u113 Z2556 113),Z6722,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z4105 u56 56) u120 120),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u88 Z1178 88),(R Z5197 u96 96),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1927,Z6014,Z1927,Z1927⟩,⟨(R u63 Z2805 63),(R Z6880 u64 64),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R Z511 u106 106),Z4372,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1382,Z5347,Z1382,Z1382⟩,⟨Z2189,(R (R Z6306 u16 16) u80 80),Z2189,Z2189⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7302 u16 16) u80 80),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4668 u106 106),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1488 93),Z5519,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2357 109),Z6524,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3489,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,Z7809,(R u65 Z130 65)⟩,⟨Z1024,Z5088,Z1024,Z1024⟩,⟨(R Z1817 u103 103),(R (R Z5736 u96 96) u106 106),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2605 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z328 72),(R Z4163 u106 106),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1278,(R Z5224 u96 96),Z1278,Z1278⟩,⟨Z1963,(R Z6076 u44 44),Z1963,Z1963⟩,⟨(R u113 Z2933 113),Z6989,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z545,(R Z4444 u106 106),Z545,Z545⟩,⟨Z1405,Z5380,Z1405,Z1405⟩,⟨Z2231,(R (R Z6333 u16 16) u80 80),Z2231,Z2231⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R Z7405 u16 16) u80 80),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R Z774 u80 80),Z4921,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1504 29),(R (R Z5555 u56 56) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2466,(R Z6566 u64 64),Z2466,Z2466⟩,⟨Z3542,(R Z7521 u64 64),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3620,Z7709,(R u65 Z31 65)⟩,⟨Z926,(R Z4972 u106 106),Z926,Z926⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R (R Z5604 u56 56) u96 96) u120 120),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2510 113),(R Z6630 u44 44),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u72 Z184 72),Z3864,(R Z7842 u64 64),(R u72 Z184 72)⟩,⟨Z1095,Z5117,Z1095,Z1095⟩,⟨Z1852,(R (R (R Z5843 u56 56) u106 106) u120 120),Z1852,Z1852⟩,⟨(R u113 Z2713 113),Z6834,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4227 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,(R (R Z5261 u96 96) u106 106),Z1341,Z1341⟩,⟨Z2030,Z6160,Z2030,Z2030⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7138 u44 44),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z579,(R (R Z4527 u96 96) u106 106),Z579,Z579⟩,⟨(R u60 Z1426 60),Z5441,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2306 45),Z6412,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3351,(R (R Z7444 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3677,Z7735,(R u65 Z64 65)⟩,⟨Z979,(R Z5007 u96 96),Z979,Z979⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5656 u96 96) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2528 49),Z6680,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z256,Z3886,Z256,Z256⟩,⟨(R u88 Z1136 88),(R Z5158 u106 106),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1868,Z5980,Z1868,Z1868⟩,⟨Z2778,Z6860,Z2778,Z2778⟩⟩,⟨⟨Z483,Z4319,Z483,Z483⟩,⟨Z1358,(R (R Z5308 u56 56) u120 120),Z1358,Z1358⟩,⟨(R u109 Z2122 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3054 60),Z7242,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4608 u56 56) u120 120),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1465 u96 96) u124 124),(R Z5488 u106 106),(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,⟨(R u109 Z2328 109),Z6496,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3452,(R (R Z7462 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3722,(R Z7769 u44 44),(R u1 Z102 1)⟩,⟨Z1005,(R Z5066 u106 106),Z1005,Z1005⟩,⟨Z1761,(R (R Z5710 u96 96) u106 106),Z1761,Z1761⟩,⟨(R u49 Z2576 49),Z6754,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z290,Z4115,Z290,Z290⟩,⟨(R u88 Z1182 88),(R (R Z5204 u56 56) u120 120),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1940,(R Z6026 u64 64),Z1940,Z1940⟩,⟨(R (R Z2836 u103 103) u120 120),Z6924,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z518,Z4384,Z518,Z518⟩,⟨Z1388,Z5357,Z1388,Z1388⟩,⟨(R (R Z2210 u44 44) u47 47),(R (R Z6312 u16 16) u80 80),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3195,Z7323,Z3195,Z3195⟩⟩,⟨⟨(R Z719 u80 80),Z4687,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1492 93),Z5526,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2364 109),Z6536,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3496,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z156,Z3773,(R Z7817 u64 64),Z156⟩,⟨Z1029,Z5093,Z1029,Z1029⟩,⟨Z1822,(R (R (R Z5748 u56 56) u96 96) u120 120),Z1822,Z1822⟩,⟨(R u113 Z2615 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u72 Z334 72),Z4168,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u93 Z1292 93),Z5230,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1971,Z6096,Z1971,Z1971⟩,⟨(R u60 Z2947 60),(R Z7016 u44 44),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z550,(R (R Z4455 u56 56) u120 120),Z550,Z550⟩,⟨Z1409,Z5388,Z1409,Z1409⟩,⟨Z2237,(R (R Z6341 u16 16) u80 80),Z2237,Z2237⟩,⟨(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127),(R (R Z7412 u16 16) u80 80),(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127),(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4928,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1508 29),(R (R (R Z5568 u56 56) u106 106) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2473,Z6578,Z2473,Z2473⟩,⟨Z3564,(R Z7556 u64 64),Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3589,(R Z7612 u44 44),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4941 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1533 93),(R (R Z5582 u56 56) u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2484 u80 80),Z6592,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z165,Z3800,(R (R Z7822 u44 44) u64 64),Z165⟩,⟨(R u88 Z1034 88),Z5100,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1831,(R (R Z5784 u56 56) u120 120),Z1831,Z1831⟩,⟨Z2644,Z6795,Z2644,Z2644⟩⟩,⟨⟨(R u72 Z386 72),Z4182,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1309,Z5238,Z1309,Z1309⟩,⟨Z1976,Z6128,Z1976,Z1976⟩,⟨(R u60 Z2962 60),(R (R Z7071 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z558,Z4479,Z558,Z558⟩,⟨Z1414,(R (R Z5404 u56 56) u120 120),Z1414,Z1414⟩,⟨Z2273,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2273,Z2273⟩,⟨Z3320,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3639,(R Z7716 u44 44),(R u1 Z37 1)⟩,⟨Z933,Z4985,Z933,Z933⟩,⟨(R u93 Z1591 93),Z5623,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2515 113),(R Z6644 u44 44),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3875,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1114,Z5129,Z1114,Z1114⟩,⟨Z1857,(R (R Z5858 u56 56) u120 120),Z1857,Z1857⟩,⟨Z2731,Z6840,Z2731,Z2731⟩⟩,⟨⟨Z455,(R (R Z4239 u56 56) u120 120),Z455,Z455⟩,⟨Z1347,(R Z5270 u106 106),Z1347,Z1347⟩,⟨(R (R Z2056 u8 8) u56 56),Z6192,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u60 Z3007 60),Z7180,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z595,(R Z4547 u96 96),Z595,Z595⟩,⟨(R u60 Z1431 60),(R (R Z5450 u56 56) u120 120),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2316 109),(R Z6422 u44 44),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3373,(R (R Z7449 u16 16) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3706,Z7745,(R u65 Z69 65)⟩,⟨Z986,Z5027,Z986,Z986⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5668 u56 56) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2549 113),Z6696,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z270 u8 8),Z4054,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1160,(R Z5176 u106 106),Z1160,Z1160⟩,⟨(R u45 Z1879 45),Z5998,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2783 u120 120),(R (R Z6868 u44 44) u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z497,Z4335,Z497,Z497⟩,⟨Z1368,(R Z5329 u96 96),Z1368,Z1368⟩,⟨Z2146,(R Z6266 u44 44),Z2146,Z2146⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z7251,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4652 u106 106),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1475 29),Z5497,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2333 45),(R Z6506 u44 44),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3460,(R (R (R Z7468 u16 16) u44 44) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3739,(R Z7777 u44 44),(R u65 Z117 65)⟩,⟨(R u88 Z1016 88),Z5075,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1789,(R Z5719 u96 96),Z1789,Z1789⟩,⟨(R u49 Z2588 49),Z6770,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z300,Z4138,Z300,Z300⟩,⟨(R u88 (R u72 Z1230 72) 88),Z5212,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z1949,(R (R Z6044 u16 16) u80 80),Z1949,Z1949⟩,⟨(R u49 Z2895 49),(R (R Z6940 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z533,(R (R Z4407 u56 56) u120 120),Z533,Z533⟩,⟨Z1393,(R (R Z5366 u96 96) u106 106),Z1393,Z1393⟩,⟨Z2220,(R (R Z6320 u16 16) u80 80),Z2220,Z2220⟩,⟨Z3208,(R Z7391 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4703,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u93 Z1497 93),(R Z5536 u96 96),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2433 u103 103) u127 127),(R Z6544 u44 44),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3506,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,(R Z7631 u64 64),(R u65 Z22 65)⟩,⟨Z904,(R Z4955 u96 96),Z904,Z904⟩,⟨Z1553,(R (R Z5594 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u49 Z2490 49),(R Z6604 u44 44),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u72 Z174 72),Z3830,(R (R Z7829 u44 44) u64 64),(R u72 Z174 72)⟩,⟨(R u93 Z1070 93),Z5106,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1845,(R Z5800 u106 106),Z1845,Z1845⟩,⟨(R (R Z2676 u120 120) u124 124),Z6807,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z4203,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1322,Z5245,Z1322,Z1322⟩,⟨(R u39 Z1987 39),Z6140,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2990,(R (R Z7080 u16 16) u80 80),Z2990,Z2990⟩⟩,⟨⟨Z562,Z4490,Z562,Z562⟩,⟨Z1418,(R (R Z5427 u56 56) u120 120),Z1418,Z1418⟩,⟨(R (R Z2289 u106 106) u124 124),Z6368,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3328,(R (R (R Z7437 u16 16) u44 44) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3649,(R Z7722 u64 64),(R u1 Z41 1)⟩,⟨Z957,(R Z4991 u96 96),Z957,Z957⟩,⟨(R (R Z1628 u24 24) u64 64),Z5638,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2519 113),Z6658,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3879,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1124 88),(R (R Z5134 u56 56) u120 120),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1861,Z5958,Z1861,Z1861⟩,⟨Z2754,Z6848,Z2754,Z2754⟩⟩,⟨⟨Z466,Z4275,Z466,Z466⟩,⟨Z1351,(R (R Z5281 u56 56) u120 120),Z1351,Z1351⟩,⟨(R u72 Z2074 72),(R Z6208 u44 44),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z3045,(R (R (R Z7195 u16 16) u44 44) u80 80),Z3045,Z3045⟩⟩,⟨⟨Z605,(R Z4593 u106 106),Z605,Z605⟩,⟨Z1442,(R Z5458 u96 96),Z1442,Z1442⟩,⟨(R u109 Z2320 109),Z6432,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3422,(R (R (R Z7454 u16 16) u44 44) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z88,Z3712,(R Z7750 u44 44),Z88⟩,⟨Z992,(R (R Z5047 u56 56) u120 120),Z992,Z992⟩,⟨Z1730,(R Z5687 u106 106),Z1730,Z1730⟩,⟨(R u113 Z2553 113),(R Z6712 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z281,Z4087,Z281,Z281⟩,⟨(R Z1172 u24 24),(R (R Z5188 u56 56) u120 120),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z1917 109),Z6006,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u63 (R u39 Z2801 39) 63),Z6875,(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨(R Z508 u106 106),(R (R Z4354 u56 56) u120 120),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1375,Z5342,Z1375,Z1375⟩,⟨(R Z2159 u44 44),(R (R Z6294 u16 16) u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7296 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z671,(R (R (R Z4659 u56 56) u106 106) u120 120),Z671,Z671⟩,⟨(R u93 Z1485 93),Z5512,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2337 45),Z6516,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3465,(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3759,(R Z7797 u44 44),(R u65 Z127 65)⟩,⟨(R u88 Z1021 88),Z5083,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R Z1813 u103 103),(R (R Z5732 u96 96) u106 106),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2602 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u39 Z318 39),(R Z4146 u96 96),(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R u29 Z1255 29),Z5217,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1960,Z6068,Z1960,Z1960⟩,⟨(R u113 Z2921 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z542,Z4435,Z542,Z542⟩,⟨Z1400,Z5373,Z1400,Z1400⟩,⟨Z2225,(R (R Z6328 u16 16) u80 80),Z2225,Z2225⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R Z7400 u16 16) u80 80),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4910 u96 96),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1501 29),(R (R Z5547 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z6560,(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64)⟩,⟨Z3536,Z7495,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3617,Z7702,(R u65 Z27 65)⟩,⟨Z920,Z4967,Z920,Z920⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5601 u96 96) u106 106),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2507 113),Z6616,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u72 Z179 72),Z3859,(R Z7836 u64 64),(R u72 Z179 72)⟩,⟨(R u93 Z1083 93),(R (R Z5111 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1849,(R (R Z5812 u56 56) u120 120),Z1849,Z1849⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z6817 u64 64),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z414 1),Z4216,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1330,(R (R Z5254 u56 56) u120 120),Z1330,Z1330⟩,⟨(R (R u39 Z1999 39) u47 47),Z6152,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R (R Z2996 u106 106) u124 124),Z7089,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z567,Z4506,Z567,Z567⟩,⟨(R u60 Z1423 60),(R Z5436 u106 106),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6398 u64 64),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3337,(R (R Z7441 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3672,(R Z7732 u64 64),(R u1 Z45 1)⟩,⟨Z967,(R Z5003 u96 96),Z967,Z967⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5648 u56 56) u120 120),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2524 49),(R Z6670 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z244,Z3883,Z244,Z244⟩,⟨(R u88 Z1133 88),(R (R (R Z5144 u56 56) u96 96) u120 120),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1865,(R (R Z5970 u16 16) u80 80),Z1865,Z1865⟩,⟨Z2769,Z6853,Z2769,Z2769⟩⟩,⟨⟨Z475,Z4314,Z475,Z475⟩,⟨Z1355,(R Z5296 u106 106),Z1355,Z1355⟩,⟨(R u45 Z2090 45),Z6224,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z3049 u124 124),(R (R (R Z7201 u16 16) u64 64) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z612 u80 80),Z4603,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1462 u96 96) u124 124),(R Z5474 u106 106),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R u109 Z2324 109),Z6444,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3434,(R (R Z7459 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3718,Z7764,(R u1 Z92 1)⟩,⟨Z999,Z5060,Z999,Z999⟩,⟨Z1751,(R (R Z5694 u56 56) u120 120),Z1751,Z1751⟩,⟨(R u113 Z2557 113),Z6725,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u72 Z287 72),(R (R Z4106 u56 56) u120 120),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u88 Z1179 88),Z5199,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1936,Z6016,Z1936,Z1936⟩,⟨(R u63 (R u39 Z2807 39) 63),(R Z6882 u64 64),(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨Z512,Z4375,Z512,Z512⟩,⟨Z1383,(R (R Z5348 u56 56) u120 120),Z1383,Z1383⟩,⟨Z2204,(R (R Z6308 u16 16) u80 80),Z2204,Z2204⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7303 u16 16) u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z696,(R (R Z4679 u56 56) u120 120),Z696,Z696⟩,⟨(R u93 Z1489 93),(R Z5521 u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2358 109),Z6528,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3491,(R (R Z7479 u16 16) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z139,Z3764,(R Z7811 u64 64),Z139⟩,⟨(R u88 Z1026 88),Z5089,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1818,(R (R (R Z5739 u56 56) u96 96) u120 120),Z1818,Z1818⟩,⟨(R u113 Z2612 113),(R (R (R Z6786 u16 16) u44 44) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u72 Z329 72),(R Z4164 u106 106),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1281 93),Z5226,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1967,Z6080,Z1967,Z1967⟩,⟨(R u113 Z2939 113),(R Z6994 u44 44),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z546,Z4446,Z546,Z546⟩,⟨Z1406,(R Z5383 u106 106),Z1406,Z1406⟩,⟨Z2232,(R (R Z6334 u16 16) u80 80),Z2232,Z2232⟩,⟨(R (R (R (R Z3312 u96 96) u120 120) u124 124) u127 127),(R (R Z7407 u16 16) u80 80),(R (R (R (R Z3312 u96 96) u120 120) u124 124) u127 127),(R (R (R (R Z3312 u96 96) u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z776,Z4922,Z776,Z776⟩,⟨(R u29 Z1505 29),Z5557,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2467,(R Z6568 u64 64),Z2467,Z2467⟩,⟨Z3555,(R Z7532 u44 44),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3632,(R Z7711 u64 64),(R u65 Z32 65)⟩,⟨Z927,(R (R Z4975 u56 56) u120 120),Z927,Z927⟩,⟨(R u29 Z1567 29),(R Z5606 u96 96),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2511 113),(R Z6632 u44 44),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u72 Z185 72),Z3866,(R Z7845 u64 64),(R u72 Z185 72)⟩,⟨Z1101,(R Z5120 u106 106),Z1101,Z1101⟩,⟨Z1853,(R Z5845 u106 106),Z1853,Z1853⟩,⟨(R u113 Z2714 113),Z6835,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4228 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1342,(R Z5262 u96 96),Z1342,Z1342⟩,⟨(R u39 Z2031 39),Z6164,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u60 Z3002 60),(R Z7152 u44 44),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4535 u96 96),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1427,(R Z5443 u96 96),Z1427,Z1427⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z6414,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3352,(R (R Z7445 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3680,Z7738,(R u65 Z65 65)⟩,⟨Z980,(R (R (R Z5008 u56 56) u96 96) u120 120),Z980,Z980⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5657 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2529 49),(R Z6685 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z257,Z3923,Z257,Z257⟩,⟨(R u88 Z1137 88),(R (R Z5161 u56 56) u120 120),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1869,Z5986,Z1869,Z1869⟩,⟨Z2779,Z6861,Z2779,Z2779⟩⟩,⟨⟨Z486,Z4320,Z486,Z486⟩,⟨Z1359,Z5315,Z1359,Z1359⟩,⟨(R u109 Z2128 109),(R (R Z6236 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z3056 60),Z7244,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z617 u80 80),Z4614,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1468 29),(R Z5489 u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2329,Z6498,Z2329,Z2329⟩,⟨Z3454,(R (R Z7463 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3733,Z7770,(R u1 Z103 1)⟩,⟨Z1009,Z5067,Z1009,Z1009⟩,⟨(R Z1762 u106 106),(R Z5711 u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2578 49),Z6755,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z291,Z4122,Z291,Z291⟩,⟨(R u88 Z1183 88),Z5206,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1943,(R Z6028 u64 64),Z1943,Z1943⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R Z6935 u16 16) u80 80),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z519,Z4387,Z519,Z519⟩,⟨Z1389,Z5358,Z1389,Z1389⟩,⟨(R (R Z2211 u44 44) u47 47),(R (R Z6313 u16 16) u80 80),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨Z3199,Z7345,Z3199,Z3199⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4693 u56 56) u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1493 93),Z5527,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2365 109),Z6537,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3498,(R (R Z7483 u16 16) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z161,Z3774,(R Z7818 u44 44),Z161⟩,⟨Z1030,(R Z5095 u106 106),Z1030,Z1030⟩,⟨Z1824,(R (R Z5757 u56 56) u120 120),Z1824,Z1824⟩,⟨(R u113 Z2616 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4170,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1293 93),(R (R Z5231 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1972,(R (R Z6112 u16 16) u80 80),Z1972,Z1972⟩,⟨(R u60 Z2949 60),(R Z7018 u44 44),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z551,Z4462,Z551,Z551⟩,⟨Z1410,(R Z5397 u106 106),Z1410,Z1410⟩,⟨Z2238,(R (R Z6342 u16 16) u80 80),Z2238,Z2238⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z7416 u16 16) u44 44) u80 80),(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4933 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1509 29),(R Z5570 u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2475,Z6580,Z2475,Z2475⟩,⟨Z3566,(R Z7565 u64 64),Z3566,Z3566⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30038 ok30038)
