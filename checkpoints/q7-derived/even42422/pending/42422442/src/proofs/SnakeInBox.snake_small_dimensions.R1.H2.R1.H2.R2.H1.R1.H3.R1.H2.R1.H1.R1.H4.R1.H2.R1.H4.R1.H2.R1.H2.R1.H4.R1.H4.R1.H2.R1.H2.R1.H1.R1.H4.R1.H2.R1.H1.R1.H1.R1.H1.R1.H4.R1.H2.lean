import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s19926 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 98966515908636) (lf 548871) (lf 548871)) (node (lf 9002857885867424759972) (lf 936849887965347896) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810525) (lf 8560226090190170095654) (lf 1810525) (lf 1810525)) (lf 3391773)) (node (node (lf 13624500363) (lf 109963377180726) (lf 13624500363) (lf 13624500363)) (node (lf 1400987) (lf 8560027915313891016712) (lf 1400987) (lf 1400987)) (node (lf 8929278100447367282850) (lf 135255768875116) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260771)) (node (node (lf 100615582834835) (lf 116553870213166) (lf 100615582834835) (lf 100615582834835)) (node (lf 57729259987013) (lf 7305739393590442262542) (lf 57729259987013) (lf 57729259987013)) (lf 8523735143) (lf 1008895937198424092)) (node (node (lf 1368103) (lf 828747552714588168) (lf 1368103) (lf 1368103)) (node (lf 5436448841) (lf 882806686598234144) (lf 5436448841) (lf 5436448841)) (lf 17248985273) (lf 1135017065582231619))) (node (node (node (lf 872488965) (lf 85766202310684) (lf 872488965) (lf 872488965)) (node (lf 135802102669479) (lf 1130531063107223622) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980353237) (lf 7674737348549831868472) (lf 16980353237) (lf 16980353237)) (lf 3375413)) (node (node (lf 3154239495) (lf 138551887888456) (lf 3154239495) (lf 3154239495)) (node (lf 1564735) (lf 8707691939896383438856) (lf 1564735) (lf 1564735)) (lf 16443547845) (lf 3309943)) (node (node (lf 31337759301653) (lf 7527172400960118521908) (lf 31337759301653) (lf 31337759301653)) (node (lf 128107132035269) (lf 1062930883167911956) (lf 128107132035269) (lf 128107132035269)) (lf 202317522337872) (lf 1597504)) (node (node (lf 57727112241161) (lf 891797947900542990) (lf 57727112241161) (lf 57727112241161)) (node (lf 46734814781461) (lf 13959299104) (lf 46734814781461) (lf 46734814781461)) (lf 2072701) (lf 1008922877850550356))) (node (node (node (lf 7231862348606289805445) (lf 8265096193911231774748) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 31339772715033) (lf 16846323828) (lf 31339772715033) (lf 31339772715033)) (node (lf 139653010940118) (lf 1153051259327840312) (lf 139653010940118) (lf 139653010940118)) (lf 3162439)) (node (node (lf 14161207443) (lf 139654889193596) (lf 14161207443) (lf 14161207443)) (node (lf 565315) (lf 8781695088973470040072) (lf 565315) (lf 565315)) (lf 16577847527) (lf 3506559)) (node (node (lf 101165338640520) (lf 9371846809433940754486) (lf 101165338640520) (lf 101165338640520)) (node (lf 44535388921869) (lf 127553281785876) (lf 44535388921869) (lf 44535388921869)) (lf 16980549845) (lf 16912769148)) (node (node (lf 1941693) (lf 108862053597216) (lf 1941693) (lf 1941693)) (node (lf 1761367) (lf 8707610890496253411364) (lf 1761367) (lf 1761367)) (lf 14093884496544902398014) (lf 10200924184))) (node (node (node (lf 11208417415) (lf 13690830894) (lf 11208417415) (lf 11208417415)) (node (lf 516139) (lf 8781316786604770230280) (lf 516139) (lf 516139)) (node (lf 843843) (lf 8781587036667273412678) (lf 843843) (lf 843843)) (lf 3424599)) (node (node (lf 99516339658901) (lf 117653516058664) (lf 99516339658901) (lf 99516339658901)) (node (lf 8412670172896167502018) (lf 129751768203276) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15906726091) (lf 1134996726496591896)) (node (node (lf 35736342732825) (lf 1144031961552699456) (lf 35736342732825) (lf 35736342732825)) (node (lf 8707800064226900869260) (lf 127553416003606) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 17114783959) (lf 918833285130903604)) (node (node (lf 1482805) (lf 1130512369127571492) (lf 1482805) (lf 1482805)) (node (lf 104576584825608356753915930) (lf 134151425392676) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 141304291885280) (lf 1008889885857480728)))) (node (node (node (node (lf 1138821) (lf 112160655638556) (lf 1138821) (lf 1138821)) (node (lf 9002857885867424645268) (lf 1130534360702631992) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510321693) (lf 134151559610406) (lf 6510321693) (lf 6510321693)) (lf 3522845)) (node (node (lf 10537246859) (lf 138550679928886) (lf 10537246859) (lf 10537246859)) (node (lf 4362575925) (lf 1153011673687425032) (lf 4362575925) (lf 4362575925)) (node (lf 7047258181) (lf 17181868148) (lf 7047258181) (lf 7047258181)) (lf 3285391)) (node (node (lf 118209782161559) (lf 1144024264971190318) (lf 118209782161559) (lf 118209782161559)) (node (lf 57729259986953) (lf 130851414065166) (lf 57729259986953) (lf 57729259986953)) (lf 8523735087) (lf 1335336)) (node (node (lf 88859811120682653817520134) (lf 9127813128) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027432137) (lf 1044936275599491104) (lf 14027432137) (lf 14027432137)) (lf 1153056760913526968) (lf 954875284275494988))) (node (node (node (lf 1409392645) (lf 8264952078723155656732) (lf 1409392645) (lf 1409392645)) (node (lf 7010591510958326464662) (lf 140750777180230) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353181) (lf 9076689898154307928120) (lf 16980353181) (lf 16980353181)) (lf 3178809)) (node (node (lf 14026924169) (lf 123158993305676) (lf 14026924169) (lf 14026924169)) (node (lf 4228309039) (lf 8560172030501967134728) (lf 4228309039) (lf 4228309039)) (lf 1892455) (lf 3375485)) (node (node (lf 18143619751945) (lf 8265096207105371308084) (lf 18143619751945) (lf 18143619751945)) (node (lf 1044949476249747652) (lf 7305649324896429572116) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 16577880275) (lf 13691543628)) (node (node (lf 57728185999369) (lf 16845537300) (lf 57728185999369) (lf 57728185999369)) (node (lf 12544308438262509879316) (lf 15570108448) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 14020088513050138345532) (lf 1008923977362178134))) (node (node (node (lf 4764803079) (lf 12214255656) (lf 4764803079) (lf 4764803079)) (node (lf 35737953443865) (lf 2097403) (lf 35737953443865) (lf 35737953443865)) (node (lf 1585320401457348640) (lf 114362363281476) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3391821)) (node (node (lf 46731190509587) (lf 819754091852234792) (lf 46731190509587) (lf 46731190509587)) (node (lf 1614019) (lf 828739301008474124) (lf 1614019) (lf 1614019)) (lf 16577781927) (lf 734172511369134104)) (node (node (lf 1269907) (lf 1008916274136809536) (lf 1269907) (lf 1269907)) (node (lf 44535388872717) (lf 891795194289324054) (lf 44535388872717) (lf 44535388872717)) (lf 16443416757) (lf 17046683715)) (node (node (lf 61026049777679) (lf 1269792) (lf 61026049777679) (lf 61026049777679)) (node (lf 12617996332616565440534) (lf 101166076067876) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 141304358953151) (lf 109961363914776))) (node (node (node (lf 40134926082057) (lf 16912449582) (lf 40134926082057) (lf 40134926082057)) (node (lf 1564861) (lf 738665108095631368) (lf 1564861) (lf 1564861)) (node (lf 1925349) (lf 8781695123058330501190) (lf 1925349) (lf 1925349)) (lf 3440987)) (node (node (lf 117110136316053) (lf 963880277192015912) (lf 117110136316053) (lf 117110136316053)) (node (lf 8412670172895966150788) (lf 747675606019473422) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 8389501035) (lf 13087506460)) (node (node (lf 303139) (lf 9371909869724328706120) (lf 303139) (lf 303139)) (node (lf 7449747527) (lf 828752495148040224) (lf 7449747527) (lf 7449747527)) (lf 16577650871) (lf 1008913530995081268)) (node (node (lf 64324987297813) (lf 1130537657895387172) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056413) (lf 9003056033251550101540) (lf 2056413) (lf 2056413)) (lf 3350935) (lf 1008889885857529880)))) (node (node (node (node (lf 1204359) (lf 138548935098396) (lf 1204359) (lf 1204359)) (node (lf 65424767508503) (lf 16845930564) (lf 65424767508503) (lf 65424767508503)) (node (lf 8389369933) (lf 9003056034351061729318) (lf 8389369933) (lf 8389369933)) (lf 3260709)) (node (node (lf 10537246853) (lf 14362001472) (lf 10537246853) (lf 10537246853)) (node (lf 8389107765) (lf 8707610875103090622472) (lf 8389107765) (lf 8389107765)) (lf 7852564517) (lf 3482023)) (node (node (lf 963853893275631750) (lf 1144037459110920238) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 57729796874249) (lf 82473304375316) (lf 57729796874249) (lf 57729796874249)) (lf 17047609574) (lf 12080144436)) (node (node (lf 126455045701766) (lf 1130534357481406472) (lf 126455045701766) (lf 126455045701766)) (node (lf 1728595) (lf 936856480001851424) (lf 1728595) (lf 1728595)) (lf 140753864818872) (lf 1008918473160097859))) (node (node (node (lf 9463472261) (lf 963856087936139292) (lf 9463472261) (lf 9463472261)) (node (lf 9076653869361651826838) (lf 1044949473161969744) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794719) (lf 9076734934150581715000) (lf 794719) (lf 794719)) (lf 3440961)) (node (node (lf 1712269) (lf 123159530176596) (lf 1712269) (lf 1712269)) (node (lf 17047216310) (lf 114358336749576) (lf 17047216310) (lf 17047216310)) (lf 7449927751) (lf 3473789)) (node (node (lf 84626873552489231146975240) (lf 918834384642506806) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1044949476249747592) (lf 91269397528596) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 68727329415253) (lf 14227767363)) (node (node (lf 1925291) (lf 891797948437413910) (lf 1925291) (lf 1925291)) (node (lf 134705007206597) (lf 1062977062656868384) (lf 134705007206597) (lf 134705007206597)) (lf 9445872513900345131228) (lf 1144052854756982908))) (node (node (node (lf 4765048839) (lf 14227767336) (lf 4765048839) (lf 4765048839)) (node (lf 12416639129) (lf 140753998405750) (lf 12416639129) (lf 12416639129)) (node (lf 141302345490641) (lf 1153035866970128452) (lf 141302345490641) (lf 141302345490641)) (lf 3359055)) (node (node (lf 46732801187861) (lf 954862082686615592) (lf 46732801187861) (lf 46732801187861)) (node (lf 1613893) (lf 91268860657676) (lf 1613893) (lf 1613893)) (lf 7047028777) (lf 13087473688)) (node (node (lf 85837127663781805736280084) (lf 963882476215304256) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 100344237589254090412032012) (lf 6789140491931134230550) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 2023543) (lf 112163272884264)) (node (node (lf 3691421747) (lf 138004547862560) (lf 3691421747) (lf 3691421747)) (node (lf 999917328870719638) (lf 1153022670682914852) (lf 999917328870719638) (lf 999917328870719638)) (lf 9445881521099734106302) (lf 123155503644696))) (node (node (node (lf 13490004103) (lf 109963242962996) (lf 13490004103) (lf 13490004103)) (node (lf 2056381) (lf 9127067656) (lf 2056381) (lf 2056381)) (node (lf 1925351) (lf 129756331606096) (lf 1925351) (lf 1925351)) (lf 3408225)) (node (node (lf 7822122132367603810436) (lf 1135030259721961512) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 98531217821732469624815622) (lf 9529720846) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15906726093) (lf 89620667170844)) (node (node (lf 1400995) (lf 9298167931624653324364) (lf 1400995) (lf 1400995)) (node (lf 12322920488879407054918) (lf 140748494503968) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 9372058511608756486326) (lf 1008913531129298998)) (node (node (lf 99517816152213) (lf 891803996086911014) (lf 99517816152213) (lf 99517816152213)) (node (lf 2056415) (lf 8560118003799113007142) (lf 2056415) (lf 2056415)) (lf 3547567) (lf 8264961083723387158552)))) (node (node (node (node (lf 1597579) (lf 900805692213231644) (lf 1597579) (lf 1597579)) (node (lf 101717107957927) (lf 13288128539) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101305037) (lf 7674728341350577111096) (lf 15101305037) (lf 15101305037)) (lf 3309863)) (node (node (lf 1679501) (lf 112163608428616) (lf 1679501) (lf 1679501)) (node (lf 16980091061) (lf 7305739390291907379208) (lf 16980091061) (lf 16980091061)) (lf 15638241445) (lf 3309941)) (node (node (lf 963870385950048390) (lf 918833285130879028) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 128106595147973) (lf 891794094777696276) (lf 128106595147973) (lf 128106595147973)) (lf 7315726417) (lf 13087719478)) (node (node (lf 22542605918217) (lf 698140415144149006) (lf 22542605918217) (lf 22542605918217)) (node (lf 14430134419) (lf 13288128544) (lf 14430134419) (lf 14430134419)) (lf 2072827) (lf 1144026468625399884))) (node (node (node (lf 13221601413) (lf 9371846795140289593372) (lf 13221601413) (lf 13221601413)) (node (lf 31339772813353) (lf 15838961772) (lf 31339772813353) (lf 31339772813353)) (node (lf 1040479) (lf 130854232637496) (lf 1040479) (lf 1040479)) (lf 3547567)) (node (node (lf 10134659219) (lf 138552827412566) (lf 10134659219) (lf 10134659219)) (node (lf 1441187619047702560) (lf 134149546344456) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 16040927463) (lf 3383707)) (node (node (lf 101715094462601) (lf 7527172402059630149686) (lf 101715094462601) (lf 101715094462601)) (node (lf 13758980235) (lf 101165002326036) (lf 13758980235) (lf 13758980235)) (lf 16980549875) (lf 14362894422)) (node (node (lf 1548453) (lf 1071941933532561430) (lf 1548453) (lf 1548453)) (node (lf 1098999269653364884) (lf 140753461166112) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 9335178535360133824700) (lf 6641530511643681980440))) (node (node (node (lf 13355786375) (lf 12080021550) (lf 13355786375) (lf 13355786375)) (node (lf 499763) (lf 666607513789169672) (lf 499763) (lf 499763)) (node (lf 140752589668572) (lf 17181474884) (lf 140752589668572) (lf 140752589668572)) (lf 3424597)) (node (node (lf 117108257235091) (lf 1144013269854748712) (lf 117108257235091) (lf 117108257235091)) (node (lf 97926681115943859833552900) (lf 107761535320076) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 128108541542600) (lf 918817891968114712)) (node (node (lf 990878240020267148) (lf 963886874261880896) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 130306960629957) (lf 7305739397988488773654) (lf 130306960629957) (lf 130306960629957)) (lf 13798700558169410289718) (lf 139651063988264)) (node (node (lf 12282388627) (lf 1130494776941264932) (lf 12282388627) (lf 12282388627)) (node (lf 9076798001593970114710) (lf 9076689887159191650340) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17249067261) (lf 819738698689347608))) (node (node (node (lf 110511187370117) (lf 123157382692916) (lf 110511187370117) (lf 110511187370117)) (node (lf 2056383) (lf 140746615422984) (lf 2056383) (lf 2056383)) (node (lf 1990891) (lf 8781713142954398154832) (lf 1990891) (lf 1990891)) (lf 3514795)) (node (node (lf 7822230220957885309060) (lf 1008906378532012078) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8486466154191170060422) (lf 8560027918612425900046) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16980484301) (lf 954852741669879836)) (node (node (lf 10773348927598900822020) (lf 85221278220296) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 6510223437) (lf 1044926379994693664) (lf 6510223437) (lf 6510223437)) (lf 17249001705) (lf 112163272884288)) (node (node (lf 134702591025317) (lf 16845684774) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728667) (lf 107763280150566) (lf 1728667) (lf 1728667)) (lf 3244301) (lf 1143997876692058136))))) (node (node (node (node (node (lf 286739) (lf 100066027552796) (lf 286739) (lf 286739)) (node (lf 9002857885867424759956) (lf 12349300792) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510321749) (lf 127554489745446) (lf 6510321749) (lf 6510321749)) (lf 3440925)) (node (node (lf 7453250302387237781643) (lf 112162400469046) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 2056363) (lf 8707601867903835865096) (lf 2056363) (lf 2056363)) (node (lf 1876069) (lf 17181802604) (lf 1876069) (lf 1876069)) (lf 3178857)) (node (node (lf 118207768879251) (lf 139646432968750) (lf 118207768879251) (lf 118207768879251)) (node (lf 40136939708425) (lf 101164599672846) (lf 40136939708425) (lf 40136939708425)) (lf 1040495) (lf 1008913529384468508)) (node (node (lf 30239724216359) (lf 1130512367248523272) (lf 30239724216359) (lf 30239724216359)) (node (lf 6510223437) (lf 891813885987192864) (lf 6510223437) (lf 6510223437)) (lf 16443580601) (lf 1135017070347386952))) (node (node (node (lf 1409359877) (lf 900805692213280796) (lf 1409359877) (lf 1409359877)) (node (lf 135802102669463) (lf 1130533262130511942) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832803997) (lf 108863999754296) (lf 14832803997) (lf 14832803997)) (lf 3424565)) (node (node (lf 9597698182) (lf 139651399532616) (lf 9597698182) (lf 9597698182)) (node (lf 4362592311) (lf 8781478916191355863048) (lf 4362592311) (lf 4362592311)) (lf 16443547813) (lf 3449251)) (node (node (lf 18143619768329) (lf 9298059832039456702516) (lf 18143619768329) (lf 18143619768329)) (node (lf 114912455598217) (lf 1071938082556870676) (lf 114912455598217) (lf 114912455598217)) (lf 202317388120144) (lf 13423108168)) (node (node (lf 31338833158153) (lf 16845488142) (lf 31338833158153) (lf 31338833158153)) (node (lf 64327135043605) (lf 1044949469739221024) (lf 64327135043605) (lf 64327135043605)) (lf 14020088513050675347548) (lf 1135023667417153620))) (node (node (node (lf 1006706695) (lf 9371954881531346681884) (lf 1006706695) (lf 1006706695)) (node (lf 35737953542185) (lf 16846340214) (lf 35737953542185) (lf 35737953542185)) (node (lf 1843297) (lf 1153055657374416952) (lf 1843297) (lf 1843297)) (lf 3293511)) (node (node (lf 14161436819) (lf 4295344168) (lf 14161436819) (lf 14161436819)) (node (lf 581699) (lf 9003056017858387312648) (lf 581699) (lf 581699)) (lf 16040911047) (lf 3539327)) (node (node (lf 101165338624136) (lf 7822338321638029361206) (lf 101165338624136) (lf 101165338624136)) (node (lf 42336231399437) (lf 130851816718356) (lf 42336231399437) (lf 42336231399437)) (lf 16980549813) (lf 16912449603)) (node (node (lf 1941645) (lf 138001997414432) (lf 1941645) (lf 1941645)) (node (lf 65426781003847) (lf 9002758795676143108132) (lf 65426781003847) (lf 65426781003847)) (lf 14093884496544365527102) (lf 98966247473176))) (node (node (node (lf 13355901063) (lf 14227767342) (lf 13355901063) (lf 13355901063)) (node (lf 516123) (lf 6789077433839769534472) (lf 516123) (lf 516123)) (node (lf 942147) (lf 127556637229126) (lf 942147) (lf 942147)) (lf 3490135)) (node (node (lf 117108525703317) (lf 123151745286184) (lf 117108525703317) (lf 117108525703317)) (node (lf 7822338331541218279556) (lf 17181016076) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15772246187) (lf 1144021517937393688)) (node (node (lf 53328528777241) (lf 1135030259721961536) (lf 53328528777241) (lf 53328528777241)) (node (lf 8707854109071898132620) (lf 130851950936086) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 17114783927) (lf 918841538447507508)) (node (node (lf 31339638464533) (lf 11007123492) (lf 31339638464533) (lf 31339638464533)) (node (lf 1827037) (lf 135250937036836) (lf 1827037) (lf 1827037)) (lf 3162371) (lf 1134990677302902808)))) (node (node (node (node (lf 1204357) (lf 116558702215196) (lf 1204357) (lf 1204357)) (node (lf 1499191) (lf 1130512371275055172) (lf 1499191) (lf 1499191)) (node (lf 6241820749) (lf 135251071254566) (lf 6241820749) (lf 6241820749)) (lf 3178789)) (node (node (lf 1155211) (lf 13422362688) (lf 1155211) (lf 1155211)) (node (lf 4362575901) (lf 6789149491433807593480) (lf 4362575901) (lf 4362575901)) (lf 7047258149) (lf 3375473)) (node (node (lf 118209782145171) (lf 1008918473160097838) (lf 118209782145171) (lf 118209782145171)) (node (lf 57729796874309) (lf 17181032462) (lf 57729796874309) (lf 57729796874309)) (lf 139654017663206) (lf 1597480)) (node (node (lf 127005875298439) (lf 16845438984) (lf 127005875298439) (lf 127005875298439)) (node (lf 15101206733) (lf 1062950674377408544) (lf 15101206733) (lf 15101206733)) (lf 140753999134904) (lf 963882476215304259))) (node (node (node (lf 2483200005) (lf 7379517370382741323804) (lf 2483200005) (lf 2483200005)) (node (lf 9076653869361651925158) (lf 140754334302278) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9298167940976408625308) (lf 1153030368606601272) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3211577)) (node (node (lf 1712271) (lf 138552156323916) (lf 1712271) (lf 1712271)) (node (lf 8523341879) (lf 8781532959386884407304) (lf 8523341879) (lf 8523341879)) (lf 7449944167) (lf 3391869)) (node (node (lf 31338296188949) (lf 9298167918430513791028) (lf 31338296188949) (lf 31338296188949)) (node (lf 936859236700815496) (lf 90169885884436) (lf 936859236700815496) (lf 936859236700815496)) (lf 16309182643) (lf 13690830915)) (node (node (lf 1400875) (lf 85222217744406) (lf 1400875) (lf 1400875)) (node (lf 102762974726246480931749908) (lf 15972810784) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 114852565098911132447113276) (lf 1135024762163740739))) (node (node (node (lf 2617368583) (lf 524328) (lf 2617368583) (lf 2617368583)) (node (lf 11511025036863824265240) (lf 1130533264412213352) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12986944728738600452128) (lf 8560226106682844512324) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3440973)) (node (node (lf 29139004497941) (lf 98960341893160) (lf 29139004497941) (lf 29139004497941)) (node (lf 1630403) (lf 882782497342226444) (lf 1630403) (lf 1630403)) (lf 15503777959) (lf 878287699444989976)) (node (node (lf 1269899) (lf 1135017065582231616) (lf 1269899) (lf 1269899)) (node (lf 59928820162573) (lf 10066591766) (lf 59928820162573) (lf 59928820162573)) (lf 139104664461493) (lf 17047249022)) (node (node (lf 11142328850567594852390) (lf 2056224) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12618104422856248672278) (lf 8560118002699601379364) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 141304358887615) (lf 112160387203096))) (node (node (node (lf 9740205152082650513412) (lf 17046683694) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1548467) (lf 747672307484590088) (lf 1548467) (lf 1548467)) (node (lf 1990885) (lf 8781713137456840015942) (lf 1990885) (lf 1990885)) (lf 3490139)) (node (node (lf 99516339626117) (lf 1135017065582231592) (lf 99516339626117) (lf 99516339626117)) (node (lf 1630279) (lf 828740400520101902) (lf 1630279) (lf 1630279)) (lf 8389501005) (lf 107212853018652)) (node (node (lf 319523) (lf 9298167929425630068808) (lf 319523) (lf 319523)) (node (lf 5436399631) (lf 1044925280483049504) (lf 5436399631) (lf 5436399631)) (lf 140204310421687) (lf 918841538581725238)) (node (node (lf 93091568025198314593337364) (lf 140748495478820) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1810587) (lf 1153049058962374692) (lf 1810587) (lf 1810587)) (lf 3416479) (lf 810731500105793560)))) (node (node (node (node (lf 1335431) (lf 139648446742556) (lf 1335431) (lf 1335431)) (node (lf 65424633159703) (lf 1130533261996294212) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241755165) (lf 1153049059096592422) (lf 6241755165) (lf 6241755165)) (lf 3309861)) (node (node (lf 1155205) (lf 15033172032) (lf 1155205) (lf 1155205)) (node (lf 8389107741) (lf 8781397851398063046664) (lf 8389107741) (lf 8389107741)) (lf 6778560549) (lf 3539313)) (node (node (lf 963870386017198226) (lf 7379517383576880857140) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12101532530700077023300) (lf 738671705165398036) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 7449976937) (lf 13087703092)) (node (node (lf 1035927981061849222) (lf 1130484879725854732) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5839167571) (lf 13153894432) (lf 5839167571) (lf 5839167571)) (lf 2056315) (lf 1008918479804039244))) (node (node (node (lf 10000343173) (lf 1134992876326354972) (lf 10000343173) (lf 10000343173)) (node (lf 9076653868811560468630) (lf 15570108443) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8523620447) (lf 1153035866164822072) (lf 8523620447) (lf 8523620447)) (lf 3473729)) (node (node (lf 1712265) (lf 138552693194836) (lf 1712265) (lf 1712265)) (node (lf 11806208975238779568160) (lf 127552476479496) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 7986798663) (lf 3506557)) (node (node (lf 10330428900450345598996) (lf 954863182198341686) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1044949476249731208) (lf 9076545763175022510100) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 68727329415221) (lf 14228676692)) (node (node (lf 1400997) (lf 10066550806) (lf 1400997) (lf 1400997)) (node (lf 134704470204565) (lf 1071984262045827104) (lf 134704470204565) (lf 134704470204565)) (lf 9445872513900345131196) (lf 1144052856904466556))) (node (node (node (lf 9597689991) (lf 15033172008) (lf 9597689991) (lf 9597689991)) (node (lf 12416622745) (lf 140754334695542) (lf 12416622745) (lf 12416622745)) (node (lf 141302345474257) (lf 127556503011396) (lf 141302345474257) (lf 141302345474257)) (lf 3457359)) (node (node (lf 83418980840614172431630340) (lf 963869282075574312) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 46734412161093) (lf 7674674273965792755724) (lf 46734412161093) (lf 46734412161093)) (lf 13282128667113555558440) (lf 810737553325326360)) (node (node (lf 85837127663781805736280076) (lf 1008918473160097856) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 100344827939109294114947084) (lf 90170020102166) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 69826975031351) (lf 116561319460904)) (node (node (lf 12282405043) (lf 130852286480416) (lf 12282405043) (lf 12282405043)) (node (lf 1108007568553951382) (lf 7305793448880598712356) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 9445881521099733975230) (lf 138548666662936))) (node (node (node (lf 110511187370119) (lf 112162266251316) (lf 110511187370119) (lf 110511187370119)) (node (lf 1564851) (lf 1044909887320227848) (lf 1564851) (lf 1564851)) (node (lf 1990887) (lf 130855843250256) (lf 1990887) (lf 1990887)) (lf 3440993)) (node (node (lf 7822230220957885309074) (lf 98960341893166) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1035945575462789314) (lf 1044913185855111182) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 139104127590605) (lf 900805692213452828)) (node (node (lf 1466531) (lf 9371954907919625748556) (lf 1466531) (lf 1466531)) (node (lf 12322920488879407054862) (lf 828753594659684384) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 17249001717) (lf 1144014371850010678)) (node (node (lf 103916265447573) (lf 1130512369261789222) (lf 103916265447573) (lf 103916265447573)) (node (lf 1826971) (lf 8707691956389057855526) (lf 1826971) (lf 1826971)) (lf 3211529) (lf 954846689523925016)))) (node (node (node (node (lf 1335443) (lf 918820090991149084) (lf 1335443) (lf 1335443)) (node (lf 105015777091751) (lf 13288824902) (lf 105015777091751) (lf 105015777091751)) (node (lf 16980386013) (lf 107764488110136) (lf 16980386013) (lf 16980386013)) (lf 3359023)) (node (node (lf 10537246853) (lf 116561655005256) (lf 10537246853) (lf 10537246853)) (node (lf 1548445) (lf 7674674271766769500168) (lf 1548445) (lf 1548445)) (lf 16443613413) (lf 3342709)) (node (node (lf 1253401) (lf 963869282075672628) (lf 1253401) (lf 1253401)) (node (lf 110514274869385) (lf 936830091722489876) (lf 110514274869385) (lf 110514274869385)) (lf 202317522370664) (lf 524323)) (node (node (lf 57727112241189) (lf 137998239006734) (lf 57727112241189) (lf 57727112241189)) (node (lf 16309182611) (lf 1071965570347876384) (lf 16309182611) (lf 16309182611)) (lf 2089211) (lf 963886874261880899))) (node (node (node (lf 11074183301) (lf 7896125283639350624284) (lf 11074183301) (lf 11074183301)) (node (lf 31339772813337) (lf 16846258284) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101321431) (lf 134152767569976) (lf 15101321431) (lf 15101321431)) (lf 3178821)) (node (node (lf 12013707411) (lf 139652339056726) (lf 12013707411) (lf 12013707411)) (node (lf 1441187619047669792) (lf 135249057988616) (lf 1441187619047669792) (lf 1441187619047669792)) (lf 16577798375) (lf 3408255)) (node (node (lf 101715094446217) (lf 7896107283534492270646) (lf 101715094446217) (lf 101715094446217)) (node (lf 15772246155) (lf 8781478922788425629716) (lf 15772246155) (lf 15772246155)) (lf 16443662549) (lf 15033720928)) (node (node (lf 1351821) (lf 140747891458070) (lf 1351821) (lf 1351821)) (node (lf 1098995421161226388) (lf 6789149506826970382372) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2089087) (lf 7526974227183351070744))) (node (node (node (lf 10134610055) (lf 12214255662) (lf 10134610055) (lf 10134610055)) (node (lf 499755) (lf 6789068426640514777096) (lf 499755) (lf 499755)) (node (lf 1153045214564942032) (lf 8781695121958818873412) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3473749)) (node (node (lf 99516339626131) (lf 900819985864507432) (lf 99516339626131) (lf 99516339626131)) (node (lf 117111747322053) (lf 114358605185036) (lf 117111747322053) (lf 117111747322053)) (lf 7449976939) (lf 918841536568459288)) (node (node (lf 990895282651873428) (lf 1008922871206674496) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 130305886822541) (lf 101165136543766) (lf 130305886822541) (lf 130305886822541)) (lf 17114783987) (lf 139651063988270)) (node (node (lf 16308953267) (lf 828752501791981604) (lf 16308953267) (lf 16308953267)) (node (lf 778333) (lf 114360215797796) (lf 778333) (lf 778333)) (lf 141304359002337) (lf 900803493189976088))) (node (node (node (lf 13490135177) (lf 138550545711156) (lf 13490135177) (lf 13490135177)) (node (lf 1466539) (lf 6125057697579801018376) (lf 1466539) (lf 1466539)) (node (lf 1925315) (lf 1153051260938453072) (lf 1925315) (lf 1925315)) (lf 3539297)) (node (node (lf 1237015) (lf 1144014369366392878) (lf 1237015) (lf 1237015)) (node (lf 1035945575395639430) (lf 8781388847497343172622) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1135037413930598604) (lf 954870333855924252)) (node (node (lf 12148056197) (lf 137997836353544) (lf 12148056197) (lf 12148056197)) (node (lf 663629) (lf 1062940778772611104) (lf 663629) (lf 663629)) (lf 17249001657) (lf 116553870237760)) (node (node (lf 134702859460757) (lf 140748629696550) (lf 134702859460757) (lf 134702859460757)) (node (lf 2056395) (lf 7674737338654227218470) (lf 2056395) (lf 2056395)) (lf 3326229) (lf 9298077831044803428376))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 10469507100) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 9002839869819446395028) (lf 16845832248) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510321741) (lf 129753513033766) (lf 6510321741) (lf 6510321741)) (lf 3473693)) (node (node (lf 1155085) (lf 116560447045686) (lf 1155085) (lf 1155085)) (node (lf 2056347) (lf 8781388844198808289288) (lf 2056347) (lf 2056347)) (node (lf 7315726437) (lf 17181818990) (lf 7315726437) (lf 7315726437)) (lf 3211625)) (node (node (lf 100615582834823) (lf 1008916274136809518) (lf 100615582834823) (lf 100615582834823)) (node (lf 57729796874311) (lf 9076626824669780443150) (lf 57729796874311) (lf 57729796874311)) (lf 8523735087) (lf 1135014318951071772)) (node (node (lf 56628540153895) (lf 9127026696) (lf 56628540153895) (lf 56628540153895)) (node (lf 6510223433) (lf 936849882931986464) (lf 6510223433) (lf 6510223433)) (lf 17248886969) (lf 1144024269602144328))) (node (node (node (lf 2483101701) (lf 918820090991198236) (lf 2483101701) (lf 2483101701)) (node (lf 100617327796375) (lf 1130534361642156102) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980353229) (lf 8781541992974418231352) (lf 16980353229) (lf 16980353229)) (lf 3359031)) (node (node (lf 9597722761) (lf 116561923440716) (lf 9597722761) (lf 9597722761)) (node (lf 4362592303) (lf 1153022668803866632) (lf 4362592303) (lf 4362592303)) (lf 15369543845) (lf 3187075)) (node (node (lf 31338296188951) (lf 7896125296833490157620) (lf 31338296188951) (lf 31338296188951)) (node (lf 128106595131529) (lf 1098959680723746836) (lf 128106595131529) (lf 128106595131529)) (lf 7986913395) (lf 13422362691)) (node (node (lf 57728185999397) (lf 1044920335231418382) (lf 57728185999397) (lf 57728185999397)) (node (lf 12544308438262509879364) (lf 1062963868517138464) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 14020088513050675347516) (lf 1144030864524427348))) (node (node (node (lf 1543577607) (lf 376872) (lf 1543577607) (lf 1543577607)) (node (lf 35737953542169) (lf 2097307) (lf 35737953542169) (lf 35737953542169)) (node (lf 1585320401457348688) (lf 108864805060676) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3457353)) (node (node (lf 7748434236364146507923) (lf 109955994992680) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 614467) (lf 1153049057083326472) (lf 614467) (lf 614467)) (lf 16040911015) (lf 117660831105059)) (node (node (lf 237595) (lf 9298167919530025418806) (lf 237595) (lf 237595)) (node (lf 59928551710733) (lf 9076843000750429503508) (lf 59928551710733) (lf 59928551710733)) (lf 16443547861) (lf 16913031292)) (node (node (lf 15906152589) (lf 114359611818016) (lf 15906152589) (lf 15906152589)) (node (lf 65426780905495) (lf 1153012775078117412) (lf 65426780905495) (lf 65426780905495)) (lf 115457101795695841518534718) (lf 100065759117336))) (node (node (node (lf 13356032135) (lf 14362001454) (lf 13356032135) (lf 13356032135)) (node (lf 1007679) (lf 82472499068936) (lf 1007679) (lf 1007679)) (node (lf 106994141370981130044981282) (lf 130855172161606) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359067)) (node (node (lf 99516071190661) (lf 139646432968744) (lf 99516071190661) (lf 99516071190661)) (node (lf 8412634141899923931268) (lf 6789077437138304417806) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 9224444023324234301610) (lf 10940022812)) (node (node (lf 53330676293661) (lf 1144052852273938496) (lf 53330676293661) (lf 53330676293661)) (node (lf 8707854107422429315212) (lf 17181098006) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16577781975) (lf 954862087988478004)) (node (node (lf 64325255864357) (lf 16845668388) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810643) (lf 17181212708) (lf 1810643) (lf 1810643)) (lf 3187075) (lf 1143997876691861528)))) (node (node (node (node (lf 1335429) (lf 117658213859356) (lf 1335429) (lf 1335429)) (node (lf 31339772698647) (lf 13153894427) (lf 31339772698647) (lf 31339772698647)) (node (lf 8389369941) (lf 17181229094) (lf 8389369941) (lf 8389369941)) (lf 3195173)) (node (node (lf 10537246859) (lf 13690830912) (lf 10537246859) (lf 10537246859)) (node (lf 8389140541) (lf 91268592222216) (lf 8389140541) (lf 8389140541)) (lf 7852630117) (lf 3408241)) (node (node (lf 118209782145159) (lf 1144026463994478638) (lf 118209782145159) (lf 118209782145159)) (node (lf 44535120437257) (lf 8781713106670514438158) (lf 44535120437257) (lf 44535120437257)) (lf 16040935654) (lf 1335342)) (node (node (lf 100066766635142) (lf 1130531058946473992) (lf 100066766635142) (lf 100066766635142)) (node (lf 15101206729) (lf 1071957873766367264) (lf 15101206729) (lf 15101206729)) (lf 135256306679992) (lf 963882483530252364))) (node (node (node (lf 4630683653) (lf 7527091322972686172188) (lf 4630683653) (lf 4630683653)) (node (lf 9076653869361651925142) (lf 13959299099) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 8560226100085774745656) (lf 1826911) (lf 1826911)) (lf 3375425)) (node (node (lf 1155209) (lf 139651667968076) (lf 1155209) (lf 1155209)) (node (lf 8523341871) (lf 108860778528776) (lf 8523341871) (lf 8523341871)) (lf 7047274567) (lf 3416479)) (node (node (lf 31337759285257) (lf 9371954894725486215220) (lf 31337759285257) (lf 31337759285257)) (node (lf 8560226109437932765320) (lf 9076536755975767752724) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 9224480056519836713138) (lf 13691805772)) (node (node (lf 3154468875) (lf 747682760361295894) (lf 3154468875) (lf 3154468875)) (node (lf 134704470319301) (lf 16509747232) (lf 134704470319301) (lf 134704470319301)) (lf 141304224719085) (lf 1135024766928781398))) (node (node (node (lf 2617434119) (lf 13422362664) (lf 2617434119) (lf 2617434119)) (node (lf 101717107974297) (lf 1130534363923857512) (lf 101717107974297) (lf 101717107974297)) (node (lf 1585320401457250336) (lf 8707800059272789360708) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3457357)) (node (node (lf 46731190542357) (lf 900818886352863272) (lf 46731190542357) (lf 46731190542357)) (node (lf 1663171) (lf 936825693675978764) (lf 1663171) (lf 1663171)) (lf 9076870068535266164902) (lf 10939990040)) (node (node (lf 1286173) (lf 1144024264971190336) (lf 1286173) (lf 1286173)) (node (lf 59928551661581) (lf 1071939182068498454) (lf 59928551661581) (lf 59928551661581)) (lf 139104664330421) (lf 98960543219752)) (node (node (lf 11142328842320922066958) (lf 127553751547936) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 135804116066455) (lf 8707691955289546227748) (lf 135804116066455) (lf 135804116066455)) (lf 140204310388927) (lf 116558433779736))) (node (node (node (lf 79791760605869319544422404) (lf 100067638165556) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1548459) (lf 828737101985218568) (lf 1548459) (lf 1548459)) (node (lf 1876163) (lf 1153052359779008582) (lf 1876163) (lf 1876163)) (lf 3318163)) (node (node (lf 117110136348821) (lf 1144024264971190312) (lf 117110136348821) (lf 117110136348821)) (node (lf 5839069255) (lf 891790796242812942) (lf 5839069255) (lf 5839069255)) (lf 139104127639757) (lf 878300893853155356)) (node (node (lf 1351843) (lf 9371954905720602493000) (lf 1351843) (lf 1351843)) (node (lf 7449747471) (lf 1062939679260966944) (lf 7449747471) (lf 7449747471)) (lf 140204310323383) (lf 954870335600754742)) (node (node (lf 101716973740197) (lf 828753601303609382) (lf 101716973740197) (lf 101716973740197)) (node (lf 1827027) (lf 7674674288259443916838) (lf 1827027) (lf 1827027)) (lf 3482023) (lf 8264952076524132401176)))) (node (node (node (node (lf 1597575) (lf 810733698323644444) (lf 1597575) (lf 1597575)) (node (lf 93694038668630720082395158) (lf 1130534361507938372) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8389369885) (lf 1153052357631524902) (lf 8389369885) (lf 8389369885)) (lf 3162407)) (node (node (lf 1286285) (lf 16912449600) (lf 1286285) (lf 1286285)) (node (lf 1548469) (lf 9002758780282980319240) (lf 1548469) (lf 1548469)) (lf 15906709733) (lf 3178869)) (node (node (lf 7896026202252887867526) (lf 7527091336166825705524) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12101532530700077006856) (lf 747678904554356756) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 7449976913) (lf 12215148598)) (node (node (lf 1035927981061849222) (lf 1130512367516958732) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14430150867) (lf 1062957271447273504) (lf 14430150867) (lf 14430150867)) (lf 1024123) (lf 1135019269370642508))) (node (node (node (lf 11074084997) (lf 1144000075715313692) (lf 11074084997) (lf 11074084997)) (node (lf 1515577) (lf 15570526312) (lf 1515577) (lf 1515577)) (node (lf 778327) (lf 127555697705016) (lf 778327) (lf 778327)) (lf 3506497)) (node (node (lf 114358739894408) (lf 139652204838996) (lf 114358739894408) (lf 114358739894408)) (node (lf 1441187619047702584) (lf 129751499767816) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7986798631) (lf 3539325)) (node (node (lf 84122774184073) (lf 1008906378532094006) (lf 84122774184073) (lf 84122774184073)) (node (lf 630859) (lf 1153012774004375572) (lf 630859) (lf 630859)) (lf 68727329169461) (lf 14362632278)) (node (node (lf 1400973) (lf 16845553686) (lf 1400973) (lf 1400973)) (node (lf 1098999269653364932) (lf 1099005860212703264) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 9445872513900345000124) (lf 85772107743256))) (node (node (node (lf 10134560903) (lf 16912449576) (lf 10134560903) (lf 10134560903)) (node (lf 101717040857240) (lf 8559919828922833928200) (lf 101717040857240) (lf 101717040857240)) (node (lf 1153045214564942032) (lf 129755526299716) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3375445)) (node (node (lf 86321931657363) (lf 1008905279020367912) (lf 86321931657363) (lf 86321931657363)) (node (lf 97926681079912863791333380) (lf 8707691942095406694412) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638257865) (lf 819744752580083736)) (node (node (lf 85837127663780156267462668) (lf 1135019264605519936) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 130306155323589) (lf 6789149499130388987926) (lf 130306155323589) (lf 130306155323589)) (lf 13798732086116386390102) (lf 117660831105064)) (node (node (lf 12148170899) (lf 138004682096672) (lf 12148170899) (lf 12148170899)) (node (lf 1108003719927611542) (lf 108862657576996) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 9445881521099197104318) (lf 139648178307096))) (node (node (node (lf 10268778629) (lf 116560312827956) (lf 10268778629) (lf 10268778629)) (node (lf 1564843) (lf 1062924286098145288) (lf 1564843) (lf 1564843)) (node (lf 1892547) (lf 17181573200) (lf 1892547) (lf 1892547)) (lf 3473761)) (node (node (lf 7822230218758660702340) (lf 1008905279020367918) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 963880284776317062) (lf 7305649321597894688782) (lf 963880284776317062) (lf 963880284776317062)) (lf 16980484325) (lf 900827138327379996)) (node (node (lf 10773348921001831055364) (lf 9372081019704308629600) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1712209) (lf 891803990382395424) (lf 1712209) (lf 1712209)) (lf 16577896681) (lf 1144021519950659638)) (node (node (lf 134702859493557) (lf 936839992360697894) (lf 134702859493557) (lf 134702859493557)) (node (lf 1728715) (lf 8781478932684030279718) (lf 1728715) (lf 1728715)) (lf 3293449) (lf 1008889885857677336)))) (node (node (node (node (lf 1597587) (lf 954848888546983964) (lf 1597587) (lf 1597587)) (node (lf 105015777091735) (lf 16845946950) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101304989) (lf 8707746009480191049784) (lf 15101304989) (lf 15101304989)) (lf 3408175)) (node (node (lf 13758603405) (lf 117661166649416) (lf 13758603405) (lf 13758603405)) (node (lf 2072765) (lf 101164197019656) (lf 2072765) (lf 2072765)) (lf 15906676933) (lf 3211639)) (node (node (lf 18143619768341) (lf 1008905279020466228) (lf 18143619768341) (lf 18143619768341)) (node (lf 128107132035271) (lf 9932374036) (lf 128107132035271) (lf 128107132035271)) (lf 1657385143260479568) (lf 1335360)) (node (node (lf 31338833174537) (lf 738675560569667598) (lf 31338833174537) (lf 31338833174537)) (node (lf 1744981) (lf 1098987168514752544) (lf 1744981) (lf 1744981)) (lf 2056435) (lf 963886881576763476))) (node (node (node (lf 13221666949) (lf 8265060165114212745244) (lf 13221666949) (lf 13221666949)) (node (lf 35737953558569) (lf 15973179502) (lf 35737953558569) (lf 35737953558569)) (node (lf 17114603743) (lf 135252279214136) (lf 17114603743) (lf 17114603743)) (lf 3195205)) (node (node (lf 14161191059) (lf 138553498501216) (lf 14161191059) (lf 14161191059)) (node (lf 1441187618913452064) (lf 17180983304) (lf 1441187618913452064) (lf 1441187618913452064)) (lf 15638257863) (lf 3441023)) (node (node (lf 84122707067016) (lf 8265042165009354391606) (lf 84122707067016) (lf 84122707067016)) (node (lf 1053954476615417994) (lf 108861583835156) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 139104664576181) (lf 15033172035)) (node (node (lf 1941669) (lf 90170355646496) (lf 1941669) (lf 1941669)) (node (lf 9003002017000365523092) (lf 91270471270436) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 14093884496544902529118) (lf 7822122132363240767512))) (node (node (node (lf 11208351879) (lf 524334) (lf 11208351879) (lf 11208351879)) (node (lf 499739) (lf 81372987424776) (lf 499739) (lf 499739)) (node (lf 140752589668560) (lf 1153052359644790852) (lf 140752589668560) (lf 140752589668560)) (lf 3359063)) (node (node (lf 117110136283283) (lf 1008906378532012072) (lf 117110136283283) (lf 117110136283283)) (node (lf 125907840344261) (lf 8560226075896518934540) (lf 125907840344261) (lf 125907840344261)) (lf 7315742795) (lf 954852741401444376)) (node (node (lf 990895282651873420) (lf 1144030862041055296) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8707854109071898132676) (lf 8560117995003019984918) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16577880247) (lf 819754099167117364)) (node (node (lf 16308920467) (lf 1130504672546062372) (lf 16308920467) (lf 16308920467)) (node (lf 761939) (lf 127554355527716) (lf 761939) (lf 761939)) (lf 17249067233) (lf 918817891967893528))) (node (node (node (lf 900803497552822404) (lf 139650057355316) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1466523) (lf 6789140484234552836104) (lf 1466523) (lf 1466523)) (node (lf 1925283) (lf 129757942218856) (lf 1925283) (lf 1925283)) (lf 3162467)) (node (node (lf 47832447000599) (lf 109955995140142) (lf 47832447000599) (lf 47832447000599)) (node (lf 1646665) (lf 7305658328797149446158) (lf 1646665) (lf 1646665)) (lf 1957999) (lf 963856087936163868)) (node (node (lf 15369412773) (lf 738675560167014408) (lf 15369412773) (lf 15369412773)) (node (lf 663625) (lf 1071947978161569824) (lf 663625) (lf 663625)) (lf 16577798329) (lf 117660831105088)) (node (node (lf 134702322458773) (lf 891813891691561016) (lf 134702322458773) (lf 134702322458773)) (node (lf 1663131) (lf 108862791794726) (lf 1663131) (lf 1663131)) (lf 3293463) (lf 10469310492))))) (node (node (node (node (node (lf 1106053) (lf 109961632350236) (lf 1106053) (lf 1106053)) (node (lf 9002857884217955877012) (lf 1130533261190987832) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8389402717) (lf 130853024677926) (lf 8389402717) (lf 8389402717)) (lf 3490077)) (node (node (lf 1207006482449645572) (lf 123157516910646) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 9224227824150015983770) (lf 9002749773083725561864) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7852597349) (lf 135256305746036) (lf 7852597349) (lf 7852597349)) (lf 3309929)) (node (node (lf 118207768879239) (lf 1135017065582231598) (lf 118207768879239) (lf 118207768879239)) (node (lf 44535120453641) (lf 108861181181966) (lf 44535120453641) (lf 44535120453641)) (lf 909359) (lf 1144021518205829148)) (node (node (lf 88859811084653856798556166) (lf 10402988040) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 123709085556937) (lf 12348489760) (lf 123709085556937) (lf 123709085556937)) (lf 140753999134952) (lf 954875276826345539))) (node (node (node (lf 4630585349) (lf 1008892084880785436) (lf 4630585349) (lf 4630585349)) (node (lf 105015642742935) (lf 1130538759688732742) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832738461) (lf 9002902921859335503928) (lf 14832738461) (lf 14832738461)) (lf 3424567)) (node (node (lf 1171593) (lf 117661435084876) (lf 1171593) (lf 1171593)) (node (lf 8523358271) (lf 107761266884616) (lf 8523358271) (lf 8523358271)) (lf 9003074085041038983332) (lf 3219847)) (node (node (lf 31337759301641) (lf 8265060178308352278580) (lf 31337759301641) (lf 31337759301641)) (node (lf 128107132035209) (lf 140747420729364) (lf 128107132035209) (lf 128107132035209)) (lf 16443662515) (lf 13423370312)) (node (node (lf 57727112224777) (lf 140747891392526) (lf 57727112224777) (lf 57727112224777)) (node (lf 12544200348022960848916) (lf 1071971067906097184) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 14020088513050675216444) (lf 1144030866671910996))) (node (node (node (lf 2617319431) (lf 12080021544) (lf 2617319431) (lf 2617319431)) (node (lf 31339638497305) (lf 2097275) (lf 31339638497305) (lf 31339638497305)) (node (lf 12986944728738600452128) (lf 8781541999571487998020) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3375437)) (node (node (lf 1220629) (lf 123151745138728) (lf 1220629) (lf 1220629)) (node (lf 680003) (lf 1153052355618258952) (lf 680003) (lf 680003)) (lf 16577781959) (lf 139651063988259)) (node (node (lf 1286299) (lf 918844280247222336) (lf 1286299) (lf 1286299)) (node (lf 59928820162629) (lf 828744798566613014) (lf 59928820162629) (lf 59928820162629)) (lf 16443547829) (lf 17046986878)) (node (node (lf 1062952877562298508) (lf 262171) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 12618104422856248672326) (lf 7305739405685070168100) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 141304358953199) (lf 10201071640))) (node (node (node (lf 1122313) (lf 15033172014) (lf 1122313) (lf 1122313)) (node (lf 1007659) (lf 8781325793804024987656) (lf 1007659) (lf 1007659)) (node (lf 1892581) (lf 17181491270) (lf 1892581) (lf 1892581)) (lf 3391835)) (node (node (lf 117108257235077) (lf 954873077803057192) (lf 117108257235077) (lf 117108257235077)) (node (lf 8412670170696942895236) (lf 738668406630514702) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1941613) (lf 10469531676)) (node (node (lf 53330676293657) (lf 8265060189303468556360) (lf 53330676293657) (lf 53330676293657)) (node (lf 8707854109071898083468) (lf 747687700647411744) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16577781943) (lf 963877534721294388)) (node (node (lf 64325255864341) (lf 1044925283906158628) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810635) (lf 8707908128071660404772) (lf 1810635) (lf 1810635)) (lf 3318163) (lf 83567179055128)))) (node (node (node (node (lf 1597573) (lf 123155772080156) (lf 1597573) (lf 1597573)) (node (lf 65424767508519) (lf 13154607172) (lf 65424767508519) (lf 65424767508519)) (node (lf 6241820701) (lf 8707908129171172032550) (lf 6241820701) (lf 6241820701)) (lf 3227941)) (node (node (lf 13758472331) (lf 14227767360) (lf 13758472331) (lf 13758472331)) (node (lf 4094074909) (lf 8560036922513145774088) (lf 4094074909) (lf 4094074909)) (lf 7852564549) (lf 3457393)) (node (node (lf 819738705199775878) (lf 1135024762163740718) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 57729259970569) (lf 6789077440436839301140) (lf 57729259970569) (lf 57729259970569)) (lf 17047609578) (lf 12080930868)) (node (node (lf 126456052375714) (lf 1130533257969762312) (lf 126456052375714) (lf 126456052375714)) (node (lf 123159329734856) (lf 140749836845088) (lf 123159329734856) (lf 123159329734856)) (lf 140753999036600) (lf 1008918477656555596))) (node (node (node (lf 4630814725) (lf 918820090991345692) (lf 4630814725) (lf 4630814725)) (node (lf 9076626847213796245654) (lf 16846028880) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510338135) (lf 8707800052675719594040) (lf 6510338135) (lf 6510338135)) (lf 3408193)) (node (node (lf 14026907785) (lf 117661971955796) (lf 14026907785) (lf 14026907785)) (node (lf 17114325175) (lf 8781541966586139164680) (lf 17114325175) (lf 17114325175)) (lf 7047274535) (lf 3441021)) (node (node (lf 31338296188937) (lf 900819985864589366) (lf 31338296188937) (lf 31338296188937)) (node (lf 1044945627757707400) (lf 6789149498030877360148) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 2007157) (lf 14228414548)) (node (node (lf 1400971) (lf 882790749182656534) (lf 1400971) (lf 1400971)) (node (lf 117112149942421) (lf 2097184) (lf 117112149942421) (lf 117112149942421)) (lf 139104664527069) (lf 1144031966183538774))) (node (node (node (lf 4764917767) (lf 13690830888) (lf 4764917767) (lf 4764917767)) (node (lf 12416639157) (lf 1130534364192292972) (lf 12416639157) (lf 12416639157)) (node (lf 1585320401323032608) (lf 8781587035567761784900) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3490125)) (node (node (lf 46732801155093) (lf 918833285130780712) (lf 46732801155093) (lf 46732801155093)) (node (lf 1728707) (lf 1062926485121400844) (lf 1728707) (lf 1728707)) (lf 1908841) (lf 10201096216)) (node (node (lf 18143888187405) (lf 954875276826345536) (lf 18143888187405) (lf 18143888187405)) (node (lf 100344827939109294114947140) (lf 140747554947094) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 9298262528114529304756) (lf 107214463729704)) (node (node (lf 11142328850567594819598) (lf 138004279394336) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1108007568553951430) (lf 8781478931584518651940) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 9445881521099734106334) (lf 117657945423896))) (node (node (node (lf 10268778631) (lf 12080119860) (lf 10268778631) (lf 10268778631)) (node (lf 1548443) (lf 891787497707929608) (lf 1548443) (lf 1548443)) (node (lf 1876131) (lf 127557308317776) (lf 1876131) (lf 1876131)) (lf 3375457)) (node (node (lf 6641530511650192507012) (lf 1008918473160097832) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 6912811079) (lf 936826793187606542) (lf 6912811079) (lf 6912811079)) (lf 16980484331) (lf 878301993364799516)) (node (node (lf 1368227) (lf 8265096220299510841420) (lf 1368227) (lf 1368227)) (node (lf 7449665551) (lf 1071946878649925664) (lf 7449665551) (lf 7449665551)) (lf 140204310192311) (lf 963877534855512118)) (node (node (lf 101716973740181) (lf 1130504672680280102) (lf 101716973740181) (lf 101716973740181)) (node (lf 1827019) (lf 101166210285606) (lf 1827019) (lf 1827019)) (lf 3514795) (lf 7379517368183718068248)))) (node (node (node (node (lf 1204363) (lf 85766202261532) (lf 1204363) (lf 1204363)) (node (lf 93696104730989123407855638) (lf 1130537660042870852) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101305045) (lf 7305793459875714990136) (lf 15101305045) (lf 15101305045)) (lf 3211559)) (node (node (lf 13758603405) (lf 17046683712) (lf 13758603405) (lf 13758603405)) (node (lf 12685058205) (lf 1153012773199069192) (lf 12685058205) (lf 12685058205)) (lf 15638241477) (lf 3277173)) (node (node (lf 963870386017198214) (lf 8264961099116549947444) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 114912455614661) (lf 828743699054985236) (lf 114912455614661) (lf 114912455614661)) (lf 7449944145) (lf 12214362166)) (node (node (lf 31338833174565) (lf 16845471756) (lf 31338833174565) (lf 31338833174565)) (node (lf 14295916691) (lf 936857579513495584) (lf 14295916691) (lf 14295916691)) (lf 1040507) (lf 1144026463994478659))) (node (node (node (lf 13221568645) (lf 9298059818845317169180) (lf 13221568645) (lf 13221568645)) (node (lf 35737953558581) (lf 16846225512) (lf 35737953558581) (lf 35737953558581)) (node (lf 8523604055) (lf 129754720993336) (lf 8523604055) (lf 8523604055)) (lf 3522881)) (node (node (lf 1543675923) (lf 123159664394326) (lf 1543675923) (lf 1543675923)) (node (lf 11806208975238779568160) (lf 130851011411976) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 6912794663) (lf 3359103)) (node (node (lf 101715094462613) (lf 1144014369366474806) (lf 101715094462613) (lf 101715094462613)) (node (lf 15772262603) (lf 7305739396888977145876) (lf 15772262603) (lf 15772262603)) (lf 13724904574675183108148) (lf 14362001475)) (node (node (lf 1941675) (lf 1044920335768289302) (lf 1941675) (lf 1941675)) (node (lf 990909030104334484) (lf 1099009158747635744) (lf 990909030104334484) (lf 990909030104334484)) (lf 9445872513899808129212) (lf 702645107438092312))) (node (node (node (lf 11208302727) (lf 17046683688) (lf 11208302727) (lf 11208302727)) (node (lf 516157) (lf 8781280757807751200776) (lf 516157) (lf 516157)) (node (lf 123709958095056) (lf 130855037943876) (lf 123709958095056) (lf 123709958095056)) (lf 3391829)) (node (node (lf 99516071190675) (lf 1135006070465789992) (lf 99516071190675) (lf 99516071190675)) (node (lf 97926681115941660810297348) (lf 8781478918390379118604) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15638241481) (lf 89620398735384)) (node (node (lf 846763051944411276) (lf 1144026463994478656) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 114912724033677) (lf 91269531746326) (lf 114912724033677) (lf 114912724033677)) (lf 13798732086116386390070) (lf 123158389325864)) (node (node (lf 16308936883) (lf 747687708499165220) (lf 16308936883) (lf 16308936883)) (node (lf 1108007568553853078) (lf 9002902910864219226148) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 9408965512754617893054) (lf 810731499300388888))) (node (node (node (lf 13490004101) (lf 117659824472116) (lf 13490004101) (lf 13490004101)) (node (lf 1564827) (lf 1098953083653980168) (lf 1564827) (lf 1564827)) (node (lf 1892515) (lf 8781695128555888640080) (lf 1892515) (lf 1892515)) (lf 3490145)) (node (node (lf 7822230220957683957892) (lf 100059853537326) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1035937878814244998) (lf 90169483231246) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 15906676941) (lf 918841536836894748)) (node (node (lf 88255274414891845003001860) (lf 2056219) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5436448841) (lf 936839987327189024) (lf 5436448841) (lf 5436448841)) (lf 16577896633) (lf 112155286855744)) (node (node (lf 101716973625493) (lf 11141341222) (lf 101716973625493) (lf 101716973625493)) (node (lf 2056403) (lf 1153022670817132582) (lf 2056403) (lf 2056403)) (lf 3178765) (lf 1134990677303099416)))) (node (node (node (node (lf 7158066364012550996100) (lf 1008892084880736284) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101717107859607) (lf 1044943975603830854) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832804045) (lf 1153029269094957112) (lf 14832804045) (lf 14832804045)) (lf 3457327)) (node (node (lf 1171471) (lf 123158724870216) (lf 1171471) (lf 1171471)) (node (lf 16980091037) (lf 8560117987306438590472) (lf 16980091037) (lf 16980091037)) (lf 15906676901) (lf 3252619)) (node (node (lf 13745439023113) (lf 1144013269854847028) (lf 13745439023113) (lf 13745439023113)) (node (lf 128106595147913) (lf 1044916484389994516) (lf 128106595147913) (lf 128106595147913)) (lf 202317522370640) (lf 548928)) (node (node (lf 57728185999399) (lf 828747553117241358) (lf 57728185999399) (lf 57728185999399)) (node (lf 64327135158341) (lf 140750776483872) (lf 64327135158341) (lf 64327135158341)) (lf 2056427) (lf 1008922871206674499))) (node (node (node (lf 13221798021) (lf 9298077833243826683932) (lf 13221798021) (lf 13221798021)) (node (lf 35737953558553) (lf 16846274670) (lf 35737953558553) (lf 35737953558553)) (node (lf 17114587351) (lf 17181376568) (lf 17114587351) (lf 17114587351)) (lf 3293509)) (node (node (lf 12013723795) (lf 139653010145376) (lf 12013723795) (lf 12013723795)) (node (lf 1597507) (lf 8707908112678497615880) (lf 1597507) (lf 1597507)) (lf 15638257831) (lf 3473791)) (node (node (lf 101165338640532) (lf 9298059833138968330294) (lf 101165338640532) (lf 101165338640532)) (node (lf 1679437) (lf 114359142055956) (lf 1679437) (lf 1679437)) (lf 16980549861) (lf 15033983072)) (node (node (lf 1548429) (lf 91269867290656) (lf 1548429) (lf 1548429)) (node (lf 1098999269653250196) (lf 8560036937906308562980) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 14093884496544902529086) (lf 10200875032))) (node (node (node (lf 13355835527) (lf 13422362670) (lf 13355835527) (lf 13355835527)) (node (lf 1007677) (lf 8559955857719852957704) (lf 1007677) (lf 1007677)) (node (lf 140752589652176) (lf 114362497499206) (lf 140752589652176) (lf 140752589652176)) (lf 3408215)) (node (node (lf 86321931657349) (lf 109955995140136) (lf 86321931657349) (lf 86321931657349)) (node (lf 117111478853765) (lf 8707800028486463782924) (lf 117111478853765) (lf 117111478853765)) (lf 16040960235) (lf 1008913529116033048)) (node (node (lf 8117414155484147122316) (lf 1135024762163740736) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8117504253868195217548) (lf 8781478923887937257494) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 17114783975) (lf 98966985769012)) (node (node (lf 8929043885775664726162) (lf 891802896575283236) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 778315) (lf 130852890460196) (lf 778315) (lf 778315)) (lf 17249050849) (lf 963853888912687128))) (node (node (node (lf 1006739467) (lf 12214337590) (lf 1006739467) (lf 1006739467)) (node (lf 2056371) (lf 90169080578056) (lf 2056371) (lf 2056371)) (node (lf 1990819) (lf 130857453863016) (lf 1990819) (lf 1990819)) (lf 3195235)) (node (node (lf 10256632912558071889926) (lf 112155286831150) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 44535120453701) (lf 91268994875406) (lf 44535120453701) (lf 44535120453701)) (lf 909419) (lf 963877533110681628)) (node (node (lf 1026919682161262724) (lf 747682759421771784) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 794705) (lf 140748628738080) (lf 794705) (lf 794705)) (lf 17248985321) (lf 1008916280780783688)) (node (node (lf 6936804533563976614036) (lf 1130512370469748792) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9224371956932425629850) (lf 8781541983078813581350) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3424537) (lf 10469359644))))))
set_option maxRecDepth 524288 in
private def p19926 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbe20efc17303bd16e62cc85b899570a4c65542e585920b92170c2c905c10f3626383cc9b3301746804d25855e349267cc2c919f1330e2128cc29b2f0d5c1724d9584f609d41154191803e11d40c84d398a8217820c4c4af02d634e40c44d9380ae36460b781909b1f131c67842fb85960bea34cc4c319e1185625686150d323532320c4c50a1515660cf85588c2b05ac16186150c820624178820b078204526c6c219050d344e2198d128cc30f8433083ca896b067c25a8d399a72134a110c16f044213240c7419382de064a6c5c6710caf1ab432b4d89997e0aca16bc2c105ad361e0b581888ab305ac25785588d3b05bc34e46618cc21a8c334469d843e1a726c2c05f19d1360e1d386570d5a19c422241938992064a6c0c4e107fd35ce09d8d72879b0b2c03183cd05f135fe20f83b89afb12f417bc2cb00b20bda6bdc4b909b135e624783a30a6d35de0ce820f0c5212d26bac017014535ce019807c9acb359405a447988f214326b3c20d1acd35c60b7869c9adf15a411743bf826a01f21ddc3bb07ca0efa6b6c56907a90b9e16482e682b3108c0ac464388d2143231fc3f507de0f3a2acc20d031107ce321863f0ab107be0f981ef050d12d60b584b48c3311d423b801e84270b0c1098d5f1ace18643214d6b821205022adc55b0901350e18c84d88c7f19b435045e78bce18fa17dc56905f512d625a8d42832708840c94d698582009c16b463d89be14322f9c5f30c79359e0b584b7031135960df81b5050d186633686189a670fbc1ae43d785960c6c69943d587aa0fb41eb4d6380ca32926b0c39507a5329e1648ca69abf12cc1e282f09abb3534024868700da17d633685f48463015403e422f845e09cc11841e382d2078a6adc00b000e043a179c0070221082616582f2840b0824135820499bb105c353c43b08ad1a760328cdc8cff038c21183b88aab11942aa867f0d4e1a726acc3e907c60abc2e94d57970e045e0968b1c8227045c00881129a07158c6814d559aaa355c5b581a31711355e0d381a916d135565398a6d034a29a26a9cb1d170e04845a54d51817203ba6a7c41708ad353625684d29a97160422e4d498172044235ec0b901e9189e076820288bf0b2420b841905d1117622f83e308b9085e10b86bd0d46189a0aec14702b9351e0f780ee9a8b05c40d7801e9a87083c0c44d418026120234bc2c300a20bc2308c6110d131a2434b4d3f807a03c269ec16f098a120269dc4c500ae06422f9c6a70be534e628886829a6f0e9469ac6af0cb31a8c32c4c9b8b2a326a699c03705cd14a6240859d0a520ffa698c16919ae05e2355c2a5056917ae35585eb0ce211222d2c28d0b49168e20385a285ab0b0416a4d2f8d4a1902696c20f11b505d60b481748b4b16542d24b0f8252048c0978b0e8b4716542d141e383c6122c01581768c53092c30a86a50c5134ae2a685b49a530cd420283509a4334842244d27883e0b6c1af4d258b3610fc2b785d299f70a9467d4d238896348615c8d1f8cee19e431a4d1d8806111268dc599084215042dc45b7882213ac64d40f9884a16da079c0f3001603e268cc16d006a128c0fc817e9a2f00f41714d0f80c6343a68ac59b0ab6174c1f6852c9a27112c2e18d11992a19ba2ffc6a30bfd343e16583cd098e0bea686c49705c1342e24c84d89a13122c0ba4d0782de132c0c84d0584a2163a681c2af0ba134060b784bf032133fe2a4858c99fb074c1154cfb851a0ae2315c60d0c551a6635286828baf166c2eb418d82de06321acc49d06b20ba22f3c5e70d3133e6252803f05c933de336863e8c1b1a9c3064cf5897a33c22fdc0bb050d17a62f485fa8107052c04142f585960bd2678c2cb05ed32961658cf08ca732943294cf399c61aa2678c4cb05ed06560b7819499df02fc0874ced8172043a1c3c38708ad194614d815a81cf194435c866e81b30364073801e82b7108c0ad4ceb883e0eda674c2cb05f5339e66c844a99cb0b2c26582fa8d3f10641c3835e8bf31a7c2fc4ce38d721942670c5990b6d337e353863c99bb132c0c9465d8d72197266dc6010ce1336664b86708cc719e43314cd5828e335266bc63f0cda184a303c4270c0d33562148cd48ba3166c2e84cd5853e0572669c2a7055a23f2668c68f0a3d333e31186a30d5d333623384690a15332e2f786b29993140c2de86b78a421a3e35b86b90d1517b62f6868e998f325435445bd8b2e10e428185bc998b05c40b982869927165c2818c929987166414e84f90b7132ae2ca8caa998332c415b4cbf8c5e18063568600997b32c415a4cbb859a0b3c1ff4cb987260ea264ccc990a4532de063852f077120de146828b106d32d614a82869967051420a81509963325c3174caf852e038415d4cad82ba056414b80f4995710542d34ca981d2050a653c4a105cd19f630585118d4a1852287c50f08e2144231bc6c3056a17c62f886368bcb179433e8464994b1a4435f4ca3820a0502650c6bf0c3f1a4430f461b8d72186a64fc0b9003d32761ca83b89937147c2d48c998d1a325e35686aa992b1ae435b4c93854e10e42e182b919231adc35c862c8c0f051c04e829b02b917be2f78606991f0dfc15ec4310895056e0a380e302b50aee0a3815a84af0af412b82ba991b0514204828b02ca0542227c5070a41113622783db0899322e11f82a30575) (ReplayFast.packedGroup 6 0x2f02736c4cf0b19398e2148e629cd7158421f85d282b3038c0ac4e55852e3952734c3930cc9395e2b78e569ccf038c1db4e65883a32ba731c0e11cb939862ef8ce09cbf025c66a4e5d853e0aea648cc910b81396e264818e9cb301740c643a987521aba72bc1090459395607081569c0b031c7024e53882216a2728c0610319393e2b185d29c9b105c6f24e4b85563832724c29f19c1391e21e85dd08b1056e14f815a9c8b15ec1ea4e4186fe11126fdc0c7074d0d4e19a83529bf310f422c4deb8bbe37aa6d0ce410d511f264458df91bf61f247058da0875319641d44e43856a18b4720cc951c1938fe15385c09bf3222c6fc889f02ca201c14d86511bbe025444d84010852055c45080e1051a21c433186b50be2217c4268e1f84861aaa6fccdf91146222c21e85dd08b2117420c841d08360dd444c8837114216dc283885e9bf3222c1538df9113e38fc145885f109a141470f83e507c6390435486b5192a17c42e185bf056a10dc2a8823d113a0f4c08488809c3f165c21c8e0d0d761b0464b8e1e9c7f37e444f8e0b100d37e64458165100e0a6c3038ddf11321004214885f07062284282828d1bf2326a70fce1f113238ac45084151c7d387e0a28413066a199c71f88a10bbe387c6f28541113a0e4c44d4e3f9c7e16a2720c4010832106c44c88a109d616a2706c4391c1938fe2738e331bf138f6360866906f21112331c2910a6a169a1e5c663079538ee28285b681bf02540ab40d5853602540ab80d501be377c1f3806f003e351405380829c730e2c20c84569c63024c7184e3784860ad271acdaf077138ce1c584190132380a718c08b003d38be0e982029c5b150470f4e2b8716026427c8e029c530fbc1b14e27893a0b9a712ccbd0b4d38660e88e189c470ad4710ccb10b51387e14e85df083616d270ec5a90c9f193c1a74e1b866a0d3a70cc535199d385e21e85db08b1333e1488ccf0b4d3856262818e9c270dec2274e0b8536382a708cc950b85383e21e84569c1b140c2e14e0b883a377a704c0e10405381e04a8cd49c0b14bc1014373866a0dca701cd9706c53806074820299a314146684dff8d6619a42224dfd80c633b2668ccd10b8537ee403888b02c21f226fcc4eb113137de26382089beb194c1b84df38a12170a6f8c0cb02a1333e66781ea89c7170c329837281030204271833c9bdf331c6554ded81da0aea6f5c5430b6937a62a085b49bcf154c2e04de5887611626f1c41708b1198e33186c085ef131c17b464f8c9e1aca6f0c33d07fd377e04a815c9bbb0ee41da8ddb807a35726ecc06305e9375e09a8d4893c30c7c4f0424b9b8607941254c9f80b6327a6bac05b1aea04626eac43d0ba519e60fb80f285af0e8c16b46298cf208343144dd3895e134a23cc47308f1350e24b8d42839312940e44dcb8076372a251c03b094607f40bf4dd180720b8a6e7c4a5007e0ba2036c02700d9010e010804300d537360fc817e839300fc17341878392061a653c03d194d1a4601c86909b9712646e4c1f702fd370e0f28dc29b8f018c67a4dc589260b526e1c49102ed0cde19b84e48c57074c116424b8c56092a6e0c4bd09b136fe0d982869b7b015c03e43e18cb20f826d8c02f060236c40bb4dbb87c60f4a6dcc099024136de0748c9c9b6b040c0624db380aa04e403e4db18c1a1a146a64daf87da115a5f1c54907750d9e252817e86c3109c15d4187895e06840c3412186c20f9c1b340ff97c62d4a05bc0b7024203fa6d6c4491b57178c3384da9899236426d1c3b305d135de23884fa9acf12e431e455995ee368c6bb8559063e2f522acc55915ed2bee15782868ab315646b34af98c0232322acc05917b636ac57c85171b522bea026c04d0ab136ae02c8bdb06da33a42618bde9b53130c6744da781ba03126d2c48709a5368e1b58bda85af123c16b4da182ce227a6cfc037092e0b926cec1d304012f8e1e28be29b3707640624d9787de115a6bbcaf7195a359e5ed836b17a9329e1d98ca6995b016417a49e180b232b219cc3390105277e4ef89e107fd357e24a84d89abb127417240898112007a6a3c5dd08b934ae5ed8bd5060a2f72694c4c51b21342626582f8995b12f417c46b988121122356c3091ab916de2ca85b68d4b051c65644b5895e12d2351c0471aed1a461648d968427014410946818586357a33cc0511acd19de05d8d468cdb05a46844117825e045a335c5991a5518e61bc8d2882a305140a845ab8b2a16aa0bcc16902f105de0b4817682a705140a94155828a055216cc2c105b10bc616182f0830f05ac0c345bf8b2e16fa2e2c5970b8917062cb85c08b4f16542d345a98b2a16a22e1c5970b85182631c86088ccf19e433346698cf219da327c6790c9d17f633685fc8c9b1a4432646458d221912311c6a30c45178e35685e28c931ab432446658d721992312c6b90c490016352800488cb1a0423243e18cd20f82332c66507c1199e33583e08bc7199c1f040058bc600120acc14702b134ee0b78d3a81f3166407c41e3834a078a68bc2c91a2d0d6616483589a1b0b2468640c582920312296c59d0a59173e2cd85ce8ba7166c2e945d58b3617520c7c16f031d0cf6166833c82af051c0ab415f828e057a0bfc16d02fd0b8e16482e285d30b2417444e58b3e13922dac5990b6916ce2cc85b28b6316642d842f98596)) (q (ReplayFast.packedGroup 6 0x2dde0cb85e685bb151c16e4a45883e0b6c52283b495e70714103456d8a5e081a2b5c56d0ad52ba65d18bdb03362dda573cae915ce066c57948f9854a0a8c47c4d3d83ae0a1a698ca0f040d07b614a81ed1b7d344e01c82e88d13015c0c644658a6e1a242324d0981da057a673cc9719cb0a3451e456b8ad6120219bc1b1066d335e2f882b6994b32ac063852f0775277e14b89de948b0fd41ae4a3d89d6394a51ac0e907750b7616e84a6946308fc5c74a298492095a507c27b038d07c60f881c6940715742b384809403165c68949fd883638aa4fdc4931b6127de1568df293eb0abc72b435386f20d4a4f8c1631cf527b614b8e0893d70a3c6f84187808e061a4dcc2ab1371267614c899c93330a4c4cc4663805e371216bc40d0cc500b601682d693cf01546eb49e38536377a4efc4231bd91a0620d8e16809f013c340497f894225fa4edc4291ce1275e1928d9e80cb019468449d3880a27061c1844a937f0a4c20a8601192e05447028caa93771034066829302a126e621b8de6936f10f415785d2936315241dc49af812a39520acc09702b108b62b1822c935b10bc35c49a786fe269a4d5c23d04ad269e0b3844c9343112468885c0933f0a9c668499d8a8616ca4ccc41502a5261e2b0858a9303109c0ae40f989f203e22adc55f0ab525fe01e8da2822b015405c8135022925f6261850a8bcf124c2f34701823204fa2f3c02f0bcd05d6017849302e9186600a8d408bcf0b5466b817487fb05943da431d99ce16a217dc35519f1014e1278253022500c651c86190e020bec0de803100a616142f342fb85f628f425f8d29002a018469e818e85f706f425f8e9d0e020c742be83fd00ca0bec6b843fd87fa0fcc1f583f913010c764e28e9d07fa0fcc1f583f912fa26744bf899d063a0db45ed497d87e612fc4e28e9d0e020fe40d1897d059601946b8831d19d23a841e981091cfe267c1b68a0092fb1c040d18e9d12fa161451487011d3a068c4be858506de269a4c0c97d034626744bfc36f13bd25f64cf836f13f91c0601889868c3328e40de8031130e28d40d389e280a7014c4be897f032e26022f3c9eb033227ea265c5e71af1014e02981a3033a275a029c9ed0332276a018c9c909961f2401889c502de015c74a8ca5141d00c64fb8031032e014a265c031037a132c4fb819713c5132e02b82fd13920fcc1f580b3099500c60188a028997115c74c814703271c8437481650e7d014e0de89e280630fcc1fc803102722684029816f03263a541e984cb00f634244f344cb897e09440ca4053934200c4029807b00ea18646af4053837a2702018c1bd13c6132c018805300ae016402a8999135a26c40cd89b71d1a0dbc4dc44cb80621c0426589ab135e26ec10f8a3093770fcc1fc89b703363a3c4d649af82920fcc1fc810f136e066c4d681931ae20f624d5c149022226dc0cd89ad19ca05bc74a89af13620c043e48d9300ee1862265c1490afa132c088858513751c060de8031029226ac02a8111021e088c10f89bd137e132e1f983f9099609dc1e744cb87e60fe418f83ce80631c04018846908e22724003803700ee1f2426c8cf1141d09f61f983eb08ad09de24a8dc080631c040188033006a00dc1fe83eb016601dc1af89d308ce13ec4f880fb04ee09f42c185770a86132c12a49f181f609bc13b83eb04fa081c2da82550af61614265c2330996279e5078e8893a71c0401a80071b22357c4e0cea313ed1c0607d83fd04de0fac05981bd014e268403e80ad13a6279c1af89f109f63a1c0a581490c320fac6c889c1003e0fcc22b8701137e26f24e0c2cb0c7a27024f8c149029634c24f3c3f307d60fe41928e9506360f4422b816f0ab21c044df49d38292052c23d847d003d268602c8057014e06f405983fd07e60fac1fc8071148a26845ed89df137a279c18287c8934327d44df87c91342274c0cd830513e128c651a819b13ed26fe4df819b139927d64fa819b146129162c28a449d4f0fac1fc83b91b9d3a96260850c9d47278c0cd8a348cfb19f40ba4ea18292052c0b78065003d37360cd870883ef37340bf81f707713a7e00380a29d3b052c74dc05d0145269620a82930b5126864d2830513413a660a4814b0f9201dc03d801f0e03051c378ce990de21b240b387009d331c7474bc1610d99341e0328d069d1f064c1e94e8d8026005425c8e8c80ff0d3403f4d3d89be131413b827d092a3a3c69e855d0459286e2b083ce941f283c51a8301143534c6236846f003d287e24e8037064634c24e9c36b143d271625f8d5e93833a5c39089c102c21b424e0c9c513820da44e94e97828e1ba274ac14902960b2401b801e9d2717642da4e918a7216d2747c16f1d1b125413e83f909be12042c1857d0a59350e25e8d429d17347c6474e898f922722743c5850b0616d2742c4b90a153a0e4c38a0f0606286a178c03d1aa1012602482f09d030b24165832e9a630d5417246198292052c30c4327864e1362464c20f119117ce69882d480ff01fc043406b85aa17cc0354e7f843e356a335c421053219aa73ec49d09360ed273dc4091be139e62198597028a10242f1454b85920b341ae4353880a0d4a29ec53d0a96120273bc42f0866258273ac433112d39ce21185df0a8239c614f85b49c9310a47244e5d88523972737c0e104092f9e5418be70342) (ReplayFast.packedGroup 6 0x3c4a6bcc4071af127c61568df287370a3c4f841dd83ba0e6a30ac0510c293d6602d8d48863b101c18e4f5585163d52796c569079d38462198e1108910b7e2a482df1e5a0ee247dc2a7054a0a8c47d4f57880e10243824d6d821235b2689cd130e3901060bd80409cff094c73f419182de06427aacd8902a52e2606b8b889ea71c840b286e89ea310cc21788ba977f128417442f980c60be21adc35b177d34c669882e29e9f16a464b82a70c5e0ad279acf331e693d361458d229e6b2a9c79a8ab29e97119c17c4f49853216e2708ce110cdd3d1e139826904013d1607081429e8710cc1538d229e83347c12b4acd869a2b3279fc4290b713cf61538a009a130a5c6844da7872e369a79dc1c90376048279cc10f07a13cce7998c530606318a79bcf33154e3cd61808aac9e670c241878c448f47101c20187a29d8b0a347624b8987322e22798cdcf040134c601f8d309e5f101420187888a7b0a6429e85b8934310cc4d04db584a6050a6d3c1d51b4d2e260ea8db483fb33e40fe483f880e1024202883e96d32e245b441fd876e07f41da4f2d81ba007a747c84b02ca1ff2689c1650dc9300e62f8c6f06122ac25f8c88d02ca20221fec3fd0f8e058c40243fd82ce0ff25e5c49d05c12efe24e8d12808303940204afb9d1e0312540c59b03a62bea53ec42f089129ee5408bbb14fa066c0d38a7a97772a040d4819f14f529f653e81a117752a065408bbf032e068c53d4bbf97e2066454f4a8197962efc0ce8a8097bb2f74601819b034e2a32601ca7f03422ef25eecbdd156606646014d31852a00e401e8d309e5709ec13682069e53101c20288aa9e4f101c20289549d830a347608e8c9303025c4c04f25908a08f442d4f238cd211321e3c42f078d3c8621189e29e3f004400380f69d6f14ec75b4ee788423b9a78ec2a7117d3c6e6638a3c9a83224c43c828904ae18bc64b8d4111793c6624a849b0b11245e48b88869d9b108c0ae4e9d9d3a258a48bcecd0fa1237648b88dd11aa08dc4714f1788460eda78ac19717b524a606689289d573aac5c34f1389ea14fc2d94f1189ce267a787c2b1050d3c360a2880e9e1710841da4f098d760e4c2f14ac5958a0ad2628c2d318a118de31b89b89e0f0a3411b82d7196332c43554f058a923802781c29b06c1171615585c49083032c4204f01810a33520f5c28903d53bfe3168efd992a3b5277dc28d0b5114a626385289973033c65c40f9853a03e2748c29d1d213be614e8286893f127c27d4ef78ac2358277ac5630bad3bce2b78d6099af0a9c66b439b873614b2778c3b7077215141724ee388ee11f42854ccf8a6a10340678cce8b8b10dc2e24cb3996632ac0638ee29083033c4204eef852228f2665cedb19960b5a776ccbf1db53bae1228d8913d53b7676e862e9bd310846f444f38a06141c488421781fa085a212c42509e516c62a0858a89e713cc29f85b09d130abc7444ee9897a1202773c5410b613b9664a89f69dc714bc64e4edd85263b72770c1810395085e1558553042e26e2130c49902fd073e01a817e839b073c13081cc9dbf15a40848d6f1a0e0f52675cceb07ea349a76ec601192e32cc0f38caa9db70a3c20780d102a124d615182b68abf157c26c4367807e0d9a48bcedb122e090c49a4edb847208f448e4eb78a8a12022d5c415052616ac4cc4b899d6e2e2276cc3ef06bd3b5e16782c907693b561538e0c9da7001c0784ed1840600ec1004ecf8532153421085b8877b107c1b283f507791fc63f889350fea09044714ecd81fa22da675c2db19d5335e66b85c29d9710fc2eb45c58aa61712764c395083e0b6c1da4e93883e327269ec59d1a7929ce2128a6b8532150c7494a6994e629ac0cd8a689d8f150c2ec89da8f1f1e3c3c9801e9c9f0abc7274a8b951616a2762c2a705713b0e35d8e0c9d8332c415c4ea9996232aa547c41f06b92a2e1ed85c28b5718242d54a7b951629ec0d28a8e96e73aa45368b7303422e2275cc40f1d71138e21c84e29d7f10a466a81c30b713af61b48b829d77103c1458eb9819a054275bc19b16e53ad612488529d67003c00e80f09d630a4c6594eaf8a062ee254bc1d3045116ae35a85aa81370a54075809b02ad2a265448a969d5b132402e8d909d573aac0d1819d16cd3aae535819714d13aa6754819f033a29ca754cb79035229aa751c1a516cd3a860e9856304553a7627589529b53015c6d4419580ae0652684c4231a112b163168c951be5063672d8d71031a01841ea4a899512066c5624e99854608fc15b4e958516324a2b6c0c70ad91fc63f88249047e23723f8c7f1047a1f82308c6110a6d3a3e0ea80b903fd3a3614685a69d1315bc2eb4e87886e27da73fc54901d20812507c295141e07fa73dc5d90ac635642da4e71810a071a72bc275038d37ce21c8df299af335c3614e5387ca0fd41b24ba382e62e8a715cccb133138a61f18e289c2f167c0d882868a8f0a540be8547040138262a88e6c9c0b37146594df182fa151c1024ded882a0a4c0a88ccb1955379e29284ca9bbf036c075801e9baf0f8c0af4dc5997e0ae2313c2970c4d370615288668c87119c3214dbf898a36c60308d909b4709ec13682009b3f0cc41aa832e9b27075c29644cb899600b26bcc411082a20f26a0ca3d11512e8e0ea801e8eaf1dc411e875685bb13dc0be84d705b9))) (q (q (ReplayFast.packedGroup 6 0x290c4bb8487095a164c6d286850d061a1c66f85111a5e17d430a80451352262c028807f9b5227e2028c051009a062403f89b504160f0408a4049835223ac47688e911be1f6c0978c90808b12b40138d69008a012416a8393086a0cd4205866091cf00d45218a410ae6292244ec035148615ec524464191d6239c29a88cc806b00d41b184cb8f92272a25ac89d146d1226115819d1a5900d649f889d05d60d8c2cd8a37142228fc1978035091234645208525199a25140bf89a903c2132a244c48906c6167c2cd8a05096a19044fc44b580a212d24a3c59f0b3619024a2c03b1b9124fe44e8923146d227624c893f0712227426a859b0b3e142c51f816d0b3a120428185990b361e643d984eb147523164768505118924fe05584991af60d8c3e489d506de266a44ec59f0b3213ea1b1c93f113a140425d84bf06ce078417e81c906c625146e58a4313161a8e4e58a0513f204bc351489d86c622742f2435d87f60fa40de81bb06c907161fd83e906be07141ae494587d20fdc4d8493f927e0d8c44e85f3144124fe44e836313160c2450e493b91b633e225bca1d146e0c1425b4363913a0bf41fd83e9037a02cc056836319f2284450e82ff145d236e1fd83e9037a06ec1b1489d80da227446d8501098628fc491c513122706f451d48db8cc6285428981bd14252276036830f0616262c0598a2e80db28dc02dc16d0932016a022c045024e01b2241c52509051856180802c80b7167c2ce82cb1dd1010e01083091ba61ab4343811b0bea1854021805b134520ae09789ca825b04b44d44485890a1ab2011c0210046264a302c6051321183e168860f0a2628ea3f7c50312111a5e2898a088cc7167c309c59b12f9183e50e8a11147e130c28046058a2617e60de898e80db0c3c03645f3946e0c244c545e5931628741818a108aeb0ff43e88569912605844074533943a0c0450845018b3e16740b682c9094a120225bca3b143e28ba18ec38309d60c72241c1e70995115653481a703422d9a1dfc50514010b6614c841b1bd5092e06681631d62336c4d64185852a385c286417980aa00cc1df40af815e319a054c2fd005e02a2057cabd06063162054c4bb09b101fe25b8696805f06542f9802f0af2319a017c5790932125424b8185032a31640bc860f0bf2320c5f282ff005e31d405780a915c601fc58541798af2126424b817918b205d45f24195892e15e462c8579157a15e42be84d7030a30fc0bc84990aea009c1818be51ebe3224125820b198d05e624c857d0af23d8c2bc8575092a125c22a8c590582198c24c848309762f946448c8302d2065c01781e509d613a460681791a7606543058613190a15a467b89e105b2319c29884b18962179222ac501030a125c26b857d0af214cc22a87ef0c0a0f34552806902821fda3f7c455093215e47b045bf85da2ab222ac5330a02061424b84950af21fbc05984550b7e258a3f7c5010a6625540598185070215e463a46638afa15e461f4533893215f42bc8f630cc615e42be8495092e06142808db9015a14cc22e87ef048608f42df892b1ae225123f7c7ef12e20e0460c834d15a51fbe1c28c328cc715e42be849901663d8a302cc2318360c0c54e45f389ae35f22dfc38518e914ce05980ad08ba04845e08c7a8a0315e46f9418589ae15e40c285011be6252a280c18509ae15e42808df311d514062bc857d09ae12540c28501048630fa280c533133a30fc475823d1ae21402299cdf31245140649f899d1225061624b84950932135c241857d0aea12ec2bc84cf0c0a222c3f78185119a17cc11e8912830b1fbc2bc85750afa135c24c8495092e222c14684830aa220ac1218185183e310c6208bd1054e0b0429984eb09d205a471b86630c5a18ec64a85e50a0216fa415c8db046e307c6208bd109d6179a0c2c7ef0af215d42be84d70932125424b888b0906090c60f8c4318822f44160853309d613a40b486630c76179472d8bf7030a20ac1e0893a9057066425b8aa513c230aa40cc5010bc91fbe26b85630ad2222c2a888a30f92324444e46058c0a368c64184eb128e0a5404c81c68c0b078424186050be620ac40c82491ae21fba40cc5510fb6236c2b4856303a623a4476820119220a5c0b08818905708f411f87da8be7307c6208bd109d600bc2f94605840a031c7a38e6f0c0a0a8c41587c9051a381249ccc8d02ca3712415c819047a30fa302c605127225a46b8882a92d3101c64681651283180449ec671191d24ee49d85690ac625a249dc93b0ac2250249ccd71127918162a886050ad215844a08c8309d624e422a8375199118167768563087a20ac2ea84fd0c0a1f247584605851a181430485ed0d6a148451e837508aa24e2776c46b0ae235c60e9854699230a9c21b8c911d89331e63383cd1ae22d941068c0c97e7331c71f42b39dda0aca5e6c41707692f061c2838112e12a861fa83e707692a0e5e08a831542065c5484bc1979a068c0ce8bc0979b2f340cc8bf29ec730fc7b0cbe503462af2769c0111da53d7e181812718ce0f345b24d3389d6320a22ac4191a6611527aecd8b088d3d6e20b8c9c99b310542228cd91955360673e84fb0b3e360210bc1d1042d38060e9824d1c013d262a18f489e27347c2264ebf846e0ad21d4c2d70a6a0ea2750c29d1d7d399e1278ea08847108c7334df3853a) (ReplayFast.packedGroup 6 0x2a9a17dc57f015d0b563c684eb0f5907e621f82d4825b0b2416585e5025a09f40fc80ae857b142c2818ab684fb0b2c164827d154e2ab417f8ab084fb0b2c164827d060e0c34622427d85960b24624830318bd04b616582c91d05049e16582cf1e59029600c85a108f611b415e80a50832107427d86f709d60dec5d240a5857a006422e812704fa0bec0968ba108f611d428580a508f611d428582cb17360db4576800f0a061c1a052c3691755003e16482cb06520cac00e800f00f60294352857f1dad0bee0938726857b0e34093801904fa1bd420e812d0f0a11ec23a82bd03f2142c75742bd871a049c00c827d0dea1074096878508f611d4285850313a909f60a386f5071a09f2093c12705f6272415e42fb8596270c18080dd139d0af65d781f90596037401f41f9859a0b3c228845307fd00661648b93003203740fc8301175107e61658b9881bb0bf423a846d09b101fe20a864f1349006639380dd057a01fc0fc80190f420534165801d001e0b24195807b0dbe03c40668b3e80330af40fc807f0f42049c3938293082a05340a285a10b2a11ec236801d002a003c00c83890f1e10ac27d8335147a13ac35486b3147227442f78cbb1d6210b41d0866483f30374393838d174101fe0fc807e85bf140c63c407f85920b7c34682bd01ba1c9c1498415003a0054007801900fe0e243c78a3d09d61acc2f78eb1018e0eec2a4876913d61b7c03d8e81099e148a03fc2bd073a03742d0847b08da0bec03f84fb09d631c216ac2cb059e286a15ec0dd082a0af41ab82d50e4e0b243388601192e26644d2808509ce0e240904357824e0d5c3388601192e26641a689a486af037420a82bc85ab037420a82d5089610b41ab42d5824e0b2433882d505be1e221abc2cb059e112c21784330f1a286c3cc4355883e3b5a191c3930e65037606e872685f71e8403f8792822b0a9c15b40dd86fe0dd419180dd05f6106408a42fb8b4211ec23684fb029a007400781f901e20a4c17d86090d6a28f43c486db019a2c7217dc999010a0d544dd82fb0db50d5617d878881bb0dd42d0847b08da007400a800f0592006436f835509f61e3c06e84eb18a90d56164807f0f4226ec30486b5134a139c6dc432386ea0b24165807b06550bee06e82c905f60c861a58b9485f70b2456542df8c02325c6528eb081bb0d241a380dc85ab180464b8eb1074632aa0fcc2c9059e105c0c483b70a5e031c6f6418985920b3c5e6412d8b3610f465d412785922e4a08ac2cd0592152c1af84e7010a037671589a480ff0b3416482cf083e0ed4547835f0a5e139c04285aa80b7086c6c64051819e032c40e404991a2205406687d6808b1534700404382c21efa01fcba917420c145cc40359d1e214a011c35509360b841d883ad0b5a3604228838e804300fc517803506ce00842a4803506ce00840fc8a05094607246e7832306420c5c1ab8355131628dc50e8a3b004604b40d48484804300d401084a5128a0fa41fb83b903920e246e74021806a010c0e48321146e00d402181c906420c8c28080210bf21634260807e804300d40218dcf06ae0d540e483170642140402281a9148228744cb8487004220ac3564045940e01442c64043940a00d402282db062e0c84191827106ce09fc10180dd01d2189c2808049037628dc4c581a9099216642cd805b024e290450e89f9132e26d4243804280b71f743f287b70fc6159c2b282930fb21f7c78d89b8809300d402283210229011601a836704e209fc10180e90a020bec0228a3700b633fc01a80b30a020d8c0c485990b3615442b28048831300d428084c10c0901fe289899080b728dc5038cff00a3130434b4045806a02cc2808363140a166c4c5807f118a12fc0ce89f8807f00d402885010982131c01f81bd008a288a028c0510312016c2678115006901b61498cc1134901460c48051006a12941f483f71a3201b20fbc31b195907161278cfe8323115c2f0418986ea00d446d8dce80b7014401a805b064a28da02dc375127600d2028c051007e00d40de8a2300b6183c5254051807e0dd401a850105d624ec0de804509720cc201fc05106ea00d4280893b007e0c9402d84b913060da44c8403f806a0dd446d8dcf037624ec1b382c905060fec1f483f702da00fc19880a700e2020c16f411599fe0d9a01fc03506ea236c6e78367094a0b242cf83fb050a0fc41f4816d0a5200fa028c06706ea00d4280893b0a2a01fc19884c300a101fe25c8a3e807f33fc01a84a5007e0fa41fb81f680db25141dc40518a321454526403580a200d402d806d0b3e166c0de8a230a2a01fa028c06d006a045451080510a32288a08ac115146e0624028859f0c26293a028c06d06ea071402841898a2e01b208aca370a3201b601a8a2f022a01b40c480b31319062602d80b3130501b608a803500da28840c485851455062601a818909aa00d44ff84991226167c2ce816d0902064401a8a0b06ba06ec3a8834d132906460b6859d0b3e1264240800f003a006430c8035033a06444f9418986c6342c4ff827904fe12ec25f8a27091227ca036c06d022b045401a8a1c822b248c3318a3e80ff3a145124035806a01fc2cd850e80ff0da451f4035806a28ba028c59f0b32127a022c369149d00d61b18035113a239c25a8a11140a290c02281a9033e01fc4c54045940a)) (q (ReplayFast.packedGroup 6 0xb2415383d907f601ec19784cf1c1a140c35b4193801e064a093cdfb1cb9043e64a89f081532be433840a58512091415b401d814a27da00ac0a9002a0c1a00cc43d0b9d0056390846d0e4e0064057810f002a04b400e812707c607e43378c951daa10aa0fcc10f05f5007600a844308820d8c0fc874a803300641f1801c8033278c00c442b802a02bc3d386e30ce218044f18ebb0e0d07e61bf85030855043e797810f098d007600a801d0cde19ec64a85f103f23b543ad41f993e233ec3d9401d802a10c422181f9021e3d5c22585e1003907e60fc82fa88db003c236873e821f0e2408741158516045226ecaef174e0dbc5cb44c9886627da1dfc2ad077d127e5448199034e304a17fc2ff16e112265d58b9906de2bc200ec01d05962e7c1b48bb8890b00844f2447b8c0e13ea23ac40d0726033c1d4442b893e3cf21fdc0a90f910f661bc872c82bf03d40af42cd86920d1c567410f859a0b24087435797222b345d2401980321ba20fcc42b0b321222096c4330e95007623d8475003a142a087c42707f50076007873f002b00541d8846d0da21c4c39082451e82269a00ac3b108da043c2ec8357003a0054127822d03f20442087c3b1090a093c36880150762007408783d9025a00541d8801d021e11b45a743d985960b3c1ec4485876211b424282af0da2132439043d9887e15841ec44c9876211b4518871888db11b436844858762121400e80151cd604441168356890b3b1c335899d0a863acc0de820488db059c390412d825a1c621abc37f08621d14203844b0cf617c4368871906ae1c82215c401090a051c65d43b1815213243e4847b08da0b2c164807b06560e241d88f530e5a381c3a284fb1a650ec605484c90f920b24165807b06560e2419781f90bb216147a987450912050c1d88f45018e1ce4399842b0e25132616a8baf0bb21d12263c40908061bea00cc0190e8913062ec80f8896b0bb41b840e781ce1112256cd1f056d127e0b381650d95122620384050f29121620484050ded114e2a48a3488570e4c1d443b181c60ec21fdc09706bd049e165801d002a0b3c0938f3887630b241678f16875b0a7c0af43a38532080a116c1d3055e08b21d0c28d1c490d961488cbd05ad0d8e2cc8147085232ea1aeccbf02a10d5e1468e9886ab336c2264323855a384217fca7903322dfa16fc37f1eb90b5639082df051a003c16682c905fe1da4203801905aa1bb43b3842f089219c464b85a909ce0c743b18427013a0d9217fc2ff00321ba217fc2ff060e101c16a82c9059e108c19187550ea610bc2f582d68647090c12b4307801e1cfa17fc2df001e0b24167862f192e0bfc183876908460b5c3d0430785fe18d4334862f192e0b7c16a82cf080e3a34297867f089210bc3ce82d70ecd0bfe31a866905aa006400787030dfe101c53e42df85aa006400783070e061bfc203842f05fe0c1c00c86eb051a0b7c11e8934860f094c16a801d002a038418383230a5e27b40e98700860f003c05483070efd0c8e16a828d080e3a3435986b50cd217c416f8935047a29f43aa42df84a60b7c76280a908ea005419187851b220c2a191c2d5051a006400782cb059201ec7a2832b0e061bfc1c4842f063a1bda185c2af1ccd0b7e16a828d0032003c3b886ef0ede03842178f03063a1daa16ac2df059635b40fc830b05aa1d2a185c28d0032003c05482c9059e1dfc38184230eae1e8449a862f192e0b5c3b48253060f01ec7a242d585aa0c1c11b823d0e9d0c1e2198407051a24d417fc6350cd20bee1bf844a85ab10cc20381f9051a00642d0800f04a60b54746852f05f624d43168c951c7e15442f0858a85f708f438542d5859635b40fc86a90d6a17c416a82df047a1d6464a82cb059e10cc71f8551079e0f8c65786e885bf0b2c6b6871885ab24d415b82a70ee902966888444801f003c2ef80a508b90af61f9845883130f145ad400f801e351c052c38d0579003e054800f014a0e343c140a58152003c052838d0f91003e3a282bd08ba11ec23a850b08da062420e800f0c0e13ec16582df05aa31e4635836b1619062616682c905f60624177c09906bd0b7e281874a831311ec23a850b08da13ec39684eb03120b7c383418985f6115c21d82ef08ba1cb420884eb085a16540a289a50d5215fc39c8189066a0c8c33242fb814a0b2c16482bd065611ec236841909f601ec17f82fb0ef2058436d42ff8dee0bee275837b18e10b7e1bd82de85df0b2c16482bd071a0ca216ac4eb0e590af6054872681bb0dbc57f40a981520b2c16480dd057a311463180b30616317a15ec0b305790afe1b78af6857b0af4624830118dd0af618282ff18a502a617e847508da0b2c16480a909b23cca13ecd8b074d04b607e8738815f150405740a985960b240548f3705f62aca057c2c9059e3c2a054c2cb0b7e0c1c09682cb155a2ae424782d506aa1ea43ce839f057a10c417785bb025a1ea420186c504fa0dd416482cb1e6e2acc4c28989057e02bc0548d1d0bb22aec33786710efa1eb429285550cca325c14684dd0b510af63d7847b08ea0af21aac47505962ae4556830708f60b3c1aa8abb079e10fc2858ab70a4a12cc24782bf0a061b1c27f855486ab0b241658f3701522aca16ac46d05920b2c79b8ab308f60b3c1aa83b507c6108427d8ab505aa02a41e743078592) (q (ReplayFast.packedGroup 6 0x6c088451388fa11bc28b851316362c841c584fa8a63382c29886e502c21c72298c4d90d9914a614d82ba8963136425886dc8a1b11f423b850d0b9d14661538eff1c6d144620c8e0288ab11545348b7903322daa193c3270b21136626c871c8a171774280c0b308b9136626c84e9895e1d0226cc70f051a11dc2378709048613a438a82510a021c8c26c84d1186914060b7825109161cd41c6845d0bba132c3a38e37086e18b4772870c89d3090c14682a31c6e0d94316872f192a105c7238e4b0e8d134e20b8e4689970a9c3a344c78dca032c38744b7895e1b943878ccb0e8112c625786d30dc2332c36444af9c0e1b9400d800d095e03bc387841b1c8e1b343a380cb1dc6140c5a140ff81fe2f52257c5df0836379422c83f31c8e12c4387859902e205cc77c86e5001a006c1348de90b6a1cbc07b80d1095e094459c44af8e8e1cd423b816f08fe05b438a84af0ae2154c2c18b2d168a373459944b18e1e1c741218708895f11dc0068013003611fc08c8571027e16c407b448b821235ba243c6c11c1912162a08c9c89030a3c0b08eea88db10fc77b445b88b608ec11b86d688b71b4c11f875e8883003400d817302da08040ff854901e10dce1bd8372885715346db4423897a36121fdc45319f239fa1fbc1d3049a080a1ecc595081a178a1e8c2eb07220f3a197c5dd065d0f3621d85df08b10ed621782ce87630a3471082b887530bb41e4435d89ce346a08ac28b06ba04521b4c601192e32ca178c3b905e20ed21b1c10f0c590d2e169834e868f180464b8eb1196e169a197c41d1bf1011e10f8688804b00940cc80470cfa361a188c43d0a1d0c1e1bd85b680e701e4039801e80d716d41f183eb0ba633141384027804e0c34023806a860b0a747488df319c213bc0c342fb8ac626da02fc05f05e90bde26f84c3030d0bce2b18d04859f100c22442c9872610bc1e441f388320e2c22d404f809e0f140f9403980720d6c17484a10b71003e0078c9e850b003c29e4283801e2e8a13fc00f1bbd09e60078eb684ef003c2b54271801e156a136c00f1405036600780d88463003c71840d5801e03520f1c00f1a89061e0078480803f003c00f4175858612c20b4c43f0ac2173a032c06516120dac632406586d20db4583404d8726012e20683a88047008c025816900ca0084138827f13ca281424581a5009a28746a686850c1a078c4d48ca70402061c46640238096008c0b480651422358c01089e5140a06942458a1d1a9a1a143068174809b358c011404b804605a402581690046358c2678a1d0be612dc2898947147d012e6b18532804705a40328a49009608c417989f9140a01344c5802105060a14138830f1482284425080230d22071a026c98b004209fc138852f04020b2418489e5143a00940c38dc304f2182c1e68511009a26d2118c16900ca008402582c9149228144c589e513f209dc13682308593008416782c913b90b3e01081a5033e27620c8c237126904d617b83d0809705a40328a49026a12140c88179059228144fc89a903c6182c288804b041e08c62b98a42809727e42578d870096029c4d14191890a0b2450289f9136a013430b860d03c626a46538175142104d601089e500ca05a40c882c9099e0fa42cd83f7030e16341e68a1d13f6284401b8231026a0ee47138a3b0a26143c51f419180ca05a40c88059099e363c2c6419180ca06440b442c9834a066c4f74191940a272c0d2818713f228744da81250c5105a60328a49146e15fc0c88168830f061c5024169946e29240b4857900ca15fc167827f004209c4100848504f309fc13c822b140a27e41648a42859f00841388283015a27140e3416982d2262a164c197119105a651b8a4900ca05a213bc02104fe09c41008a051482068c1644169804227942bf809102d2125c26c84bf140a290452181e50d4505a6010827f04e215fc100859f07d216641fb83b5059e05a424a827709f6179419f86410bce285a167c1a3140905a61fb857f07d20ed4010827f04e208045028a41004a05a42cc859b03ca12446e1864111b21d3446b88d10c1617942988663147628fc27488188323008450289e5030f0794520406580ca0b3c51b40659492064424282fb00ca0c140c380b31315061e0cd8309004a28743318a3f0cfa061c05589a2860b066c25784d30d0a183418287c9016625ea182c19b004a19b2032ca49032215ec16784cb07e20fdc4fc80b30be6019450e42fb8b020bea0c8c19114910bee010848b090e27a2179c98b062228ba0c8c3f107d216642cd819080cb1a7403242d58b020ee2032c3d300c90b3e2c28a488597141c3f742c983ca2332136c27904fe15441158d2c832b09ec13681fe812312ec0ca84d88113003c04880888327064c5a38a6d023e2c5a0c9cb0f14b60474531405195322a7c1828a9a80930144024412d80160bca057c0af025a2b6c1a38ad8825b0d2c1a68c48815f31c4570834918a900565f888a8801f003c39f80150762003c39f812d03260c1c33786b9002a0c1c316800f0e7e0b2c17d8403015e131c3d18363065e35b422040af8326005416a82c9059e108c057432f83261c843a989ab0ed90bee183866f001e1cfc096819305f50c1e3908efd0e9507e61448e36815f02bc3824193801e005439f819307621d2a0c9c73f0e42064c00a86070596) (ReplayFast.packedGroup 6 0x1764750820d129a24244b68839054a07ea106c4d50a0a334c182890503f6208a0f4c29b02b905e6206807d8472386202ac4d5097e12f402a87c916e9015602a84bd050a16140ce8b8309aa1f2202ac4bd00aa13543e48a6e80ab161414284d5097612fc25e832f00aa08bc13f87c9170608345a440558afe161426a84bb097a05e402a81e9040a06ec0d9817b052a01f410180a707ee02fc14180830c7e04620f4c4d502f215fc2c284bb097212f423381cf03d2275c053803705ce107c64e80b309c2156425781971849138678a8c2083d307a40cb8bd917ae2ca42418bd283d3309c6148b37178e07a460b44af895e0db458044af832e0db457a432f897a12e425f8bff014e2bf4059836d17f50bde26a84cf05ee0cbc182445b8c6a19a43168c95054e10cc20384af0a290cbe6498ed5106e0a3435f8e0b120e17b44b5837f089d0c1626a888a85ef1354445832f09aa0c1417b843108b60a342038d23054a217a22dc4d511410cbe26a837f05ee228a182c4d511450bde26a84bb0972227c00cc5dd00310af6345868d192a325c545428589aa213213fc4d5110107a60f48de682ef07a4308817680e7126c270816c801b00340394279801a0bda13bc00d060902260068088801f00340074271801a0a12136c00d04fd08c6006827883eb003413b4187801a09c20b9c00d04d9036600680d882df003411840d5801a03520b6c00d030d007e006801e819b2f9c0668c0f03322afa066c1a703362a42065c2971301003638e80cb057a05b400687410e760a34203853d065d032e06586cd057a07d439d843102e61c24394824902dd032e065873b057a14f422d80cd0dc9116e204828b065f3a2c15c42bd857a032c066845a859b0dfc2038c9a857b1b340b3873b02da0af4006c32f00190af670382bc82db03340b6871d0a621bc416687468a6307d400642cd9d2a1b920b6c71d019a1b9414580cb0e8e116c64940cd819a05b2065c1f5019639940064171859a2b2a0b6c17102da02542984173813205ca190c357059a0c8229ec2a50e19127e24f8a89178a06845f54533880e37fc16b45318536071a28ac4070761143670a8e5b0b9d089e1538e42844b089c1128286894b12944a244cb853e3cfa256c2d300fd010e3fe8043109512661458d20892710fc24942178476085a249c1091de505ce14e81728917094424544858842121223fc1611d7508b6127822c808b0a6402242fb8bba0bea0e7c499039d0cde278833688fb2f2c698447b837a3cea0f6c02103d911de11a8bba88df094c78241db83b614b2220c5d91bd10e862568448804f124c01340258922009215ec2bd0e390c9e11b81d103d50a86127820082e705c40b681728453150c66141fb851624e20fac2d9019505ce27c81c682df3d044e9411184a23b7a066c47d08de381c23d401b85260594009c23d056d003600681fb045100360fd81110dca05cc2a880cb049e033437086d505463a5c065824f046a0a2c006801b00261364078852f02dd03360b9855103f60444372874102c2032c1278235001a006c00980f102de14bc0fa85811bda14c415080cc82e707ec3728e97064e07ec08886e502e61d02150c43b0a1905ce065824f046a0a2c006801b002603c40b7852f03ea160426c8a5114a60a84662416f819605cc0b6820704d205bc065824f0741004e065843b0026105c1ca8549193a33b41e9432782221b9414580cb049e158419383a119261ec21d0c415046a05c40b683a10ee60a8c1d88f55052a139c73843a1846a0a54298432783f60af674b86e483f71b9414581fb0196094c26587470e820e8476141fb822210ec2ee85610a1905be2ee8e6a8223044421e800d003605cc0b680cb0bba05bc2e981fb057a15dc6f180f1052a081a15ec1fb0453032c14a844083f704442ee843d02de006c0098e4f0232166c11480cb04a611dc237845d028204fc0fd8326845333141f582bc82df032c00d80130bba10f4727811902de094c280814082df09a406585dd087a003400d817302da11040b78577040e378c078416f8bba10f428641118e8e1b940888741046a032c14582a702de08a41d086ba82df1b94088816f0e810e8620a817302da325c2d3852f052a0802115c38b0a2105be11a80cb02de05cc0b68735086e0e841158f470e1a14bc6f789f687431c5411e8708845315442e084370e6904463a086e50222032c1298747054e10540b9816d052a080429783a08223032c23b816f0026006c23f81730a2a15c4127844104d2044411445158dca3a5c28a4531854e14c2066c17302da031c06682070a921e9228ac0cb0a2a1b94145873509961d1c15b862d192a26e438a4531851605cc0b6841509b215b408a451582de093c299822e8a270a540e344e983a2333a26ccea9056d131e1458d891d7512de2ed89da875b10a41d644b1871a353a257c5c30a2a112a22dcd130e75045e08b8a9d0256297208bc11702522ce2067c0cf024604a458840cf94ba047453240cb9c1613a429884d9095e11bc006801b08fe03bc22d854f0962032c25b87648197131c06780cb0df1131e59285350e5d116e00d84d9001a03bc22d84d9098e1b3222dc4171c8e3b8c29884af164e2c8c22d8513163d116e298816d1626105c26c816f0b0a15fc2bc8b17193a2c9422d853303ca08bc3ae45338026))))) (q (q (q (ReplayFast.packedGroup 6 0x3b220bac2bf009610240ad82c7058a39e449e415b80960afc0b2871e824f0afc0258edb01a2180c32c8174823b031c24240e7871233aa070c2db07122a841af40df9a6a0eaa04ec0e117123954044810700de04f2025c6e701ce0afc025809d023a037c14b8f210e2209fc398411d823a1cc413f86cf01c21c4208ec0e30d9d02762418597080e10cc16382c50591012e02586e701ce0afc04e87ab06420a7c21982c1058a10141c18127088a09943cd409d8e86056c07382bf0dce083c04e8e5f023905d616082c708060e9a08ec2a7018e10cc2cb82c1058e0b1413e811d080a111433786710cca19241a784e7099625fc506411d8db2059c0ba844d0f0e19ec08e85f1014a1d8213ec3790e55027607382bf0dce02743bb8405053e10cc16082c50706049c222877b04cb19c4324835d069d02763738cd5013a1b9a107ce5d0dcd05d616082c7080609f4167415b81ce0afc37384330b2e0b043a18e5d02b6397c063873102ea28341324159851212a208ec429072a153407683b881cf1b9c02581590e921c7c3a1820f0e7a039c1c182ba81cf101c39b872b01ce09a44c040e78862158421f85d709fa0dfc073811c85bf10c46d6415982b217643a441598e921cdc4ed8e49053e37a40ac835b19a9049e20282c1058a049c7808350824f0b04163864b0cb2049a0acc53909360b04161816904f2311208ec2c3058a0dfc1b8404b80961b9a04bc5fd0d42155a025c11d0ca204740258159012e0afc3988e5d19aa031c04282c1058e0e9c32d864d0c721caa04bc20f012e1e7c205879082b31cc43a180951caa12da04bc403080a1e1a025c11d084e056404b8caf19aa3c0c0638743058e1cc4025871084ff103420e426585820b1c162840307c10476367811d0dcd097e16382c508920994337825f04ba199208ec2bf085e047438f82df0e620bdc0b3842f04fe10143a18e5f0e550bde4ef871085bf059c16382c50b2a101c164c9c71b5909fe144824504cb0b1c16283a104c609946d6411d841e047439e4175853e10a401c83ad007a25fc174849d0995047616f82c1023a283416f811d073a0f04161817514320c5c4c282c9138d05d616f811d04c60bdc21b82c302ea09fc18c835514650b2620182c1058e0b0c0918129070e0b221aac40305820b1c28b8e110b8604a41aa86ba84ff0b0c50c417594320c6c4c2411d880610dc2cb82c1058e0b1413f81750caa0e9c08e8dac862f01647a583d685ef100c16f84370b2e0b041638447062e09fc0ba865505ed0c5e1608a0d145a0b0c24383171431121e22382df080610dc1e082c1058e0b0c50c8d83023a37644d9444785be100c21b84470cde271c13f41cf849e073a16fc20f05be1cf4241c1670e3d0bde08e83a685bf1b9c16f87430e92103410782c705861cf4217841d076a1c44337865d079203ec07e822d0e2d0b7e16082c708520a7c15f842f08060b7c24342bf841e1cf213fc2c7058a165c21b8664841f083c38f4175858e0b0c0ba420f9c16120c13f845d0bbe0afc3a4820f05ee1bca107c145054e138420a820e89c31e0417bc37d05ed12de206841d0e2109fe13f837507160bdc3cb448384fe10f42ee81f30e550bde21c82c3058a0bda20ec2c1058e0b5c29a8d3687c30f841d342bb85820b14241427f857e0b041628725070209fc241874284ff09fc37382bb1ce61cc215dc27f0dce0a7c20e82bb018e057404282bf0e4a0e0416082c7058a102c1a886470c96325432c8ed507561d2429784b684ff0cfc15f814d082609fc0a284e10e920a9c107c597058e0b1421c820e89c70a9c24044e18d021d0a26dc29d1cc109fe16082c50e4a1cac373838104fd0afe38f838d07461d2422e85df0e860a3415f872b097728f4257cefd0d510afe1c6845d0bbe1d0c1d187490b2e1c7c16382c5057e10b476a86bb1c161b9c0a284150bc5123e146837b091d12a62818cd6891f141c2db448d82c2131a243cdfb0575120e146841109d63872232c1d3049a27d21fbc37b09c505d60ba865f07910e8e1c68d46870f197c1aac657074d0cbe27384ca86431e2c72f86fc85ef3b542818df4857f10641c3428589d6269213fc4eb00fd083e333848683f70a642a18e7a83cf3b3c2a68af2839f074c1d14175858a0b1c2f14171883616e20b5cf47152d0376190817081a70d544dd4055855e3b2c096402d98ca0f145b14003850a135425d84bf097212a42c2857f00aa0b0c0fd83f700062fbc61e8b39187205ac292802d1836034c18280a706de2c0a016c16b091e00b431d84ff02e9034e1b381bd0392078461b839d091a136c23240038b0a15fc1fb84d5097612fc25c81cf180e302c59885250906079c5fc80dd03760d9c0de81c915a206e4602839d005238bc24684db0a6e09fc34a869b048205d42f4800301a503766038bbd03462a3405380dc839f161425c8197039e0c1417b80a7057d073e0ce85850afe0fdc25d81cf15762974241820f154e0cbc13f41cf8afe161426a81cf037238bc13f8183047a23f21fbc4bb097e302461d8c87032e06741078be107ee2ae2197c32f06cd0fde13f81cf065f06e47174305860a2a740cc8bc8860b065c0ce8a7e83f7135425c81fb0f922eaa17bcc39032e2f7a130c01f01de03d40468ecc83f7031c26a87c903f5083601d826083f715fc26a82f70bbe) (ReplayFast.packedGroup 6 0x10bc224867b0be2059c5148856847708ec13141cf8a86073a120c24106b50dc62a983ca84c7026c28f82631cee25842028383088a19c419a8c971c0e3c844b2895d147a0e4c1cc4263813610cc2028383112211143378671192a338c2cb83350a0616f470683710786098c2f1451f912e026c7a8840507fa0dfc225866f192a132442e45159972223a26bc24509ad13a6151888289b3102405b44d7847e2452265c80913d621ca11dc40502ce02da099c23b02650f461e8837087b728a41ed44879c962122226c7cb02c62022215c4330039028e0d780a28853130c0b643a785260e9a1edc855050a1ff21d3c29110010e8621889d2870f140c435429982c610aa069c16301a5038620f80e083cf0a640f340278332009a0c6c3870319045e08b8530862f176418b41f1852a07c21cfc28909ad0da6149836880d71764035435385161362197c2ad19a1006e151801a8093046c02442c7854a218213fc2a5054e21aa08ec407051a0e8204dc37f013503ae20484051049026e13f811d01d6026c43082c710d509fe42e811d81d609fc08e8f29065e101420483db06ba20242a08f1109950cbe20288ac823b09fc04d811d065e09fc075809b054a230417588ac865f09fc075809b023a22b421889c10a0e049c33a8289051617b443e88130a3e150c197427f84fe1014446427f813603ac73a844b0cde32540c2c9f1112d03ae075809b030a218413f8f29090e22aa13fc7cb08c6220c7898c8a830b03ac04d818506a609fc43443538f82118c2ec885b1cd60a8c11f82690882218c263844d0ffe19ec76385f1032221620c2c0eb013606141a982a5080a0bac647867b0be228a442a4353854a1f4c175c4eb0a290616075809b08c610c4202844b030a19ec2f88a29191621220c2c44b0cf617c433a85ed0f8a064428381270f86147c14584e70f6a10a47a440eb81d6026c7938431111a22542ca8335089619c464b864909d628f4142821106a6386c2d1825d100a21bc04285e31a120e7c44740eb81d621720afc5d902d103ae231815e81b7051c157856f087e3a240e98a8101d6036c0c281e3098a04341d3425b900a27ac437415f911a026c2188405089619bc67183350a0e0dc4175829d087e096c21480950ac229ac0af425b88621014225866f0f8e21fc28382a90cea17b433886010c3620144f5886f0a3e139c767888f1d72096c0e581831095121e218828d024d026e04d816707fa1f2c3e08e07090e1f4a04dc5551e4e2174218809b052f007444b409b8aaa0ff444a809b1e42223a04dc43f0ac210c4299886f01360a5c4f1809509d2055a2aace0707f915366308c770602313a2a5cb851d7a2e3229ec57b07a514e6088818c896f10fc692850c870f341c110821f07a90cee01b82e88647101425b41078a0a0c8a044ce1703b20222081c103020e0d5c31f838682bf0f541e78d5b072a057a041c1af01050c16182833b034606745de4305860a2fba0cfcb690a72067c751453996d6065c5bc453797b614dc0d28197180114de616819b17d914c66ab8a708a13119c6bb44ff829217ea278c407080a1fea19dc305151902260d8801f067602221bcc379066113a61f283ab1bfa0f3a270c4310421022600f8089010502360d7808c89af0a441478832896f0e0c1df44b3852616da215c2cf19b626ea210c421085512a6499893105a624ba13ec29304f9126e1bf8f2289170a3418e44878a0e012a23ec2e1094211f2138c4e504e1120e1ca83cf00c63582027c4b3009d118e21f85d91c9d000600085f688c3101c204883288b71024201880a888f0f4c1e781070d310ce626683a4811f0ce4047801e8393072471381c6884f13ac77d436d86da2eaa04dc24f0135107623485d307c33a942ea409b855e15bc14d814701362a0431581af02170434085801e87af0a24281824519ad0f2631a866913a50f066b68d6309150eae1f28dba83e309ec0f843a783a608ca1d2c4f709e205b219cc339003d0e6612e83d8870f078c041415f87ca0e640af437989aa135c0b6433983c60ce21b9c017073237820c8c28903210d5e083835686bf25544a782d712310d76201840511490d6e0c1821486af040c00f434f869e1322046c08d01060f9c0f44355847613a21a8ce3d09910d3e6888d1c8643004400380f486330a746f443179be6061a17bc1d9046509de2ec827685bf0d7428f42c98812101441d42c7880a02da162c4f509de05b2161c28919250b062838372857f139c72942bb86122e620dcc1b303720a1a002ced5117500060008004856f0fb46bf40dd81ba0d5a13fc28d04f9097e218812684230a4418e420383a626fa0baccb11479056e1be84d1089d049e1528d22823b142479e40b786fe140c79e409788b63b12025c28d0b6d0006025815b057e10240a282c7058a000439b811d0e86165416f400180961c7c0ba815b057e10242318001058e1184161842f135a097c33786710cba18041e483c7191a084404b80b6823b056c02582bf0812049c647804b0e3e0afc3388601023a3232093c1750e9217640ad8731024e1c4414c82bf040610c416742038e3e05d43a48d250e2e0a8c0ad81270e22012c14582bf08120b0416386710cf6180432b85f1191a0e9415b80c70a5e08d410182731cd509f6218831c84cb0a7407c82e1179612842d9420f8a92)) (q (ReplayFast.packedGroup 6 0x8a40bf88dd0a0630e20bfccc301f215cc29f8581053a026427c8229087205fc0e388670a060ab44fb8ca1035505fe251817f00ea050a1e5c045079208a43fa87e90fda0a9c4f886c30be207e43f043c9808a03e42ec88be878726042b443ad81e6210458b43a1848a0584414437186e204bc0928a6686e32a8c0918b5e869709446b54345871229121a0c07b071202d2135c2b50d560a9c48842598bb2109422085411dce09ac1348d1509da061c0b685d10972161a0f5c3810695073e209848082ab0d141a08343189902a62e2865304b10116454889303d6011405488bc808b224c0f580b71c0e0dc4407885304860a2c20981450b2e219c1a388790222073c02288b7018e22c4743843707261aec30085e302aa0d041a2899e86e3381c407828b044d0d6e15386368583121445b4279858233cc77741eb912607ac13c41ab83563b846ca43559e3213ea1a3c853047a221a18ec4111c450c5e1578ef4859301bc00f427990ce123c45e41eb83d622fa12ec25300f632a20f5ce07016e0b2443388f90bb20c646f9829d016e221c40788b106f6096c43c80d1046e07ac45b815f1cd6158423c8275096e214c0c1825d04ce04dc598426787aa0eac13c8ce084bb162c2c78b2f17da128c6b380b1038d096e2ec806b0a86094c4ce81bd1e8d07ae2ec850706f60cd44078413063222c4786829d01a208dc0e8825b006a060c12e86210d1607ac29785b309ce13bc28e8317099e161a12ec61b04ba099c0e542c98bb20a742b18d031ab233846b382f2858b0abc67e862b1b7e175a159c0d701ca007a155c63d1a0509b61f284ef058a16bc18b852c84b70a2c11b82b3116102de3e8825b016d098e19a850307ed097621a8e6884b71f1c12d87cb051a28f43548c9504ba3b543ea425d851a28f4358864d09d6104421e85dd1bc61f341bd8e1b05a60e8c3e4425b8f8e1f4c3e586810836382c2ef8de506321ed40a284130faa1f3c3e683351daa10e42cb8f0884b310d419a8377096909063db82430f71004e152801284770a4c1a340b78fa202dc10bc5df175d05de6e781c682e313d40b84163866612f41954159892a13ec2388d5e816f1f4c3e887cb016e0bec3e3828d147a1ad42f887c5126a08f43df40fd8ac2006205bc7d50fa61f1c3e580a9851a12ea04bc097015202dc76380fd016f02dc03f809b04b6229c217888d09d2220c11f811d115503b67458934815302a405b809700fe026c08985d9114e03b45b240fd816e026c089809700fe11342ec88a701da2d3a069c49102ed02a605b807f0152220c43988ab06aa034a076c0fd110502a603f809b107e113405440b780fe096c07680b7012e3b1c03f809b114e22344558f2914fa19ec2f88cfb10c103b605b807f0136229c4398e07115611d4069cf21114902de03f844d016e025c0fd807f101201fc04d8409015102de03f8809107e026c03f88a714fa19c430084cb04b222aa054c8a714fa19c430084ca812f01fc456807f013610cc04b80a9016e059c0b18951126220bc10b823b1cba24641c980ed129d02de03f809b01a6097449884d9105a056405b84030481056621984d702b2245212ec4330556154c11d83dd134109064ef894281a72544703825c815301fc12d80970152090403f888d04c6034c1ae8a7d0cf617c4514884e84c701fc439843307ad02a6131809700fe09b40e780c70592202453e80a9111909b613682c988122022136c809111a138c439426380fe026c4a8825d859202da04bc07f012e096e0b3888c812f01fc45580971119096614a81f4848301fc04d88a6847726e407e8370840727c447f41f5849e080a0cac2ed125d04ce645888880ff04cc03f809b032a025466a81f4832b059c0ca41f583ea10142178167089219c464b8a29084e21520fac167080a10c44e98671192e07d4213890e83eb33ec45c41e7807613fc00f419588620f22099c23b00fe059c09985d9175d04ce03f8167080a026c099842f089219c433d8c970be20f6a0c5c2a505d504ce0b38431091622e2069c1d301da079c684407f80fe034c04d83fd13be10147038891111e22542178393070611143388c97147a097418e40d380fe0ff404d8f211c0e21bc448888f08ea225203fc07f0266034c04d823b080a224421784490cde19c43128c971d8e225443f80fd10ba28f412c884b05520902069c07f01a505f60d98194828f16145ee406b852a166c2ec8543133a37cc277806a81a708ec04d8113080a2244217887f089203f43388b4f192e1764069413380fe026c12d8891012a101421784490ce617fc437835b075a031c43f80fd026501fe131807f04760abc2cd829503a6051c14381af02fa093c116830b03fe36c40c5826c82fb0254157859b052a074c0a38287035e385c0be81f5049e18ac67e8db1031613141368dd70bad0c7619a83d880ff098c11d809b00fe08ec0fd8405085e11243388c9701a72254142880480ff20c403f81fb12bd01fe1c182850526034c27586b3063a25642f783df1d6201fc06382d117c50e666ac89e284c708ec04d826311220a6c202842f089219c432b886f06b6110473d852f0a290d6e202842f089219c464b8eef1129098e04d825b880a098c21784490ce2180412d4263874210143388601106227ac48d40a584fe029211dc23b04c6026c20281671176) (ReplayFast.packedGroup 6 0x26746f983e304e613bc13681870b1212e42e740eb845203ac42e87ff10c20a2c1c181e71e8621aa0f3c2530bb207ec7928b8e82b721643e081d903be0ff404b885d0ffe21a40ad8863083e2114514862f0c6a0da433489ad10c9077e114809683b3181c04b41cf819615d20dfc52b03bd06ce2688520834326644d28085057d066612785630589064e1bf815c831f10244a0415d82ca3d3207ac28b02ca03d20adc431053103d620480a3886202361bf812681130e0c6ff842680af101c7458cfa808b1524749403b88121262018c89310f2004c45e8dc100620a2401d8045056a0d9431786330c0e325c2f6805680770a2401882430c0e00ea022c0310c0e0a2415c862f192e0b5c31985ed008a214a02bc035008b219c458880f134a32ac273852f068a056c44f403b806a207c76e82b8806700cc5438be903422f0a018c0310026011412380571256249c48e892d051a104401d8f4e80af00c402b8045048e004c45e88a9052210442d486b50be209ac4494057808a091c0098e9d051209ac3178c9700ae0b5c275897312de3c841614057808a091c009822712e901565578ac106022aaa019c0330336069c54a4033982206645614031806201540dd8045048e046c056859b002600cc04a81bf012606d402b8d01097e0044030818f01de064c2c2805b07e6393a02bc11b0aea3aac2c282fe80ab00c42cd8045023602b40098095037e06d40dd85750066115402a831900b6095202ac9cd12f2069c4de403383b2073a018c04500aa22a400988bd09d615a4019811b00620224022811b0026091c0e78ad505363c840ab820d0642340454180b313ae015c61740898afa16141cc8254806701141238031002600cc45e88a909d630da02bc349183900ce022811b04aa0abc2b1803300aa15a414d8f2113c6055c1f183211a52175a019c0330156011408d82550ac60abc018859b00aa15a414d8f2113c602340ab83e507c6356419085d70b02015c0d981e680af0c840e3827b036208cc29686bd1a9200f41e784a7085101560098045048e350201dc4eb125500ce022811b04aa00ec05380331a0e34ec18b83e303d215d402b84dc806700ec022811b04aa158c15780550ad20a6c7908157006603d435e82f680ab01540188219002602240ec403b808a046c12a82af0062166c0ae8569016a0a6c79081570642028c0e384ff007609820aec2ab1a0e0cc444f815d18050aae009805503b200c422a821986ce037445441d991e213ac4774055808a046c12a8563055e00c42cd8013039e015405982ab147229d45d881a1034e2dec5b6821903710156022811b04aa158c1578055058215a414d8f2113c6055c1f1803301ea1af42eb81d91a7608ca160c03100ae2e9202ac013008a073c08d82550ac60abc0188055055715a414d8f2113c6055c1f183210bae34a415540558062004c1608d0706620152027c525009d0b060098045039e00c422a836706660152155cab518fa0684602424790f20914449417f88f2190c2a7415d870222a203bc37d18e1015618e88a906ee31c2004c0091d3d00c60098055008a142408d8255006218f418b407180ee01c400f40318026142402a80450236095415585850b3607040db84e7039e00c402d81bd07c605742ba845501660226574805786f622a202ac4e7002607040de80450a12046c0e7824702fe357c24a84fb09be01546818169031e245c0898b5516be2d440cc8a63014e0c7c1604055808a046c02a8d010022001c02b811706423c840774055808a004c0e78247023601547908575170d01562bc80450026073c123803102360224053831f00ee01c402a81570aea0eb202ac0f30d7a278c02a83ab122e2d7c160cae506de2d62044c04500260c140e74055855e08bc02a808882ff004c28482c702fe0aac0c7417f858e011400984e7039e091c0de811b036e07042cd8a7b02fe02cc0cf85370ad2278c0ab83e3064200cc72782610d7a13fc16085cd09be0d52160c16905810b1e00981bd0a12011408d84e7039e0b1c0bf8d9100ae3c8418c4247848e092448e431d92d624144b3848f129105fe790817e858f06f408d81c1058e3644190805702ae0c662ba8d54858f046c0de81b70382166c53d80b3033e14dc2b4887902ae07a4123832100660f941f182610d7a13fc15785cb0b920f4c160c91716be145c5ae41cf91e2238c46a88ef118e0a941468245063905fe2ba819e822b02e469f4013802605fc08a829d09e6143c1e18baa822b1304009c2c7039e05fc08a811b0a86276c2ba8319110e203c449886710a622c4145847f197e004a08ac17f02360b1c3f885d91c0e15d4449880f115222fc44383a108260a2c08a835b018e0b02163c1cf0a860a740e9824f0402151c768817f1c0e0b1c75a8892858f046c2ba829d037a06ec68d8b8b15920ba45c0834d058e20f21d0c893101e22c478e848c858f254c16383c882ef2f2c0bb408181020ffa0e7c893039e05fc70382c3854e0f541618161074220a41448ac485870b0c74a882887ab0f5448541cf912605fc14e81cf088222c4454887910ce102c15284811c0e203a0e7c17f12e624b448882a51c0e073c42143d5904e073c47a43cb854a12321e4c48d12dd0eb608d80f3075a2c5c494882883570414080816e82ff0f2402283cb0b76143c66180f90b02))) (q (q (ReplayFast.packedGroup 6 0x39c43f88910472060c2b0853902be2fdc59a8479026e099a083c85d08120d42046c001011a061a07cc5070812111433a85ed0366212a073c409028a0e4c2228a471b550396447888d071e222c1328c508147023404c800102ca1024075837f089619c433d8601192e17c46468edb02a2031c431885b083e039c12c82510146217c43482ed047632ac1c881a10a5e0b440c9408d8862000414581650812023407240ed8bb2158c1798d5909aa09da072c40901d60dfc430844b042219c44348601053a3b6c2208862814721942498862812b080c4ab40858ac2111c0b440298512387a00dc3fb08f90006000801b135e381c303802910de2254270888c8053006c00080950536055c06389e30802181c3288e07135e03540148289020e0e0c12f8651026500a6075887b031621ca00dc805003600a400d84051012130400d84051012110c66180f91a72116a00dc0010036011614480a30ffd006e000880101ca006c21782a5008a00a40428810808b006c11488090646096c4094001808a000470389af01da21bc44a888d10ba0a442758507059903b600080451c0e02544d786510536055c06389e308020f8c06a80ed020e04cc0a9817f0696123c45c417f886206a20a9c383085e054c22281a90cea09442b183170bda05fc7368e1283530e0c22280890cf606a44444153885e0e0c0c8804b06a22302099c86310d20b5c29a804d0d5e2194311834b064e216a083c8ab10c222940268f07114e0d2c44140ed90e621ec24780ea800320140838153101a15843ff82a5008a2fc4000848f10220a740af85d908c611e46f9813304ce074411b80ed01f618b4312821503063a3a000c0011001054e0228bf1020e06fc0a9842f070610143ff848f1022176422286750cf617b42f88e1301da133c1798802837f10bc044825b1021041e4028813008a2fc41c181071daa1b043348405088906a62f880ec808b181c402860708860cfc022828d0ffe141c01a837f0862101c22286750cf617b42f8844f03661aac0d48807071201ec5584089882202220dcc40b03d506b60678b1c82ef37440bb40ed851206b2010c0210371032604b80c880ff078403f40e583c20002061c0c3037d006e0f0801a812f046c04b40d382920dca015c02b01a501162218045002a059444a80f90bb200760b2837f08622174204801d01d90116221801501ca0a7427c87ff01f2346c2ec804483cf0cac2118332801b0034651801e83bf077c438407d81a201f20efc8071142226c3e48cca83b3090c11b884883970a9443441ad85463afa0c9c6750c8a19bc32e83c71c120c4a0c8c507070d061e204827f0862064a0adc4311c81054e4378165100105460b28190826721fc0b2880281db03b444b4107886639d4076c1651025039644a8165102101e60728079028500ee0f0803a81b70e2469340cb890e215a064c409080a1eea04ec2db07120ca203fc001007601fc2178443039e155427887c70fa602243e5407f82ce110c0e7807f1119021e23584670ae100ee00080eb010e00ec3e382a5085e061c3e94085851a348201dc08503b210bc0148a7d0cf617c41528cfb00762042042c09703b2118453e8895100a19c433a824b0526180464b8645111e05440a985a90b4e031c04284e70a5e0ef442582d105b6222c1c2806909a20c52043c0eb03be021c3e380f50f69021e4ef87cd0806041c76387d480d701d416440458862204c405837f069d00a620384091021000600080eb0052224445382a5008a01ac45c82eb02ca26bc406406b84a60e0c20282a51cc620340ae806b1ea1011604b87ce805300040758891019603d4406400181d60004022809b00520274043816517e2123c4084087854a079a014c37f0136094c1528543084200a41ae8431010e057400e8812810f398c04d4045808a032c0b28443039e094c74785390222200c11e818317dd01160228229013a036a022c229008a10c4043837f077e049c14688c0810f102404389df03d1011611480450192036e07a81e881930a541b080db06fe021c15284310896348c33d828d0be204cc3e94087880e100c4594001800203aa022c43f0ac211b41078395008a120c1e78ced19ea0712000c001010e22542ca84070192026c446809d09d620144d281450d521acc64a8ce30992225c2b0843f070610c4283833507a2199a064c087112a101c218837f052e141c2188443039e032c402856104a6101c2228cd90cea14bc2f680a18b1a133c290408782b60ff41298443045200542a18029112e0e0c4028409085500a62ec8986800303b440281fb112a000413e888c800307ec44a80ed100a0cfc204871b08620dfc22585070cde19c414a861b0c0207d44258eb1133221fc0c180c700520aa40e581cd008a06b4050888f010e032400041fb81da201420481fb013622341298383077e01ac44b41fb81da20142048a73020e225a076c09d01d9079e07a81e683d3015c40841e790120bac408415b9cc603b6065809a81d7216400dc15b003621740b289af0ffd006e00d80eb10ba09fc4358433030d006e0ad80eb10ba0a3414a84070036218c2a48e0110b63c94076401b90ba0a540f38865076a19c433d85f1135e1ffc42281f50036216a0f3c46510b60a8c2188187851a101c69040eb82b621a44d780ea80d7150c2ec8a6b00d6) (ReplayFast.packedGroup 6 0x20c035807701ae031c03d80d500ea08ac17180a30222025c44a80af009b253c4a8804d1231028e03d80ad002a029c059815d010601ac03b80b9017a035c01a80d5014602a400240bf8d761b0c64b85f1056a33940ec8872814702b405380b3002a0574041806b00ee02e401a807500f608ac17180bd01ae031c06a889501be028c054c43b026a0f4a051c22b023a22344458503112202a40514077815a029c059801502ba020c0358149006a03540b3822b027204fc08080bf0562008450780a7002a02cc03d80d5015a00d40b3822b027204fc03a815d01060d5c04b8077112905761f38d9680ef223444584eb00ed04e622e807b04a609442bd81390372025c0ae41b987561a9a0b3c0150166117401a80ad00f6035403a806f1c4e03742848cf102aa04fc1288e4502ba094c04b415d911622440c8888d10fe02a444b4155838206dc03d8023014e02b40ae83e707d605520aec1c1036e01ec0118015014e02b4059845707de0fcc0aac08300d6040405f8f0e81bb106476c8e38811f089472840358a16005200dc501002b00c400980ad016601ec06a808f003605644eb84cf01ba114c1be8057174200540ae84eb02aa2b7a00dc07b01ca023c018807b01aa02cc009801b07f602b41be8167006a00542688c4b15ba0d0c0ae408f80620a5405380b300f601d4037808f01ae075412981ff08de11ea0d8c43d04ea06c41f08dd4835308246fb84c30031015602a81a906120c0c62d41a998d20c3c62341a186fa3b54347844e832b17746f14193993226920b3c057007605146bc84eb00020ec20aec0150f92015c6bc84eb0a461a343248c9703723bec0b340418126010206ec15d0f9203720c7c325006e0b9a0c5c43d08be115a0c3c41705e100060008dc08063000401840138002004a0bfc001068d02de00080b682f300043e84169800222c20b3c00112b5059600088b682bf0004443415d8002259a0adc19118fd055e5a08b3103362caa0a9cbc902a330d40cd8bee829b232c46b88cf11b2234c672843717e5051600088a88267000405b816106f62232093cd850661041e44a8161102103e6176837d18c103d621a8393075103461c085b6812f000404b8030814b00044074097800a391c2ee86810832105c22e838d023a029406888a5115603d404b87c881eb332c5cf892505da2482068c0a5000a177472384170832100434082fb051611741c6811d06ea03d419a80f9114222e443d82d305da03446228d17167903e627584ad03bd03d643a88b3110a076427582a31c4502960028e47082e177422e838d023a20340528806812f0294453400581ea041c45d80050836177c22e838b08b20fb41c680f9012e1f2445788a705a6140c132850f18b9025e10b80059176025c45c8005114e339c35d40978132001443b822b09ce025a090c8b90096229a083c1070836177c22e845907160e341f680f9023a143c0908b9f17720bb416541218a1e1f240c882ed18d904766ec82f5195a3c7c09e410781ea041c43e88c104fe047404c822b09ce269435a85f103f2215a08ec86b0237123c456410781ea041c15380990456139c08d8e0d012f0a9c35d86c3192e17c44d28096823721ec25789a4820f0a9c08382a7095e046c76a86c30be207e4427411b854e339476a86c30be2025a083c87310f6368414240db882a03441c980da81f315046ee8ee681eb204c40082890a321ff2076c41905dd03ae76a88b481cf29dc5da830917390396000889e81bf24dc472891f02f2257206dc53501bd03263e4819f11bd02961768c66814712a40ca8c4481433bbc1af409b8aba076a04bc1f910a901fe000885280e7000445f4057800222f2022c00110cd00ee44980018136000422180a2800300ec022886b086600043e080eb10ba0a241228cd700760642022c057008a27c202bc03b00ae2304218800100fe21f43ea8073112d015e01d8001012e204c2048056812f00ec2188097116a000403f887d0faa0a7c44b8191014a0dfc31985ed05bd025e000807f007621f43ea82cf0cf617c4052889680af01fc01d87d510fa225c13f8480808b126c360403b80ae01142218001039e00ea022c001008a025c0b387c2812f01144374057808a03ac050800100fe025c02b887a81430114000807f10dd0116050811b0136110c2ba80a1008a063c1cd40458192026c04b8811080e011204bc0a10982025a064c09b1009028e00085748143026c00080a100021f1a050c7b501ea1f0204dc6070075023612881730b1d02264c0857480e709140b382a5023900a61b1802880770004044803b0136025c04687cb0f9e1f0c217821100e5023600080970f8e1f0400080890076025c3e1828901361f3c21787cb01920e0c09340898002025c04d84430f961f3c2ba87c7085e0224039ce070fa5007604c80728003000404680a310ba10c41bf8507003a130444a8293059a139c07c888b071236e416d888f06fe10c4204815b18ea31cc66c85330cea171c297886f0bda094c050401d814621741bf80010812053444b801d077d028e06d843106fe0004204815d054a028a06dc187000101ce03d838905b6038406d812102c614ec039408d800202341bf885d111a141c07284b3112903964468335109610c442e837f08860a74083889704b611042ec886f111e37cc07280d101da)) (q (ReplayFast.packedGroup 6 0x106404c851106821a9c0de800b04a605046ba81d3040215fc53d88548073007414a8041000a0e340ae801500f60fac042808b036a070c6a382530a1e050c0a084e5056606ac01c4085808200141c68015016a027c00f800d0396351c46082631155006e00e8253008200141c68015016a0024001811103a6006c2a382e880f700740028041071a000c00a86a704a601e40a0807b016a006c6ba8d7105d101ee00a8041003a00141c682530282050c05c845706220fcc707829502ba06d40e181ab02de139401cc2b100c634f41bc400d803e003444a401f803a0a540208005071a0574001801508361a044fe86a70a1e007c01c81b50386058c138401f93fa0e3405a801b00120ba45df8170801b007414a8041000a0e3422e8e0b000600546a38253028601e40a080b9010a115c35383f107e6007c0e9800d0356151c0d7801b044a0a1c174851109ce06f47a3857f14f6205c03d88e4810b0104002838d1a8e382c20c807d900a0134037888c80e70e3405a801b0012062c2338497024d008628282ad0a360e9c15e401d808200141c6845d1c16000c6a385df00e610ec29c81110d4e38e4200807d11f60074430837b004100762008085003a2302042c28d017e0214065824306ca03aa042c085019608f44364085851a388c275887280fb143c44a884b009a01f443f8183180d01f6410890111e601f447b4073800a01041c68d471c16025c026800500820e3422e85df1c16025c44a8d47000601cc43780a10d5232541cf8307012901ce039800500820e3422e85df1c16025c44a8d4702ba000c04c85110d3e139c1688085123e257441a80db05ad0216402807b934a1aa4087885c80e701047058097112101be14983068083011401889af00fe004c0028003002a029401d816900ae0a2c283848f028a026416e80410bc201cc2878227066e2b1c0bf808d033a0d046cc8c148083004c02b848f028a0e24283840f0516010403781cd0c3a187c64b86331df61aac273817f1c520662037c18103060c2c0af4041813e0d02005cd071b320cc2002c003001600c44d780410026015c146807f008a0394268837d0342113c0398693000a17c41e0817f0d55010601d800b80f6382c001801500ee0df4005884b10ba223c402888d081e0b4c28381b30d161a3464a86491c3613ac44a86810309002e00a800300ee382c054800b1022202424787fe801702a403d8015000601dc1be8e0b051601bc02084d10016215442b8e3b109d0106705807b002a000c03b80a906fa02bc00580850122343405180bd0082094c0a080fb0a1e000c6398521016202ac3458c950cba03ac08180f5024102f604b843b079e0f9422b83750041028e67a8dc70022001c0a0813d04a603da042c50f18fd002e21e80a30bba391c32181b100160f946bd8f35010a06a2057c4fd01460642054ce0b015101be422886109a201bc43480a988360b641e68096814710f42ee801901fa06c40488df700163cd2040c5030a0e243203dce0b00e901de1c580990a22037405a80091c4d01d63e4888b100e217c1458c93114610f43408e391142123c44c406f870213ac0c9400b82ee0b84134841c800b039403f803b09a20004022850706fa148434586930cba17c4052816902ca0a2c07a82b501f608b40bf4003802a002c0748031000600141c580990a2201bc22e80b5037a16141288e5917b9013628185071205001600580e901c600c40028077012e134c03d889706f6013403a407b812e223203bc00b01c603a400280970062105c47988ff10420a3c03b8e47120501de1bd85030b6e01d6716889480df002c074803101c6005471c838b0132037421d8311016a0b6c04b88e100be237c461850701f100160058003026e03a40188e4d08760e5429e4003801603a4018841701c6391c0018375071600147168895112e140c02688f311fe0e7c2db404d911a0e9c71d4005801603a40718031082e391c00283cd00430644026802102362302026c86900962182010c01d0096213c0148872803b2154014887a8007002c0748031082e391c28780150282038c66e845708ba025c1f6842d0bbe225400f81ab016a027c010801d0a22037419b8dd91cfa329c0b9809b0b1a0e94001850f00990086437888d04f2217200fce511aea02d404c81bb0386223442584eb1505002e00a81430016105c12980308017002c00a80210162050c00f84b108ba0fb416a402180160054010838d028604f466e80b504a235d2010c00b003f0974018401b83ce02d2005c0210036002c003801f002a050c09e8251023201ae7ad85811c9900d614080808043105c00f401b8036007e01880151b69006e00a814300360fb41dc83b709420b941c58d4a803738e477880151b6a005409e80c11a9e02c405583f50106007c0308105072a0fe40a184590b0a38e400d8529012e030c44a85dd0b020ac444683bb0042357442584eb0199006e7168012802b005401a85df00350136448819101f100d601a8015014e02b4059807b00ea01bc22e815d010601ac02680d9082e0e5c1dc83b70b02151409f82e502aa08aa026c0ad014e02cc00a815d010601ac01a807b0046035403a806f00ee031c06b813b0146389c0de81b70382037427f850902b20ac46c88111012e2254064804d03220e9c06840a3802a029c05680b302ba) (q (ReplayFast.packedGroup 6 0x25fc2ef80170af6007c07782550022082c6b982fd00462eb40c88b4d1736013c5db401f814e001c21d800b002e12942ac845d0af6177c4eb81f713ce0c4421e83f307e200247058003049e0ac434481ef036e003c011803f032200765a68b9b17662df40cd8212801f2eb46408107001e13ac4464017800e11742ef800b12fe275c056815d014e020c21d89e7062210f41f1803d001a382c001858d0aa236a400b8295003a03c403881fd05ca05ac043401d92fe02ec6d38f30802f275c0fb83670ab20074021801f029a07942a5400d87ca36ba005c00b002e003424b89d7031e0adc71c400d802e001c22e85dd0a1e177c0068367001602b40ae80a7010600dc0048e0b0006008412a857b004a00ac6d98047063601c426681dd005a041c019800f00f900ce1d2822a805b143c574836d15cd00ae01b802b07ca105c20c8d9b00e20b8a015c03708ae0fb41dc8d9b00e20b8c713822a804b11741b385dd0a1e00842bd8235006e010c42582570c6217fc01281b903ee1222012c23500ce03ec6d9813100e201240608186804316346d480210086354c4258d0f0a9609144234021833e055c0958152802f001c22e85df0bba00341b3800b006e029c0048e0b000614bc25085810afe117c35381f70ab2005c00f80210047003c03e81068043143c01081a5049201345d94021970a2bac1b58b82803f010c425885504fe3b0420a84111035007629b819f003704cc0078804802f002c00380370942117c35381f708ba15fc2b985dd0a1e02b4001822b066e005c04e82311b7a133200bc1c1036e002c0538007001a0d9c01b84a108be1a9c2ac81f708ae0fb422e857f0b02177428785df015a057404180091c16000c0e4854f00e211cc29380c51b62005c0cf81570256054200bc0430911003600580ad000e05740538083006e0a54006817d1be2117c22b83ed002e152419d81c9045601c40de81d515f5005e01b845f08ae0fb410283b9037a144419d400d801602b4003815d014e020c22e85810bba16142bd824f0a1e0ac4344800d037a07b42888ea6801b0a5401b8f2b040e071c0ea81d705061274038805906720b92005c00708ba00247058003000a045c00582950b021774029857b049e1a9c21d82b107ca0fac0f683cf040e018c677400b822e001422e836704aa16042ee85850416087c287800d08aa002c02484171c69002e5918b25162a2c7c52c8b1309560092003c38b071a33e405880b30012382c0018007000a25fc01e8d171bb60ebc172841708d2125c0058451004600d40e3826f052a0ffc07780170679002e2c885870442006c5d7400787160e3467c80b1016600247058003000e357417182e5082e128400584591c9a0fb408983b905e207c414a82a080170b94250849708d2119c17184171aba33e42288023003e002c7ad81128017045c0118db1073a007400582f90446045c0068455175a2134073852500420aec538402196d600ac58f401f875e354401a85128017105c069810b072a3d6c08681e302960bc40f88cb4800f33e4003803d025a356c08b818d044601ac170847d1a1a119c250858719e2003422a8049109a2c6452c8309163d002600180b7001206f47194009800602dc1c5809901ba007c00180b70716106404c8e0b0012350c353845d08ae14443df87cf0afe15e42c283ed0382002c4e28021045e04b41738d9d05e1008608980ff0042065c5fe8c0b078a2d5a010cc3d0312308a005c325016a002c1824009800602dc1c584191c1e000c3df8003016e0e2c00480210f8e143c19b801f0832382c353845d08ae1ed41f6828b005a07dc23b82270fa900b601682550af613340b685811b2500b60a9823d0f89008600180b71c72000c05b850f066e002400f838b0132382c1f6843b1c52139c27c817308ba1efc01080b514f611dc1278581013600cc0b684cd00be0384016827f0fa60a347118415081a1ef2016c7f70fd614d43f940218f7e05cc28780a703ee13340b6809b0b0214dc28780648013000c05b838b08ba000c3df8d07003e02dc1c5841901321a9c70785df0a1e0cdc22b851107e20fcc0db81c1011e002405386890ab205cc02d87cf0a1e00840d28039032200b201ccc31160a0dac61440218a1e056a004c003016e0e2c04c8511038206dc273841908ae0fcc1f88e0f1c161efc6838d9f016a01dc74d800900ba3964756801700b607141308d550f9234ac010803900a2069c61a4039834a068c1208a55029e297a010c7f70fce1fe42688020803f000c05b809909ee08aa00ec2691cad006e24f8042802b2124425823f0ffa21141e58850801f02dc021810702c20924146880902ea1ffa006c1470085001606781ad14e2047c5a540038036007414a8041000a0e340ae80151a8e094c28782b10286050405c803900f60fac00181b5038605bc69e84e500c60de2001c0050082006c00a801d04a6050401c807b08020fac1f4807902860e346a382b1001a007c1468295000602d400781af050e07c427383590b520ccc35884cf0bda146c291837b010100e61c6841901320d043538d748037007c006801d052a0104002838d08ba005412681d3028206ac08480b500e6002c13f801b1c72144421684e7037a0804297857f0b4a29ec3548c950322170c42b401f803e007414a8041000a0e3422e80150072) (ReplayFast.packedGroup 5 0x480050026000c00380990c0e00ec02b800100fe05e402280a5049233ec283806d098e0d4c317863309ce05a429786010bda3ac406383bd05b603941be81b2800f00ec003801300ad001e00380448013001401882950026000c044803b008a015c003c48f028900167058009000e002c0038191001a001c27e80091c16000c21e85dd062e03f40ca801907461434089845d016602440028b730cf21152006c007001a105c7238190801b001c0c8800709fa0024705843d062e0052005c00b0a0e1ffa005c1610a0e2172003c00b0746002400687c90016003c3218017087a001c2ee819503e6117470580030166010c008806900360b4c2688aa88037223c0b0880a801f0034005843d000e382c001801b0bba03f40f9800f07461f240d480550166153200dc00b00360e8c2af80188037002c0178018802f0e8c6bd400d800e2e4c0058d4717560e3432180b31c16003400b838d00e9005e1878a70801b35ec5d4400b801200341f1842d000e0fbc00d800b1c16000c008800f002d006e1c580ec802f000c7058043002e058444b885d065e01bc27384db1129005e3ff88051026012c014810705b22002008c80902c22232007c13306f62022006c00d0a1e001c62b400d801a02cc2878c73001a02cc0058e0b0006117471c85df00350036005850f000e00341ba800f00221f2422e85850665003e0078011861a2ada007c00906e20dd40038e0b00061f24258800f1a0e0184680832c801f0dc40078129025e2cec5fa80b901e203cc049817b15ae2f3c1a48026801f0dc45498aa30256298405c80f101e6024c0bd8a57150a0d245bb400d8a1e31cc005850f0012382c001838d00861f240348ab68017143c5d540078012382c001800708ba0034005803d0022115c71c8d4f0836117c4bf811506b2373c1718d3f1da603cc2338643092e0bf405d82950402364400b81910af614f4011800f19d200745b74017800e351a008c00b007a001c22e80091c16000c1f883f3087a10ec1888011002e129433b8025003e010c0c88020804b000c0898f59043a3592010cab702462d4c0d3858516c1005e0088311087610f400580070012382c00b803d0006044c08a8f591aa20ecc05a829503a606ec1004011862210ec21e800b0012279c0088017802e007e0c88baa802f064400b8c388023001c22e857b0021005e0928b62802302b4008822b038206dc21d81f7062210f41f983f1001600f4003800d08ba382c00185810b0a19dc143852d0562086c2668032802310ec0fb800b13ce0c4421e803d000e11740048e0b0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19926 : (runProg 6 (evenMask 217) (s19926,get4 s19926 0) p19926).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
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
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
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
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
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
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6265 := (m.poolC false [10, 43] [12] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h15 h39 h44 h56 h64 h72 h79 h80 h84 h86 h88 h103 h108 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u22 := (R u86 Z1095 86)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u88 (R u86 (R u72 Z1230 72) 86) 88)
  have u96 := (R u88 (R u86 (R u72 Z1241 72) 86) 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s19926 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5060 u15 15) u79 79),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1355,Z6502,Z1355,Z1355⟩,⟨Z2329,Z7606,Z2329,Z2329⟩,Z3452⟩,⟨⟨(R u65 Z239 65),(R (R Z5248 u15 15) u79 79),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1496 93),Z6800,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2521 113),(R (R Z7825 u44 44) u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3771⟩,⟨⟨Z541,(R (R Z5535 u87 87) u96 96),Z541,Z541⟩,⟨Z1821,Z7119,Z1821,Z1821⟩,(R u56 Z2792 56),Z4170⟩,⟨⟨Z936,Z5986,Z936,Z936⟩,⟨(R u56 Z2042 56),(R Z7434 u80 80),(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u124 Z3091 124),Z4583⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5104 u87 87) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1395,Z6580,Z1395,Z1395⟩,⟨(R u109 Z2361 109),Z7697,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3563⟩,⟨⟨(R u39 Z319 39),(R (R Z5275 u15 15) u79 79),(R u39 Z319 39),(R u39 Z319 39)⟩,⟨Z1553,Z6834,Z1553,Z1553⟩,(R u113 Z2556 113),Z3856⟩,⟨⟨Z568,Z5608,Z568,Z568⟩,⟨Z1856,(R Z7197 u80 80),Z1856,Z1856⟩,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R (R Z4212 u15 15) u79 79) u96 96)⟩,⟨⟨Z999,Z6134,Z999,Z999⟩,⟨Z2145,(R (R (R Z7461 u44 44) u80 80) u108 108),Z2145,Z2145⟩,Z3158,Z4656⟩⟩,⟨⟨⟨Z87,Z5173,Z87,Z87⟩,⟨Z1421,(R (R Z6644 u44 44) u108 108),Z1421,Z1421⟩,⟨(R (R Z2433 u79 79) u103 103),(R Z7726 u64 64),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,Z3642⟩,⟨⟨(R u65 Z447 65),(R (R Z5312 u15 15) u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6870,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2612 113),Z3885⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5671,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1928,(R (R Z7272 u44 44) u108 108),Z1928,Z1928⟩,(R u124 Z2984 124),(R (R Z4246 u15 15) u79 79)⟩,⟨⟨(R u88 (R u86 Z1136 86) 88),(R Z6314 u80 80),(R u88 (R u86 Z1136 86) 88),(R u88 (R u86 Z1136 86) 88)⟩,⟨Z2189,Z7496,Z2189,Z2189⟩,(R Z3234 u64 64),(R (R (R Z4923 u15 15) u79 79) u87 87)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5226 u15 15) u79 79) u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1474 29),Z6760,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2497 49),Z7772,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3719⟩,⟨⟨Z497,(R (R Z5367 u84 84) u96 96),Z497,Z497⟩,⟨Z1759,(R (R Z7017 u44 44) u108 108),Z1759,Z1759⟩,(R u113 Z2713 113),Z4114⟩,⟨⟨Z789,(R Z5742 u96 96),Z789,Z789⟩,⟨Z1973,(R (R Z7377 u44 44) u108 108),Z1973,Z1973⟩,(R u124 Z3031 124),Z4435⟩,⟨⟨Z1307,Z6368,Z1307,Z1307⟩,⟨(R u45 Z2312 45),(R (R Z7549 u44 44) u108 108),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R (R Z3314 u96 96) u120 120),(R Z4947 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5064 u15 15) u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1359,Z6520,Z1359,Z1359⟩,⟨(R u45 Z2333 45),(R (R Z7615 u44 44) u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3458⟩,⟨⟨(R u72 Z275 72),(R (R Z5256 u15 15) u79 79),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u29 Z1501 29),(R Z6805 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2525 49),(R (R (R Z7831 u44 44) u64 64) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3823⟩,⟨⟨Z548,(R Z5550 u87 87),Z548,Z548⟩,⟨Z1828,(R (R Z7154 u44 44) u108 108),Z1828,Z1828⟩,(R u39 Z2807 39),(R (R (R Z4190 u15 15) u79 79) u84 84)⟩,⟨⟨Z960,(R (R Z6003 u44 44) u108 108),Z960,Z960⟩,⟨(R u72 Z2069 72),(R Z7438 u80 80),(R u72 Z2069 72),(R u72 Z2069 72)⟩,(R u124 Z3100 124),Z4596⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5122,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1407,(R Z6598 u64 64),Z1407,Z1407⟩,⟨(R u109 Z2365 109),Z7703,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3581⟩,⟨⟨(R u72 Z386 72),(R (R Z5280 u15 15) u79 79),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u29 Z1564 29),Z6842,(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2575,Z3873⟩,⟨⟨Z576,Z5633,Z576,Z576⟩,⟨(R Z1865 u108 108),Z7206,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u113 Z2933 113),(R (R Z4218 u15 15) u79 79)⟩,⟨⟨Z1009,(R (R Z6208 u44 44) u108 108),Z1009,Z1009⟩,⟨(R Z2159 u44 44),(R (R (R Z7468 u44 44) u80 80) u108 108),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R Z3182 u64 64),Z4676⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z5196 u15 15) u79 79) u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1430,(R (R (R Z6652 u44 44) u64 64) u108 108),Z1430,Z1430⟩,⟨(R (R Z2458 u44 44) u64 64),(R (R Z7741 u44 44) u108 108),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,Z3672⟩,⟨⟨Z466,(R Z5340 u84 84),Z466,Z466⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6935 u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2616 113),Z4050⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5712 u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1937,(R Z7298 u80 80),Z1937,Z1937⟩,(R u124 Z2988 124),(R (R Z4251 u15 15) u79 79)⟩,⟨⟨Z1167,(R (R (R Z6322 u44 44) u80 80) u108 108),Z1167,Z1167⟩,⟨(R Z2211 u44 44),(R (R Z7515 u44 44) u108 108),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3244,(R (R Z4927 u15 15) u79 79)⟩⟩,⟨⟨⟨Z161,(R (R (R Z5233 u15 15) u79 79) u87 87),Z161,Z161⟩,⟨(R u93 Z1484 93),(R Z6779 u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2507 113),Z7783,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3737⟩,⟨⟨Z501,(R Z5376 u84 84),Z501,Z501⟩,⟨Z1763,(R Z7069 u80 80),Z1763,Z1763⟩,(R u56 Z2736 56),(R (R Z4124 u15 15) u79 79)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5778,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u39 Z1983 39),(R Z7400 u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u124 Z3035 124),Z4452⟩,⟨⟨Z1327,Z6392,Z1327,Z1327⟩,⟨(R u109 Z2316 109),Z7554,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3328,(R Z4974 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5071 u15 15) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1370,(R (R Z6544 u44 44) u108 108),Z1370,Z1370⟩,⟨(R u45 Z2337 45),Z7620,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3493⟩,⟨⟨(R u72 Z284 72),(R (R (R Z5262 u15 15) u79 79) u96 96),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u29 Z1507 29),Z6813,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2531 49),Z3830⟩,⟨⟨(R Z560 u79 79),(R Z5580 u87 87),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1837,(R (R Z7181 u44 44) u108 108),Z1837,Z1837⟩,(R (R (R Z2838 u87 87) u103 103) u120 120),(R (R Z4203 u15 15) u79 79)⟩,⟨⟨(R (R Z985 u84 84) u87 87),Z6016,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z2083,(R Z7445 u80 80),Z2083,Z2083⟩,(R u124 (R Z3104 u108 108) 124),Z4603⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5142 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1411,Z6606,Z1411,Z1411⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7710,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3616⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R (R Z5293 u15 15) u79 79),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R Z6856 u44 44) u108 108),(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,(R u49 Z2587 49),Z3877⟩,⟨⟨Z586,(R Z5654 u96 96),Z586,Z586⟩,⟨(R Z1869 u108 108),(R (R Z7220 u44 44) u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2952,(R (R Z4227 u15 15) u79 79)⟩,⟨⟨(R u93 (R u86 Z1077 86) 93),Z6258,(R u93 (R u86 Z1077 86) 93),(R u93 (R u86 Z1077 86) 93)⟩,⟨Z2179,(R Z7474 u80 80),Z2179,Z2179⟩,Z3205,Z4730⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5201 u15 15) u79 79) u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u124 Z1449 124),(R Z6710 u64 64),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2469,(R Z7747 u64 64),Z2469,Z2469⟩,Z3680⟩,⟨⟨Z478,(R Z5345 u84 84),Z478,Z478⟩,⟨Z1712,(R (R Z6964 u44 44) u108 108),Z1712,Z1712⟩,(R u56 Z2647 56),(R (R Z4056 u15 15) u79 79)⟩,⟨⟨Z694,(R Z5719 u96 96),Z694,Z694⟩,⟨Z1946,Z7309,Z1946,Z1946⟩,Z2999,(R Z4280 u84 84)⟩,⟨⟨(R u29 Z1255 29),(R Z6332 u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2237 u108 108),(R Z7521 u64 64),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3259,(R (R Z4932 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z5237 u15 15) u79 79),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u93 Z1488 93),(R (R (R Z6786 u44 44) u80 80) u108 108),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2511 113),(R (R Z7798 u44 44) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3759⟩,⟨⟨Z507,(R Z5410 u84 84),Z507,Z507⟩,⟨Z1789,(R (R (R Z7075 u44 44) u80 80) u108 108),Z1789,Z1789⟩,(R u86 Z2770 86),(R Z4146 u96 96)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5809,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u39 Z1998 39),(R (R Z7410 u64 64) u80 80),(R u39 Z1998 39),(R u39 Z1998 39)⟩,Z3051,Z4496⟩,⟨⟨Z1341,Z6414,Z1341,Z1341⟩,⟨(R u109 Z2320 109),Z7582,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3339,Z4997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5078 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1388,(R (R Z6573 u44 44) u108 108),Z1388,Z1388⟩,⟨(R u109 Z2357 109),Z7689,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3505⟩,⟨⟨(R u86 (R u72 Z289 72) 86),(R (R Z5268 u15 15) u79 79),(R u86 (R u72 Z289 72) 86),(R u86 (R u72 Z289 72) 86)⟩,⟨(R u93 Z1533 93),Z6830,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2552 113),Z3848⟩,⟨⟨(R Z564 u79 79),(R Z5599 u96 96),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1847,(R Z7193 u80 80),Z1847,Z1847⟩,(R u56 Z2852 56),(R (R Z4208 u15 15) u79 79)⟩,⟨⟨Z992,Z6106,Z992,Z992⟩,⟨(R u109 Z2122 109),(R (R (R Z7454 u44 44) u80 80) u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u109 (R u93 Z3141 93) 109),Z4620⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5156,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1415,(R (R Z6634 u44 44) u108 108),Z1415,Z1415⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z7714 u44 44) u108 108),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3620⟩,⟨⟨(R u65 Z434 65),(R (R Z5301 u15 15) u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1630 u24 24) u64 64),(R (R Z6866 u44 44) u108 108),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,(R u113 Z2602 113),Z3881⟩,⟨⟨Z599,Z5663,Z599,Z599⟩,⟨(R u109 Z1906 109),(R (R Z7241 u44 44) u108 108),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u124 Z2973 124),(R (R Z4232 u15 15) u79 79)⟩,⟨⟨(R u88 (R u86 Z1132 86) 88),Z6278,(R u88 (R u86 Z1132 86) 88),(R u88 (R u86 Z1132 86) 88)⟩,⟨(R Z2185 u108 108),(R (R Z7485 u64 64) u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3209,Z4908⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5222 u15 15) u79 79) u87 87),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1469 29),(R Z6749 u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R (R Z7753 u44 44) u64 64) u108 108),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3710⟩,⟨⟨Z489,(R Z5351 u84 84),Z489,Z489⟩,⟨Z1737,(R (R Z6994 u44 44) u108 108),Z1737,Z1737⟩,(R (R Z2677 u84 84) u120 120),Z4087⟩,⟨⟨(R Z719 u80 80),(R Z5732 u96 96),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1967,Z7344,Z1967,Z1967⟩,(R Z3023 u60 60),(R Z4312 u84 84)⟩,⟨⟨(R u93 Z1292 93),Z6352,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2241,Z7537,Z2241,Z2241⟩,(R u124 Z3291 124),(R Z4940 u84 84)⟩⟩,⟨⟨⟨Z182,(R (R Z5242 u15 15) u79 79),Z182,Z182⟩,⟨(R u93 Z1492 93),(R (R Z6792 u64 64) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2515 113),Z7808,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3763⟩,⟨⟨Z511,(R Z5527 u87 87),Z511,Z511⟩,⟨Z1815,Z7089,Z1815,Z1815⟩,(R u86 Z2780 86),Z4162⟩,⟨⟨(R Z908 u22 22),(R Z5970 u80 80),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u39 Z2032 39),(R Z7417 u80 80),(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u124 Z3083 124),(R Z4520 u96 96)⟩,⟨⟨Z1348,(R (R Z6424 u44 44) u108 108),Z1348,Z1348⟩,⟨(R u109 Z2324 109),(R (R Z7590 u44 44) u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3375,(R Z5011 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5061 u15 15) u79 79),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1356,(R (R Z6506 u44 44) u108 108),Z1356,Z1356⟩,⟨(R u45 Z2330 45),(R (R Z7612 u44 44) u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3454⟩,⟨⟨Z244,(R (R Z5249 u15 15) u79 79),Z244,Z244⟩,⟨(R u93 Z1497 93),Z6801,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2522,(R (R (R Z7826 u44 44) u64 64) u108 108),Z2522,Z2522⟩,Z3793⟩,⟨⟨Z542,(R (R Z5541 u87 87) u96 96),Z542,Z542⟩,⟨Z1822,(R (R Z7121 u44 44) u108 108),Z1822,Z1822⟩,(R u56 (R u39 Z2795 39) 56),Z4172⟩,⟨⟨Z941,Z5996,Z941,Z941⟩,⟨(R u56 Z2044 56),(R Z7435 u80 80),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u124 Z3093 124),Z4584⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5105 u87 87),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1396,Z6584,Z1396,Z1396⟩,⟨(R u109 Z2362 109),(R (R Z7698 u44 44) u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3566⟩,⟨⟨(R (R (R Z352 u79 79) u87 87) u103 103),(R (R Z5276 u15 15) u79 79),(R (R (R Z352 u79 79) u87 87) u103 103),(R (R (R Z352 u79 79) u87 87) u103 103)⟩,⟨(R u29 Z1554 29),Z6835,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2557 113),Z3861⟩,⟨⟨Z570,Z5615,Z570,Z570⟩,⟨Z1857,(R Z7198 u80 80),Z1857,Z1857⟩,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R Z4214 u15 15) u79 79)⟩,⟨⟨Z1003,(R (R Z6144 u44 44) u108 108),Z1003,Z1003⟩,⟨Z2156,(R Z7462 u80 80),Z2156,Z2156⟩,(R Z3179 u64 64),Z4668⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5186,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1424,(R (R Z6648 u44 44) u108 108),Z1424,Z1424⟩,⟨Z2435,(R Z7731 u64 64),Z2435,Z2435⟩,Z3649⟩,⟨⟨(R u65 Z452 65),(R (R (R Z5329 u84 84) u87 87) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6871,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2613 113),Z3886⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5673,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1931,(R (R Z7274 u44 44) u108 108),Z1931,Z1931⟩,(R u124 Z2985 124),(R (R Z4247 u15 15) u79 79)⟩,⟨⟨(R u88 (R u86 Z1137 86) 88),(R Z6316 u80 80),(R u88 (R u86 Z1137 86) 88),(R u88 (R u86 Z1137 86) 88)⟩,⟨Z2203,Z7498,Z2203,Z2203⟩,(R Z3235 u64 64),(R (R Z4924 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5228 u15 15) u79 79) u87 87),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1475 29),Z6768,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2502 49),(R (R Z7776 u44 44) u108 108),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3722⟩,⟨⟨Z498,(R (R Z5368 u84 84) u96 96),Z498,Z498⟩,⟨Z1760,(R (R (R Z7021 u44 44) u64 64) u108 108),Z1760,Z1760⟩,(R u113 Z2726 113),Z4120⟩,⟨⟨Z790,(R Z5745 u96 96),Z790,Z790⟩,⟨Z1974,(R (R Z7379 u44 44) u108 108),Z1974,Z1974⟩,(R u124 Z3032 124),Z4436⟩,⟨⟨Z1321,(R (R Z6374 u44 44) u108 108),Z1321,Z1321⟩,⟨(R u109 Z2313 109),(R (R Z7550 u44 44) u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3317,(R Z4950 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5066 u15 15) u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1360,Z6536,Z1360,Z1360⟩,⟨(R u45 Z2334 45),(R (R Z7616 u44 44) u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3488⟩,⟨⟨(R u86 (R u72 Z276 72) 86),(R (R (R Z5258 u15 15) u79 79) u96 96),(R u86 (R u72 Z276 72) 86),(R u86 (R u72 Z276 72) 86)⟩,⟨(R u29 Z1503 29),Z6807,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2526 49),Z3826⟩,⟨⟨Z554,(R Z5554 u87 87),Z554,Z554⟩,⟨Z1830,(R (R (R Z7157 u44 44) u64 64) u108 108),Z1830,Z1830⟩,(R (R Z2834 u103 103) u120 120),(R (R (R Z4192 u15 15) u79 79) u84 84)⟩,⟨⟨Z982,(R (R Z6004 u44 44) u108 108),Z982,Z982⟩,⟨(R u72 Z2071 72),(R Z7439 u80 80),(R u72 Z2071 72),(R u72 Z2071 72)⟩,(R u124 (R Z3101 u108 108) 124),Z4599⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5128,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1408,(R Z6600 u64 64),Z1408,Z1408⟩,⟨Z2381,(R Z7704 u64 64),Z2381,Z2381⟩,Z3582⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R (R Z5283 u15 15) u79 79),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u29 Z1566 29),Z6844,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u49 Z2576 49),Z3874⟩,⟨⟨Z577,Z5645,Z577,Z577⟩,⟨(R Z1866 u108 108),(R (R Z7208 u44 44) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u113 Z2939 113),(R (R Z4219 u15 15) u79 79)⟩,⟨⟨Z1042,(R Z6234 u80 80),Z1042,Z1042⟩,⟨Z2161,(R (R (R Z7470 u44 44) u80 80) u108 108),Z2161,Z2161⟩,Z3183,Z4687⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R (R Z5197 u15 15) u79 79) u84 84) u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1437 u60 60),Z6656,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R Z2459 u64 64),Z7742,(R Z2459 u64 64),(R Z2459 u64 64)⟩,Z3674⟩,⟨⟨Z471,(R (R Z5341 u84 84) u96 96),Z471,Z471⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6936 u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2617 113),Z4052⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5715 u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1940,(R (R (R Z7300 u44 44) u80 80) u108 108),Z1940,Z1940⟩,Z2990,(R (R Z4252 u15 15) u79 79)⟩,⟨⟨(R Z1170 u24 24),(R (R (R Z6324 u44 44) u80 80) u108 108),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z2212 u44 44),Z7516,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3246,(R (R Z4928 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (R Z5234 u15 15) u79 79) u87 87),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u93 Z1485 93),(R Z6780 u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2508 113),Z7787,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3739⟩,⟨⟨Z502,(R Z5380 u84 84),Z502,Z502⟩,⟨Z1765,(R Z7071 u80 80),Z1765,Z1765⟩,(R u56 Z2748 56),(R Z4128 u84 84)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5781,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u39 Z1984 39),(R Z7405 u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z3038,Z4480⟩,⟨⟨Z1330,(R Z6398 u64 64),Z1330,Z1330⟩,⟨(R u109 Z2317 109),(R Z7556 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3331,(R Z4980 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5072 u15 15) u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1380,Z6552,Z1380,Z1380⟩,⟨(R u45 Z2338 45),(R Z7622 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3495⟩,⟨⟨(R u86 (R u72 Z285 72) 86),(R (R (R Z5263 u15 15) u79 79) u96 96),(R u86 (R u72 Z285 72) 86),(R u86 (R u72 Z285 72) 86)⟩,⟨(R u29 Z1510 29),Z6814,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u49 Z2532 49),Z3832⟩,⟨⟨(R Z561 u79 79),Z5588,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R Z1839 u44 44),(R Z7188 u80 80),(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R u56 Z2841 56),(R (R Z4204 u15 15) u79 79)⟩,⟨⟨(R Z986 u84 84),Z6036,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u45 Z2084 45),(R (R (R Z7446 u44 44) u80 80) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3105,Z4604⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5146 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1412,(R (R Z6629 u44 44) u108 108),Z1412,Z1412⟩,⟨(R u45 Z2385 45),(R Z7711 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3617⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R (R Z5296 u15 15) u79 79),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨(R Z1627 u24 24),(R (R Z6863 u44 44) u108 108),(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R u49 Z2589 49),Z3878⟩,⟨⟨(R Z588 u44 44),(R Z5656 u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1870 u108 108),Z7225,(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2953,(R (R Z4228 u15 15) u79 79)⟩,⟨⟨(R u88 (R u86 Z1122 86) 88),(R (R Z6265 u44 44) u108 108),(R u88 (R u86 Z1122 86) 88),(R u88 (R u86 Z1122 86) 88)⟩,⟨Z2182,(R Z7475 u80 80),Z2182,Z2182⟩,Z3206,Z4732⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5203 u15 15) u79 79) u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u124 Z1455 124),(R Z6712 u64 64),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2475,(R (R Z7748 u44 44) u108 108),Z2475,Z2475⟩,Z3684⟩,⟨⟨Z483,(R Z5346 u84 84),Z483,Z483⟩,⟨Z1723,Z6984,Z1723,Z1723⟩,(R Z2652 u60 60),Z4070⟩,⟨⟨Z695,(R Z5720 u96 96),Z695,Z695⟩,⟨Z1948,(R (R Z7313 u44 44) u108 108),Z1948,Z1948⟩,Z3018,(R Z4288 u84 84)⟩,⟨⟨(R u93 Z1281 93),(R Z6334 u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2238 u108 108),Z7522,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3260,(R (R Z4935 u15 15) u79 79)⟩⟩,⟨⟨⟨Z176,(R (R Z5238 u15 15) u79 79),Z176,Z176⟩,⟨(R u93 Z1489 93),(R Z6787 u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2512 113),(R (R Z7799 u44 44) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3760⟩,⟨⟨Z508,(R (R Z5510 u87 87) u96 96),Z508,Z508⟩,⟨(R Z1812 u103 103),(R Z7076 u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2777,Z4151⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5810,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u39 Z2001 39),(R Z7412 u80 80),(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u124 Z3079 124),Z4510⟩,⟨⟨Z1345,Z6416,Z1345,Z1345⟩,⟨(R u109 Z2321 109),Z7583,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3352,(R Z5005 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5079 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1391,(R (R Z6574 u44 44) u108 108),Z1391,Z1391⟩,⟨(R u109 Z2358 109),(R (R Z7690 u44 44) u108 108),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3536⟩,⟨⟨(R u86 Z290 86),(R (R Z5270 u15 15) u79 79),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u93 (R u86 Z1534 86) 93),Z6831,(R u93 (R u86 Z1534 86) 93),(R u93 (R u86 Z1534 86) 93)⟩,(R u113 Z2553 113),Z3849⟩,⟨⟨Z565,(R Z5602 u96 96),Z565,Z565⟩,⟨Z1848,(R Z7194 u80 80),Z1848,Z1848⟩,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R (R Z4209 u15 15) u79 79) u96 96)⟩,⟨⟨Z993,(R Z6112 u80 80),Z993,Z993⟩,⟨(R u109 Z2128 109),(R Z7457 u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u109 (R u93 Z3147 93) 109),Z4651⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5159,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1416,(R (R Z6636 u44 44) u108 108),Z1416,Z1416⟩,⟨(R u109 Z2409 109),(R (R Z7715 u44 44) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3632⟩,⟨⟨(R u65 Z440 65),(R (R Z5302 u15 15) u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1631 u24 24) u64 64),(R (R Z6867 u44 44) u108 108),(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,(R u113 Z2603 113),Z3882⟩,⟨⟨Z605,Z5666,Z605,Z605⟩,⟨(R u109 Z1917 109),Z7244,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u124 Z2975 124),(R (R Z4234 u15 15) u79 79)⟩,⟨⟨(R u88 (R u86 Z1133 86) 88),(R Z6290 u64 64),(R u88 (R u86 Z1133 86) 88),(R u88 (R u86 Z1133 86) 88)⟩,⟨(R Z2186 u108 108),Z7490,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3211,Z4912⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z5223 u15 15) u79 79) u87 87),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1470 29),Z6753,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2485 u80 80),Z7755,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3712⟩,⟨⟨Z491,(R Z5353 u84 84),Z491,Z491⟩,⟨Z1749,(R (R Z7009 u44 44) u108 108),Z1749,Z1749⟩,(R u49 Z2682 49),Z4088⟩,⟨⟨(R Z720 u80 80),(R Z5733 u96 96),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1969,(R (R Z7346 u44 44) u108 108),Z1969,Z1969⟩,(R u124 Z3026 124),(R Z4420 u87 87)⟩,⟨⟨(R u93 Z1293 93),Z6358,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2297 45),(R (R Z7539 u44 44) u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3293,(R Z4942 u84 84)⟩⟩,⟨⟨⟨(R u72 Z185 72),(R (R Z5245 u15 15) u79 79),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u93 Z1493 93),Z6793,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2516 113),(R Z7811 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3764⟩,⟨⟨Z512,(R Z5531 u87 87),Z512,Z512⟩,⟨(R Z1817 u103 103),Z7091,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R Z2781 u120 120),Z4164⟩,⟨⟨(R u86 Z926 86),(R Z5972 u80 80),(R u86 Z926 86),(R u86 Z926 86)⟩,⟨(R u56 (R u39 Z2033 39) 56),(R Z7418 u80 80),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,(R u124 Z3085 124),(R Z4527 u96 96)⟩,⟨⟨Z1352,(R Z6446 u64 64),Z1352,Z1352⟩,⟨(R u109 Z2325 109),Z7597,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3420,Z5027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5062 u15 15) u79 79) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1357,(R (R Z6508 u44 44) u108 108),Z1357,Z1357⟩,⟨(R u45 Z2331 45),(R (R Z7613 u44 44) u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3455⟩,⟨⟨Z247,(R (R Z5251 u15 15) u79 79),Z247,Z247⟩,⟨(R u93 Z1498 93),Z6802,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2523 49),(R (R (R Z7829 u44 44) u64 64) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3794⟩,⟨⟨Z546,(R Z5546 u87 87),Z546,Z546⟩,⟨Z1824,Z7126,Z1824,Z1824⟩,(R u56 Z2796 56),Z4184⟩,⟨⟨Z945,(R (R Z6001 u44 44) u108 108),Z945,Z945⟩,⟨(R u56 Z2047 56),(R Z7436 u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u124 Z3096 124),Z4588⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5106 u87 87),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1400,Z6588,Z1400,Z1400⟩,⟨(R u109 Z2363 109),Z7701,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3572⟩,⟨⟨(R u72 Z380 72),(R (R Z5278 u15 15) u79 79),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1555 29),(R Z6838 u64 64),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2558 113),Z3866⟩,⟨⟨Z571,Z5619,Z571,Z571⟩,⟨Z1860,(R Z7199 u80 80),Z1860,Z1860⟩,(R u49 Z2895 49),(R (R Z4215 u15 15) u79 79)⟩,⟨⟨Z1004,Z6146,Z1004,Z1004⟩,⟨(R Z2157 u44 44),(R Z7463 u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R Z3180 u64 64),Z4670⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R (R Z5194 u15 15) u79 79) u84 84) u87 87),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1425,(R (R (R Z6650 u44 44) u64 64) u108 108),Z1425,Z1425⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z7734 u44 44) u108 108),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3656⟩,⟨⟨Z455,(R (R Z5330 u84 84) u87 87),Z455,Z455⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6873 u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2614 113),Z3950⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5700,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1934,Z7281,Z1934,Z1934⟩,(R u124 Z2986 124),(R (R Z4248 u15 15) u79 79)⟩,⟨⟨(R u86 Z1140 86),(R Z6318 u80 80),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z2209,(R Z7500 u64 64),Z2209,Z2209⟩,Z3237,(R (R Z4925 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5229 u15 15) u79 79) u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1476 29),(R (R Z6772 u44 44) u108 108),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2505 49),(R (R Z7778 u44 44) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3733⟩,⟨⟨Z499,(R (R Z5372 u84 84) u96 96),Z499,Z499⟩,⟨Z1761,Z7057,Z1761,Z1761⟩,Z2731,(R (R Z4122 u15 15) u79 79)⟩,⟨⟨Z793,(R Z5752 u96 96),Z793,Z793⟩,⟨Z1975,(R (R (R Z7382 u44 44) u64 64) u108 108),Z1975,Z1975⟩,(R u124 Z3033 124),Z4442⟩,⟨⟨Z1322,(R (R Z6376 u44 44) u108 108),Z1322,Z1322⟩,⟨(R u109 Z2314 109),(R (R (R Z7551 u44 44) u64 64) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3318,(R Z4951 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5067 u15 15) u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1368,(R (R Z6541 u44 44) u108 108),Z1368,Z1368⟩,⟨(R u45 Z2335 45),(R (R (R Z7617 u44 44) u64 64) u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3489⟩,⟨⟨(R u86 Z281 86),(R (R (R Z5259 u15 15) u79 79) u96 96),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u29 Z1504 29),(R (R Z6811 u44 44) u108 108),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 Z2527 49),Z3827⟩,⟨⟨Z558,(R Z5558 u87 87),Z558,Z558⟩,⟨Z1831,Z7163,Z1831,Z1831⟩,(R (R (R Z2836 u87 87) u103 103) u120 120),(R (R (R Z4198 u15 15) u79 79) u87 87)⟩,⟨⟨(R (R Z983 u84 84) u87 87),Z6008,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R u72 Z2074 72),(R Z7440 u80 80),(R u72 Z2074 72),(R u72 Z2074 72)⟩,(R u124 (R Z3102 u108 108) 124),Z4600⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5129,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1409,(R (R Z6601 u44 44) u108 108),Z1409,Z1409⟩,⟨Z2382,Z7706,Z2382,Z2382⟩,Z3614⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R (R Z5284 u15 15) u79 79),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨(R u29 Z1568 29),(R (R Z6849 u44 44) u108 108),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u49 Z2578 49),Z3875⟩,⟨⟨Z579,Z5646,Z579,Z579⟩,⟨Z1867,Z7213,Z1867,Z1867⟩,Z2942,(R (R Z4220 u15 15) u79 79)⟩,⟨⟨(R u29 Z1056 29),Z6242,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z2170,(R (R (R Z7472 u44 44) u80 80) u108 108),Z2170,Z2170⟩,Z3195,Z4688⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z5198 u15 15) u79 79) u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1442,Z6660,Z1442,Z1442⟩,⟨(R (R Z2460 u44 44) u64 64),Z7743,(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,Z3675⟩,⟨⟨Z472,(R Z5342 u84 84),Z472,Z472⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6938 u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2626,(R (R Z4054 u15 15) u79 79)⟩,⟨⟨Z671,(R Z5716 u96 96),Z671,Z671⟩,⟨Z1943,(R Z7303 u80 80),Z1943,Z1943⟩,Z2991,(R Z4263 u84 84)⟩,⟨⟨(R Z1171 u24 24),(R Z6326 u80 80),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2235,Z7517,Z2235,Z2235⟩,Z3255,(R (R Z4930 u15 15) u79 79)⟩⟩,⟨⟨⟨Z165,(R (R Z5235 u15 15) u79 79),Z165,Z165⟩,⟨(R u93 Z1486 93),(R Z6782 u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2509 113),(R Z7793 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3756⟩,⟨⟨Z504,(R Z5381 u84 84),Z504,Z504⟩,⟨(R u39 Z1770 39),(R Z7073 u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,Z2768,Z4140⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5782,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u39 Z1987 39),(R Z7406 u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z3043,Z4488⟩,⟨⟨Z1335,Z6406,Z1335,Z1335⟩,⟨(R u109 Z2318 109),Z7580,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3335,Z4986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5075 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1381,Z6556,Z1381,Z1381⟩,⟨(R u45 Z2339 45),(R Z7629 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3498⟩,⟨⟨(R u86 (R u72 Z287 72) 86),(R (R (R Z5266 u15 15) u79 79) u96 96),(R u86 (R u72 Z287 72) 86),(R u86 (R u72 Z287 72) 86)⟩,⟨(R u93 (R u86 Z1531 86) 93),Z6815,(R u93 (R u86 Z1531 86) 93),(R u93 (R u86 Z1531 86) 93)⟩,(R u113 Z2549 113),Z3842⟩,⟨⟨Z562,Z5589,Z562,Z562⟩,⟨(R Z1844 u44 44),(R Z7189 u80 80),(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R u56 Z2843 56),(R (R Z4206 u15 15) u79 79)⟩,⟨⟨(R Z988 u87 87),Z6068,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u109 Z2110 109),(R Z7448 u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u45 (R u29 Z3115 29) 45),Z4616⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5147 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1413,(R (R Z6630 u44 44) u108 108),Z1413,Z1413⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z7712 u44 44) u108 108),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3618⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R (R Z5297 u15 15) u79 79),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z6864 u44 44) u108 108),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u49 Z2590 49),Z3879⟩,⟨⟨Z593,(R Z5658 u96 96),Z593,Z593⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z7226 u64 64),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,Z2965,(R (R Z4230 u15 15) u79 79)⟩,⟨⟨(R u88 (R u86 Z1124 86) 88),(R (R Z6268 u44 44) u108 108),(R u88 (R u86 Z1124 86) 88),(R u88 (R u86 Z1124 86) 88)⟩,⟨(R Z2183 u108 108),(R Z7476 u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3207,(R (R Z4904 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5206 u15 15) u79 79) u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1460 u84 84) u96 96),Z6725,(R (R Z1460 u84 84) u96 96),(R (R Z1460 u84 84) u96 96)⟩,⟨(R Z2482 u108 108),(R (R Z7749 u44 44) u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3707⟩,⟨⟨Z486,(R Z5347 u84 84),Z486,Z486⟩,⟨Z1735,Z6987,Z1735,Z1735⟩,(R u124 Z2662 124),Z4074⟩,⟨⟨Z696,(R Z5723 u96 96),Z696,Z696⟩,⟨Z1962,Z7321,Z1962,Z1962⟩,(R Z3020 u60 60),(R Z4292 u84 84)⟩,⟨⟨(R u93 Z1286 93),(R Z6336 u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2239 u108 108),(R (R Z7532 u44 44) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3261,(R (R Z4936 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u72 Z178 72),(R (R Z5240 u15 15) u79 79),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u93 Z1490 93),(R Z6788 u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2513 113),(R (R (R Z7802 u44 44) u64 64) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3761⟩,⟨⟨Z509,(R Z5516 u87 87),Z509,Z509⟩,⟨(R Z1813 u103 103),Z7086,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u86 Z2778 86),Z4152⟩,⟨⟨(R Z906 u22 22),Z5868,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z2030,(R Z7414 u80 80),Z2030,Z2030⟩,(R u124 Z3080 124),Z4512⟩,⟨⟨Z1346,Z6418,Z1346,Z1346⟩,⟨(R u109 Z2322 109),Z7584,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3357,(R Z5007 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5081 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1392,(R (R Z6576 u44 44) u108 108),Z1392,Z1392⟩,⟨(R u109 Z2359 109),Z7692,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3538⟩,⟨⟨(R u86 Z293 86),(R (R Z5271 u15 15) u79 79),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R u93 (R u86 Z1535 86) 93),(R (R Z6832 u44 44) u108 108),(R u93 (R u86 Z1535 86) 93),(R u93 (R u86 Z1535 86) 93)⟩,(R u113 Z2554 113),Z3852⟩,⟨⟨Z566,(R Z5603 u96 96),Z566,Z566⟩,⟨Z1850,(R (R (R Z7195 u44 44) u80 80) u108 108),Z1850,Z1850⟩,(R u56 (R Z2863 u24 24) 56),(R (R (R Z4210 u15 15) u79 79) u96 96)⟩,⟨⟨Z997,Z6114,Z997,Z997⟩,⟨Z2136,(R Z7458 u80 80),Z2136,Z2136⟩,(R u109 (R u93 Z3150 93) 109),Z4652⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5160,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1418,(R (R Z6638 u44 44) u108 108),Z1418,Z1418⟩,⟨(R u109 Z2411 109),(R (R Z7716 u44 44) u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3633⟩,⟨⟨(R u65 Z441 65),(R (R Z5305 u15 15) u79 79),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1632 u24 24) u64 64),(R (R (R Z6868 u44 44) u64 64) u108 108),(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,(R u113 Z2604 113),Z3883⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5667,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R Z1920 u103 103),(R (R Z7258 u44 44) u108 108),(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2979,(R (R Z4235 u15 15) u79 79)⟩,⟨⟨(R u88 (R u86 Z1134 86) 88),(R Z6294 u80 80),(R u88 (R u86 Z1134 86) 88),(R u88 (R u86 Z1134 86) 88)⟩,⟨Z2187,(R (R Z7494 u44 44) u108 108),Z2187,Z2187⟩,(R Z3232 u64 64),Z4914⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R (R Z5224 u15 15) u79 79) u87 87) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1471 29),(R (R Z6757 u44 44) u108 108),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z7765 u64 64),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3716⟩,⟨⟨Z495,(R Z5358 u84 84),Z495,Z495⟩,⟨Z1750,Z7010,Z1750,Z1750⟩,(R u49 Z2687 49),Z4094⟩,⟨⟨(R Z721 u80 80),(R Z5737 u96 96),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1971,Z7347,Z1971,Z1971⟩,(R u124 Z3029 124),Z4422⟩,⟨⟨(R u93 Z1299 93),Z6360,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2298 45),(R (R Z7546 u44 44) u108 108),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u124 Z3296 124),(R Z4943 u84 84)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z5246 u15 15) u79 79),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u93 Z1494 93),Z6795,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2517 113),(R (R Z7818 u44 44) u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3765⟩,⟨⟨Z522,(R (R Z5532 u87 87) u96 96),Z522,Z522⟩,⟨Z1818,Z7098,Z1818,Z1818⟩,Z2787,Z4167⟩,⟨⟨(R u86 Z927 86),Z5974,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨(R u56 (R u39 Z2036 39) 56),(R Z7419 u80 80),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,(R u124 Z3087 124),(R Z4532 u96 96)⟩,⟨⟨Z1353,Z6498,Z1353,Z1353⟩,⟨(R u109 Z2326 109),(R (R Z7598 u44 44) u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3428,(R (R (R Z5057 u15 15) u79 79) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5063 u15 15) u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1358,Z6516,Z1358,Z1358⟩,⟨(R u45 Z2332 45),(R (R Z7614 u44 44) u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3456⟩,⟨⟨(R (R Z270 u8 8) u22 22),(R (R Z5253 u15 15) u79 79),(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨(R u93 Z1499 93),Z6803,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2524 49),(R (R Z7830 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3799⟩,⟨⟨Z547,(R Z5549 u87 87),Z547,Z547⟩,⟨Z1825,(R (R Z7138 u44 44) u108 108),Z1825,Z1825⟩,(R u56 (R u39 Z2797 39) 56),Z4188⟩,⟨⟨Z959,(R (R Z6002 u44 44) u108 108),Z959,Z959⟩,⟨Z2067,(R (R (R Z7437 u44 44) u80 80) u108 108),Z2067,Z2067⟩,(R u124 (R Z3099 u108 108) 124),Z4595⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5110 u87 87),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1403,Z6596,Z1403,Z1403⟩,⟨(R u109 Z2364 109),Z7702,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3575⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R (R Z5279 u15 15) u79 79),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u29 Z1557 29),(R (R Z6841 u44 44) u108 108),(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2574,Z3868⟩,⟨⟨Z573,Z5620,Z573,Z573⟩,⟨Z1863,(R (R Z7201 u64 64) u80 80),Z1863,Z1863⟩,(R u113 Z2928 113),(R (R Z4216 u15 15) u79 79)⟩,⟨⟨Z1005,(R Z6166 u64 64),Z1005,Z1005⟩,⟨(R Z2158 u44 44),(R Z7464 u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R Z3181 u64 64),Z4672⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5195 u15 15) u79 79) u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1427,(R (R (R Z6651 u44 44) u64 64) u108 108),Z1427,Z1427⟩,⟨(R Z2457 u44 44),Z7737,(R Z2457 u44 44),(R Z2457 u44 44)⟩,Z3671⟩,⟨⟨Z459,(R (R Z5335 u84 84) u87 87),Z459,Z459⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6880 u64 64),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2615 113),Z3970⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5708 u96 96),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1936,(R Z7296 u80 80),Z1936,Z1936⟩,(R u124 Z2987 124),(R (R Z4250 u15 15) u79 79)⟩,⟨⟨(R u86 Z1146 86),(R (R (R Z6321 u44 44) u80 80) u108 108),(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨(R Z2210 u44 44),Z7513,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3242,(R (R (R Z4926 u15 15) u79 79) u96 96)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5230 u15 15) u79 79) u87 87),Z141,Z141⟩,⟨(R u29 Z1481 29),Z6775,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u113 Z2506 113),(R (R (R Z7781 u44 44) u64 64) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3735⟩,⟨⟨Z500,(R Z5375 u84 84),Z500,Z500⟩,⟨Z1762,(R Z7068 u80 80),Z1762,Z1762⟩,Z2734,(R (R Z4123 u15 15) u79 79)⟩,⟨⟨Z796,Z5756,Z796,Z796⟩,⟨Z1976,(R Z7398 u80 80),Z1976,Z1976⟩,(R u124 Z3034 124),Z4448⟩,⟨⟨Z1323,Z6378,Z1323,Z1323⟩,⟨(R u109 Z2315 109),Z7552,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3326,(R (R Z4968 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5068 u15 15) u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1369,(R (R Z6542 u44 44) u108 108),Z1369,Z1369⟩,⟨(R u45 Z2336 45),Z7618,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3491⟩,⟨⟨(R u86 Z283 86),(R (R (R Z5261 u15 15) u79 79) u96 96),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R u29 Z1506 29),Z6812,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2530 49),Z3829⟩,⟨⟨(R Z559 u79 79),(R Z5575 u87 87),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1834,Z7177,Z1834,Z1834⟩,(R (R (R Z2837 u87 87) u103 103) u120 120),(R (R Z4202 u15 15) u79 79)⟩,⟨⟨(R (R Z984 u84 84) u87 87),Z6012,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z7443 u64 64) u80 80),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R u124 (R Z3103 u108 108) 124),Z4602⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5139 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1410,(R (R Z6604 u44 44) u108 108),Z1410,Z1410⟩,⟨(R u45 Z2383 45),Z7707,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3615⟩,⟨⟨(R u72 Z392 72),(R (R Z5292 u15 15) u79 79),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u93 Z1592 93),Z6852,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u49 Z2579 49),Z3876⟩,⟨⟨Z582,(R Z5653 u96 96),Z582,Z582⟩,⟨(R Z1868 u108 108),Z7216,(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2946,(R (R Z4226 u15 15) u79 79)⟩,⟨⟨(R u93 (R u86 Z1076 86) 93),Z6254,(R u93 (R u86 Z1076 86) 93),(R u93 (R u86 Z1076 86) 93)⟩,⟨Z2171,(R (R (R (R Z7473 u44 44) u64 64) u80 80) u108 108),Z2171,Z2171⟩,Z3201,Z4692⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z5199 u15 15) u79 79) u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u124 Z1443 124),Z6676,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R (R Z2461 u44 44) u64 64),Z7744,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,Z3677⟩,⟨⟨Z475,(R Z5343 u84 84),Z475,Z475⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6941 u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2628,(R (R Z4055 u15 15) u79 79)⟩,⟨⟨Z682,(R Z5718 u96 96),Z682,Z682⟩,⟨Z1945,(R (R Z7306 u64 64) u80 80),Z1945,Z1945⟩,Z2997,(R Z4264 u84 84)⟩,⟨⟨(R Z1173 u24 24),(R Z6328 u80 80),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z2236 u108 108),Z7518,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3258,(R (R Z4931 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (R (R Z5236 u15 15) u79 79) u96 96),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u93 Z1487 93),(R Z6784 u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2510 113),(R (R Z7797 u44 44) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3758⟩,⟨⟨Z506,(R Z5385 u84 84),Z506,Z506⟩,⟨(R u39 Z1771 39),(R Z7074 u80 80),(R u39 Z1771 39),(R u39 Z1771 39)⟩,(R u86 Z2769 86),Z4144⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5797,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u39 Z1996 39),(R Z7407 u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z3044,Z4492⟩,⟨⟨Z1336,Z6408,Z1336,Z1336⟩,⟨(R u109 Z2319 109),(R (R Z7581 u44 44) u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3337,Z4992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5077 u84 84) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1383,Z6560,Z1383,Z1383⟩,⟨(R u109 Z2356 109),Z7688,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3500⟩,⟨⟨(R u72 Z288 72),(R (R (R Z5267 u15 15) u79 79) u96 96),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u93 Z1532 93),(R Z6817 u64 64),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2551 113),Z3847⟩,⟨⟨(R Z563 u79 79),Z5593,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1845,(R Z7191 u80 80),Z1845,Z1845⟩,(R u56 Z2846 56),(R (R Z4207 u15 15) u79 79)⟩,⟨⟨Z991,(R (R Z6076 u44 44) u108 108),Z991,Z991⟩,⟨(R u109 Z2116 109),(R Z7453 u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u45 (R u29 Z3121 29) 45),Z4619⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5155,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1414,(R (R Z6632 u44 44) u108 108),Z1414,Z1414⟩,⟨(R u45 Z2394 45),(R (R Z7713 u44 44) u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3619⟩,⟨⟨(R u1 Z408 1),(R (R Z5298 u15 15) u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1629 u64 64),(R (R Z6865 u44 44) u108 108),(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R u49 Z2591 49),Z3880⟩,⟨⟨Z594,(R Z5662 u96 96),Z594,Z594⟩,⟨(R u109 Z1905 109),Z7239,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z2970 u60 60),(R (R Z4231 u15 15) u79 79)⟩,⟨⟨(R u88 (R u86 Z1125 86) 88),Z6270,(R u88 (R u86 Z1125 86) 88),(R u88 (R u86 Z1125 86) 88)⟩,⟨(R Z2184 u108 108),(R Z7483 u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3208,(R Z4905 u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5207 u15 15) u79 79) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1468 29),Z6727,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z7750 u44 44) u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3708⟩,⟨⟨Z488,(R Z5350 u84 84),Z488,Z488⟩,⟨Z1736,Z6988,Z1736,Z1736⟩,(R u124 Z2668 124),(R Z4078 u96 96)⟩,⟨⟨(R Z718 u80 80),(R Z5724 u96 96),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1963,(R (R Z7325 u44 44) u108 108),Z1963,Z1963⟩,(R Z3021 u60 60),(R Z4296 u84 84)⟩,⟨⟨(R u93 Z1287 93),Z6350,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2240 u108 108),Z7536,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3263,(R Z4939 u84 84)⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R Z5241 u15 15) u79 79),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u93 Z1491 93),(R Z6790 u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2514 113),Z7804,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3762⟩,⟨⟨Z510,(R (R Z5521 u87 87) u96 96),Z510,Z510⟩,⟨(R Z1814 u103 103),(R (R Z7088 u44 44) u108 108),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u86 Z2779 86),Z4156⟩,⟨⟨Z907,(R (R Z5926 u44 44) u108 108),Z907,Z907⟩,⟨(R u39 Z2031 39),(R Z7415 u80 80),(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R u124 Z3082 124),(R Z4519 u96 96)⟩,⟨⟨Z1347,(R (R Z6422 u44 44) u108 108),Z1347,Z1347⟩,⟨(R u109 Z2323 109),(R Z7587 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3372,(R Z5010 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5083 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1394,Z6578,Z1394,Z1394⟩,⟨(R u109 Z2360 109),(R Z7696 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3540⟩,⟨⟨Z300,(R (R Z5272 u15 15) u79 79),Z300,Z300⟩,⟨(R u93 Z1536 93),Z6833,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u113 Z2555 113),Z3854⟩,⟨⟨Z567,(R Z5607 u96 96),Z567,Z567⟩,⟨Z1854,(R Z7196 u80 80),Z1854,Z1854⟩,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R (R Z4211 u15 15) u79 79) u96 96)⟩,⟨⟨Z998,Z6126,Z998,Z998⟩,⟨Z2144,(R (R Z7460 u64 64) u80 80),Z2144,Z2144⟩,(R u109 (R u93 Z3151 93) 109),Z4655⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5163,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1419,(R (R Z6640 u44 44) u108 108),Z1419,Z1419⟩,⟨(R u109 Z2420 109),(R (R (R Z7717 u44 44) u64 64) u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3639⟩,⟨⟨(R u65 Z446 65),(R (R Z5306 u15 15) u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1659,Z6869,Z1659,Z1659⟩,(R u113 Z2605 113),Z3884⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5670,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1924,(R (R Z7265 u44 44) u108 108),Z1924,Z1924⟩,(R u124 Z2983 124),(R (R Z4236 u15 15) u79 79)⟩,⟨⟨(R u88 (R u86 Z1135 86) 88),(R Z6298 u80 80),(R u88 (R u86 Z1135 86) 88),(R u88 (R u86 Z1135 86) 88)⟩,⟨(R Z2188 u108 108),Z7495,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R Z3233 u64 64),(R (R (R Z4921 u15 15) u79 79) u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5225 u15 15) u79 79) u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1472 29),Z6758,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z7769 u44 44) u108 108),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3718⟩,⟨⟨Z496,(R (R Z5363 u84 84) u96 96),Z496,Z496⟩,⟨Z1753,Z7011,Z1753,Z1753⟩,(R u113 Z2708 113),Z4104⟩,⟨⟨Z722,(R Z5741 u96 96),Z722,Z722⟩,⟨Z1972,Z7349,Z1972,Z1972⟩,(R u124 Z3030 124),(R Z4426 u96 96)⟩,⟨⟨Z1304,Z6366,Z1304,Z1304⟩,⟨(R u45 Z2303 45),(R (R Z7548 u44 44) u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u124 Z3302 124),(R Z4946 u84 84)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z5247 u15 15) u79 79) u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1495 93),(R (R Z6799 u44 44) u108 108),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2519 113),(R (R Z7819 u44 44) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3767⟩,⟨⟨(R Z533 u15 15),(R (R Z5533 u87 87) u96 96),(R Z533 u15 15),(R Z533 u15 15)⟩,⟨Z1819,(R (R Z7100 u44 44) u108 108),Z1819,Z1819⟩,(R u56 (R u39 Z2790 39) 56),Z4168⟩,⟨⟨(R Z933 u84 84),Z5978,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u56 (R u39 Z2038 39) 56),(R (R Z7422 u64 64) u80 80),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,(R u124 Z3089 124),Z4572⟩,⟨⟨Z1354,Z6500,Z1354,Z1354⟩,⟨(R u109 Z2328 109),Z7601,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3434,(R (R (R Z5059 u15 15) u79 79) u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19926 ok19926)
