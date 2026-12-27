import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s32040 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342661) (lf 57349) (lf 57349)) (node (lf 15771984011) (lf 7379562420672666271798) (lf 15771984011) (lf 15771984011)) (node (lf 4899512329) (lf 140750642962500) (lf 4899512329) (lf 4899512329)) (node (lf 1621353597059760200) (lf 9076861025044543668262) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 42333143932939) (lf 3408255) (lf 42333143932939) (lf 42333143932939)) (node (lf 16308936883) (lf 1130511268005314572) (lf 16308936883) (lf 16308936883)) (node (lf 663625) (lf 747680004065902600) (lf 663625) (lf 663625)) (lf 111830139851395719213236274)) (node (node (lf 117110136283269) (lf 112162400469046) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416639157) (lf 1130504671606538262) (lf 12416639157) (lf 12416639157)) (node (lf 6510256201) (lf 1153030365653811212) (lf 6510256201) (lf 6510256201)) (lf 1007731)) (node (node (lf 85837127663781805736280076) (lf 9298113862040845713436) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12953575607) (lf 1044926383417786406) (lf 12953575607) (lf 12953575607)) (node (lf 141302345490641) (lf 1107975676205760544) (lf 141302345490641) (lf 141302345490641)) (lf 3178765))) (node (node (node (lf 2483101701) (lf 3211609) (lf 2483101701) (lf 2483101701)) (node (lf 130304007577765) (lf 85221546491912) (lf 130304007577765) (lf 130304007577765)) (node (lf 614411) (lf 1044949473161969744) (lf 614411) (lf 614411)) (node (lf 8389501005) (lf 8560181070686570725444) (lf 8389501005) (lf 8389501005))) (node (node (lf 918828892453707914) (lf 139648178307096) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 93091568025198314593337364) (lf 1130484879860072462) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309215443) (lf 130849265942536) (lf 16309215443) (lf 16309215443)) (lf 139104664576213)) (node (node (lf 100615582834823) (lf 116561923440716) (lf 100615582834823) (lf 100615582834823)) (node (lf 516147) (lf 140747891458070) (lf 516147) (lf 516147)) (node (lf 1810587) (lf 1153029266276384782) (lf 1810587) (lf 1810587)) (lf 9445872513899808129212)) (node (node (lf 1315106070263595045) (lf 112162266251316) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 141300197695665) (lf 891809493645049904) (lf 141300197695665) (lf 141300197695665)) (node (lf 1925351) (lf 936856480001851424) (lf 1925351) (lf 1925351)) (lf 3490077))) (node (node (node (lf 1006706695) (lf 3195235) (lf 1006706695) (lf 1006706695)) (node (lf 34637770711055) (lf 138001057775624) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912724082885) (lf 1108013062084804712) (lf 114912724082885) (lf 114912724082885)) (node (lf 1135037413527748780) (lf 8707908146763358076998) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 82814444134824463330082835) (lf 1638472) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 34638441930791) (lf 1130534357884059662) (lf 34638441930791) (lf 34638441930791)) (node (lf 1098999269653364884) (lf 891820483057057800) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 13798700558169410289718)) (node (node (lf 31337759301641) (lf 98966247473176) (lf 31337759301641) (lf 31337759301641)) (node (lf 1400987) (lf 138005084799008) (lf 1400987) (lf 1400987)) (node (lf 6241820749) (lf 9076861015148939018260) (lf 6241820749) (lf 6241820749)) (lf 141304359002337)) (node (node (lf 1324114369164140550) (lf 117661166649416) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 125908377215173) (lf 140749300785200) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241477) (lf 1108015258624950304) (lf 15638241477) (lf 15638241477)) (lf 3375405))) (node (node (node (lf 891803995751956615) (lf 3252619) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 1450033) (lf 138005219033096) (lf 1450033) (lf 1450033)) (node (lf 7449747527) (lf 1130538762373087342) (lf 7449747527) (lf 7449747527)) (node (lf 7449976937) (lf 9076861061328427384936) (lf 7449976937) (lf 7449976937))) (node (node (lf 83418980840616371656237060) (lf 139649520484396) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9076653869361651925158) (lf 1130517865612050452) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068487) (lf 1099008059235991560) (lf 135804653068487) (lf 135804653068487)) (lf 17249001705)) (node (node (lf 101165338640532) (lf 109961632350236) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953559213) (lf 1130531060825522212) (lf 12953559213) (lf 12953559213)) (node (lf 9298167940976408625308) (lf 1153018271696814102) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3293443)) (node (node (lf 15637815461) (lf 6641611587432091074604) (lf 15637815461) (lf 15637815461)) (node (lf 126457260597382) (lf 140749837656120) (lf 126457260597382) (lf 126457260597382)) (node (lf 7449927719) (lf 8560226089090658467876) (lf 7449927719) (lf 7449927719)) (lf 3391803)))) (node (node (node (node (lf 155659) (lf 3293511) (lf 155659) (lf 155659)) (node (lf 59926403964965) (lf 9371909859828724056118) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729796874249) (lf 1044943975603830854) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241481) (lf 8707800048277673082928) (lf 15638241481) (lf 15638241481))) (node (node (lf 9887797121270128132100) (lf 3539327) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1089971177462849682) (lf 1130531059214909452) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 123709085556937) (lf 936831191234035720) (lf 123709085556937) (lf 123709085556937)) (lf 16577880275)) (node (node (lf 7822230218758660702340) (lf 139650191573046) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515703) (lf 1130512368188047382) (lf 1515703) (lf 1515703)) (node (lf 1549285556453179416) (lf 1153051256375050252) (lf 1549285556453179416) (lf 1549285556453179416)) (lf 2056435)) (node (node (lf 990878240020267148) (lf 109962706092076) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 17114325175) (lf 1071947981182058534) (lf 17114325175) (lf 17114325175)) (node (lf 140752589668572) (lf 1107976775717404704) (lf 140752589668572) (lf 140752589668572)) (lf 3162383))) (node (node (node (lf 4630618117) (lf 3391835) (lf 4630618117) (lf 4630618117)) (node (lf 6936768500368374268044) (lf 85222083428360) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128656552321162) (lf 1071971070926241872) (lf 128656552321162) (lf 128656552321162)) (node (lf 139104127639757) (lf 8560226106682844512324) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3154239499) (lf 98966515908636) (lf 3154239499) (lf 3154239499)) (node (lf 101716973625493) (lf 1130494775464869902) (lf 101716973625493) (lf 101716973625493)) (node (lf 6241820741) (lf 936838887815544840) (lf 6241820741) (lf 6241820741)) (lf 16980549813)) (node (node (lf 963853893275631750) (lf 123159530176596) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1564861) (lf 96767425511456) (lf 1564861) (lf 1564861)) (node (lf 1826971) (lf 1153003977911222292) (lf 1826971) (lf 1826971)) (lf 14093884496544902398014)) (node (node (lf 12148121765) (lf 139650057355316) (lf 12148121765) (lf 12148121765)) (node (lf 1153027620231119024) (lf 1044931880975925296) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1876069) (lf 936857579513495584) (lf 1876069) (lf 1876069)) (lf 3195173))) (node (node (node (lf 1543626759) (lf 3309929) (lf 1543626759) (lf 1543626759)) (node (lf 97318524477583) (lf 138001997414408) (lf 97318524477583) (lf 97318524477583)) (node (lf 121510062301381) (lf 1071986464089030764) (lf 121510062301381) (lf 121510062301381)) (node (lf 909359) (lf 1153051260267364422) (lf 909359) (lf 909359))) (node (node (lf 14161207443) (lf 1835104) (lf 14161207443) (lf 14161207443)) (node (lf 30239992635415) (lf 698140415546802196) (lf 30239992635415) (lf 30239992635415)) (node (lf 1761367) (lf 1071964470836232200) (lf 1761367) (lf 1761367)) (lf 16577880247)) (node (node (lf 2214797333) (lf 116558433779736) (lf 2214797333) (lf 2214797333)) (node (lf 1548349) (lf 138005219033120) (lf 1548349) (lf 1548349)) (node (lf 6241755165) (lf 828744798566613014) (lf 6241755165) (lf 6241755165)) (lf 141304358772929)) (node (node (lf 12282290311) (lf 117661435084876) (lf 12282290311) (lf 12282290311)) (node (lf 1026937276964864197) (lf 891813891691561016) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 15906676901) (lf 1108019656671526944) (lf 15906676901) (lf 15906676901)) (lf 3522861))) (node (node (node (lf 9740205143286557491204) (lf 3449251) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4362477613) (lf 17181925384) (lf 4362477613) (lf 4362477613)) (node (lf 7449698375) (lf 140753864188020) (lf 7449698375) (lf 7449698375)) (node (lf 7449944113) (lf 1153056760107286632) (lf 7449944113) (lf 7449944113))) (node (node (lf 99516339626131) (lf 112161863598126) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653868811560468630) (lf 1071941933398343700) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553951430) (lf 140753863868424) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 17248985273)) (node (node (lf 237595) (lf 138548935098396) (lf 237595) (lf 237595)) (node (lf 12685058205) (lf 1098968479434702884) (lf 12685058205) (lf 12685058205)) (node (lf 8523620447) (lf 8707745990788493377558) (lf 8523620447) (lf 8523620447)) (lf 3482023)) (node (node (lf 127555161342116) (lf 7527082324569524437036) (lf 127555161342116) (lf 127555161342116)) (node (lf 4899528773) (lf 936856485035114564) (lf 4899528773) (lf 4899528773)) (node (lf 16040927463) (lf 9076734923155465437220) (lf 16040927463) (lf 16040927463)) (lf 3522875)))) (node (node (node (node (lf 1204357) (lf 3457357) (lf 1204357) (lf 1204357)) (node (lf 59926672416781) (lf 9298077853035035983936) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107132035271) (lf 1071965573368102982) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449976939) (lf 1153029269094957112) (lf 7449976939) (lf 7449976939))) (node (node (lf 112711552835723) (lf 95667712540696) (lf 112711552835723) (lf 112711552835723)) (node (lf 29140480991253) (lf 1130534357749841932) (lf 29140480991253) (lf 29140480991253)) (node (lf 15034097864) (lf 1107967979624251400) (lf 15034097864) (lf 15034097864)) (lf 68727329169461)) (node (node (lf 47832447000599) (lf 117660629778496) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416622745) (lf 1062934734277804054) (lf 12416622745) (lf 12416622745)) (node (lf 761931) (lf 747675606019473422) (lf 761931) (lf 761931)) (lf 14020088513050675216444)) (node (node (lf 35736342732825) (lf 138550008840236) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738222010417) (lf 1107976778201088038) (lf 35738222010417) (lf 35738222010417)) (node (lf 843877) (lf 1107982273275625504) (lf 843877) (lf 843877)) (lf 3195157))) (node (node (node (lf 10000375941) (lf 3539291) (lf 10000375941) (lf 10000375941)) (node (lf 8707709974640019669132) (lf 16844587016) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388872717) (lf 1130538760359821392) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590573) (lf 1153049061109858372) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 95667109314694) (lf 116558702215196) (lf 95667109314694) (lf 95667109314694)) (node (lf 6936804533563976614036) (lf 1130511268139532302) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327135043605) (lf 891803990382395400) (lf 64327135043605) (lf 64327135043605)) (lf 139104664461493)) (node (node (lf 963870385950048390) (lf 139653010145376) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056381) (lf 107762541953056) (lf 2056381) (lf 2056381)) (node (lf 2056395) (lf 1062930883167911956) (lf 2056395) (lf 2056395)) (lf 140204310388959)) (node (node (lf 15369412773) (lf 139650191573046) (lf 15369412773) (lf 15369412773)) (node (lf 55531042086981) (lf 1130533260654116912) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047258149) (lf 1062963868517138464) (lf 7047258149) (lf 7047258149)) (lf 3326245))) (node (node (node (lf 4764917767) (lf 3408241) (lf 4764917767) (lf 4764917767)) (node (lf 131404458746023) (lf 138004279394312) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306960629957) (lf 1108015258624950299) (lf 130306960629957) (lf 130306960629957)) (node (lf 140203773485231) (lf 1153056757825585222) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 29139004465171) (lf 98967589650476) (lf 29139004465171) (lf 29139004465171)) (node (lf 93696104730988573316399126) (lf 1130494775867523092) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 7986667543) (lf 1062958370958917640) (lf 7986667543) (lf 7986667543)) (lf 16577781975)) (node (node (lf 31338296188937) (lf 7379508360984463310872) (lf 31338296188937) (lf 31338296188937)) (node (lf 8389140541) (lf 792723704772952100) (lf 8389140541) (lf 8389140541)) (node (lf 16980386013) (lf 1062931982679539734) (lf 16980386013) (lf 16980386013)) (lf 17248821441)) (node (node (lf 1035927981531652230) (lf 123159530176596) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1026937276964839556) (lf 1130531062167699512) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 9003074085041038983332) (lf 7674674287159932289060) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3424565))) (node (node (node (lf 1006739467) (lf 3391869) (lf 1006739467) (lf 1006739467)) (node (lf 12953460911) (lf 698140415009931276) (lf 12953460911) (lf 12953460911)) (node (lf 12322920481182422974478) (lf 140746883694600) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 7315529777) (lf 1153056760375722092) (lf 7315529777) (lf 7315529777))) (node (node (lf 99516339658901) (lf 109963242962996) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737953558553) (lf 1130538756333289492) (lf 35737953558553) (lf 35737953558553)) (node (lf 1108007568553853078) (lf 1153003977374351372) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1153056760913526968)) (node (node (lf 1269907) (lf 7084360458003596869660) (lf 1269907) (lf 1269907)) (node (lf 16980091037) (lf 1130500274633703462) (lf 16980091037) (lf 16980091037)) (node (lf 15101321431) (lf 9076734915458884042774) (lf 15101321431) (lf 15101321431)) (lf 3211529)) (node (node (lf 3154485291) (lf 7822320301741961707564) (lf 3154485291) (lf 3154485291)) (node (lf 44535120453641) (lf 1062957274601717828) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577847527) (lf 1153022670817132582) (lf 16577847527) (lf 16577847527)) (lf 3473729)))) (node (node (node (node (lf 80273610948740) (lf 3490127) (lf 80273610948740) (lf 80273610948740)) (node (lf 90673421238059478307651620) (lf 7822338331533634011208) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 127556839325892) (lf 1107994370387132486) (lf 127556839325892) (lf 127556839325892)) (node (lf 16040943819) (lf 1153035866164822072) (lf 16040943819) (lf 16040943819))) (node (node (lf 112711552966797) (lf 112160387203096) (lf 112711552966797) (lf 112711552966797)) (node (lf 64325255864357) (lf 1130538755796418572) (lf 64325255864357) (lf 64325255864357)) (node (lf 7718232147) (lf 108856349032456) (lf 7718232147) (lf 7718232147)) (lf 13724936101521842143284)) (node (node (lf 84023517546404981246148614) (lf 116561655005256) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1581241) (lf 1098963531296833558) (lf 1581241) (lf 1581241)) (node (lf 1827037) (lf 1071934784021987342) (lf 1827037) (lf 1827037)) (lf 141304224653533)) (node (node (lf 1297071879269613592) (lf 117659421818926) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 11806208975238779568160) (lf 828759098861748272) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1594336947366314084) (lf 1071957873766367264) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3326231))) (node (node (node (lf 13221666949) (lf 3490145) (lf 13221666949) (lf 13221666949)) (node (lf 26941189316623) (lf 137999849668616) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114947140) (lf 1071984265065775208) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1135037413930598572) (lf 1153055658179723332) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1204243) (lf 1425454) (lf 1204243) (lf 1204243)) (node (lf 9002857884217955877012) (lf 1130531059349127182) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510330671253) (lf 140749299908616) (lf 121510330671253) (lf 121510330671253)) (lf 69826975031351)) (node (node (lf 31337759301653) (lf 6715317487938654404632) (lf 31337759301653) (lf 31337759301653)) (node (lf 2056383) (lf 138004279394336) (lf 2056383) (lf 2056383)) (node (lf 6510321749) (lf 8707754996888236507156) (lf 6510321749) (lf 6510321749)) (lf 9445881521099733975230)) (node (node (lf 1026919682631049348) (lf 117660629778496) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 11953940565911115702276) (lf 1098975076504469552) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7852564517) (lf 140751447654432) (lf 7852564517) (lf 7852564517)) (lf 3260711))) (node (node (node (lf 13355835527) (lf 3539315) (lf 13355835527) (lf 13355835527)) (node (lf 8781442908838841073806) (lf 138004682096648) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707800064226900869260) (lf 140754334613612) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407344877742) (lf 1153051260938453072) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 46732801155093) (lf 112161729380396) (lf 46732801155093) (lf 46732801155093)) (node (lf 100617327796375) (lf 1130504671472320532) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038389123694614) (lf 1062963868517138440) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 9372058511608756486326)) (node (node (lf 101715094462613) (lf 94568469331996) (lf 101715094462613) (lf 101715094462613)) (node (lf 4094009373) (lf 1130512369127571492) (lf 4094009373) (lf 4094009373)) (node (lf 14832803997) (lf 7674584207470803320854) (lf 14832803997) (lf 14832803997)) (lf 3195139)) (node (node (lf 12416589991) (lf 139652339056726) (lf 12416589991) (lf 12416589991)) (node (lf 127008023060679) (lf 1130534360702631992) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274567) (lf 7674737337554715590692) (lf 7047274567) (lf 7047274567)) (lf 3211577))) (node (node (node (lf 13624270987) (lf 3506557) (lf 13624270987) (lf 13624270987)) (node (lf 3691421747) (lf 1130494775330652172) (lf 3691421747) (lf 3691421747)) (node (lf 5436448841) (lf 828743699054886920) (lf 5436448841) (lf 5436448841)) (lf 1657385143260282928)) (node (node (lf 117110136316053) (lf 138550545711156) (lf 117110136316053) (lf 117110136316053)) (node (lf 1405158271937331224) (lf 747682760361295894) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 5839167513) (lf 1153011673955860492) (lf 5839167513) (lf 5839167513)) (lf 140753864818872)) (node (node (lf 33537319477261) (lf 9297969746852769595420) (lf 33537319477261) (lf 33537319477261)) (node (lf 8523358271) (lf 891803996086911014) (lf 8523358271) (lf 8523358271)) (node (lf 1843297) (lf 9076861016248450646038) (lf 1843297) (lf 1843297)) (lf 3326217)) (node (node (lf 11611234443) (lf 7527091332868290822190) (lf 11611234443) (lf 11611234443)) (node (lf 5436416069) (lf 1098986071620747332) (lf 5436416069) (lf 5436416069)) (node (lf 16577781927) (lf 1153030367398641702) (lf 16577781927) (lf 16577781927)) (lf 3178821))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 155653) (lf 155653)) (node (lf 1417261) (lf 7822284278442500816950) (lf 1417261) (lf 1417261)) (node (lf 57729259970569) (lf 140754334285892) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257865) (lf 1153022671488221232) (lf 15638257865) (lf 15638257865))) (node (node (lf 42334217805837) (lf 3441023) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282388627) (lf 891797947766325260) (lf 12282388627) (lf 12282388627)) (node (lf 794705) (lf 792716001010696200) (lf 794705) (lf 794705)) (lf 16577896691)) (node (node (lf 6641530511650192507012) (lf 116560447045686) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106115288719513) (lf 882790749182656534) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510256153) (lf 1153049057351761932) (lf 6510256153) (lf 6510256153)) (lf 1007723)) (node (node (lf 85837127663780156267462668) (lf 95669054717996) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953575599) (lf 1130531060959739942) (lf 12953575599) (lf 12953575599)) (node (lf 141302345474257) (lf 792724797103849504) (lf 141302345474257) (lf 141302345474257)) (lf 3195149))) (node (node (node (lf 4630585349) (lf 3277145) (lf 4630585349) (lf 4630585349)) (node (lf 130304007577741) (lf 137998104625160) (lf 130304007577741) (lf 130304007577741)) (node (lf 15772262603) (lf 1130531063778312272) (lf 15772262603) (lf 15772262603)) (node (lf 8389500973) (lf 8707755023276515573828) (lf 8389500973) (lf 8389500973))) (node (node (lf 7527046286980775231620) (lf 1277980) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93091568025196665124454420) (lf 698140415144149006) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14430134419) (lf 135247849324552) (lf 14430134419) (lf 14430134419)) (lf 139104664576181)) (node (node (lf 118207768879239) (lf 123158993305676) (lf 118207768879239) (lf 118207768879239)) (node (lf 516139) (lf 140754333909014) (lf 516139) (lf 516139)) (node (lf 1827027) (lf 9076861011850404134926) (lf 1827027) (lf 1827027)) (lf 9335178535360133824700)) (node (node (lf 1315106069726666756) (lf 116560312827956) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 869299194305118384) (lf 1130512369932877872) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990887) (lf 1044942872669356064) (lf 1990887) (lf 1990887)) (lf 3522845))) (node (node (node (lf 1543577607) (lf 3178857) (lf 1543577607) (lf 1543577607)) (node (lf 61026049777679) (lf 107762541953032) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724082829) (lf 1130538761970434152) (lf 114912724082829) (lf 114912724082829)) (node (lf 1957999) (lf 1153049061244076102) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 1671244) (lf 10134659219) (lf 10134659219)) (node (lf 31339772698647) (lf 1107970730014720014) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098995421161226388) (lf 936856480001851400) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 13798732086115580952630)) (node (node (lf 1677910025) (lf 105563317338136) (lf 1677910025) (lf 1677910025)) (node (lf 2056363) (lf 135247849324571) (lf 2056363) (lf 2056363)) (node (lf 8389369941) (lf 1153051256911921172) (lf 8389369941) (lf 8389369941)) (lf 141304359002305)) (node (node (lf 12282355879) (lf 138551887888456) (lf 12282355879) (lf 12282355879)) (node (lf 117111478853765) (lf 140754334122032) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241445) (lf 140753326932000) (lf 15638241445) (lf 15638241445)) (lf 3391789))) (node (node (node (lf 1188963496369373188) (lf 3277175) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 35737416622125) (lf 17180090376) (lf 35737416622125) (lf 35737416622125)) (node (lf 5436399631) (lf 140753461534830) (lf 5436399631) (lf 5436399631)) (node (lf 7449976913) (lf 1153051262549065832) (lf 7449976913) (lf 7449976913))) (node (node (lf 86321931657363) (lf 100067235512366) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653869361651925142) (lf 1044920335634071572) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122609976533143) (lf 1108015258624950280) (lf 122609976533143) (lf 122609976533143)) (lf 17249001657)) (node (node (lf 12349284502) (lf 112160655638556) (lf 12349284502) (lf 12349284502)) (node (lf 12953559197) (lf 1062939682415673380) (lf 12953559197) (lf 12953559197)) (node (lf 1826911) (lf 7674674279463350894614) (lf 1826911) (lf 1826911)) (lf 3350935)) (node (node (lf 15637880997) (lf 7822203208151649861676) (lf 15637880997) (lf 15637880997)) (node (lf 1035945575462789254) (lf 140754334187576) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7986798663) (lf 8707800041680603316260) (lf 7986798663) (lf 7986798663)) (lf 3440955)))) (node (node (node (node (lf 1161938600137375748) (lf 3342663) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 33538393350181) (lf 7822320312737077985344) (lf 33538393350181) (lf 33538393350181)) (node (lf 7047028745) (lf 1130531063107223622) (lf 7047028745) (lf 7047028745)) (node (lf 1908965) (lf 8781587024572645507120) (lf 1908965) (lf 1908965))) (node (node (lf 9887797121271134789636) (lf 85772107743256) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 1482805) (lf 1062934733606715404) (lf 1482805) (lf 1482805)) (node (lf 123159329734856) (lf 1044917583901540360) (lf 123159329734856) (lf 123159329734856)) (lf 9224480056519836713138)) (node (node (lf 7822230220957683957892) (lf 109964048269376) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416639129) (lf 936833944711200790) (lf 12416639129) (lf 12416639129)) (node (lf 1549291054145536024) (lf 1153055654421626892) (lf 1549291054145536024) (lf 1549291054145536024)) (lf 2056427)) (node (node (lf 990895282651873428) (lf 112161729380396) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 17114325167) (lf 1130534359494672422) (lf 17114325167) (lf 17114325167)) (node (lf 1153045214564942032) (lf 140748628738080) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3244303))) (node (node (node (lf 2483200005) (lf 3440987) (lf 2483200005) (lf 2483200005)) (node (lf 8707709976289488486564) (lf 137998641561608) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1679437) (lf 1130534362313244752) (lf 1679437) (lf 1679437)) (node (lf 139104127639725) (lf 8707800059272789360708) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1215997189164187654) (lf 100066027552796) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 134702591025317) (lf 792718756098211854) (lf 134702591025317) (lf 134702591025317)) (node (lf 7852433477) (lf 1062939679260966920) (lf 7852433477) (lf 7852433477)) (lf 16443547861)) (node (node (lf 963870386017198226) (lf 138552693194836) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1548467) (lf 138000520839200) (lf 1548467) (lf 1548467)) (node (lf 1728715) (lf 828743699054985236) (lf 1728715) (lf 1728715)) (lf 14093884496544365527102)) (node (node (lf 11611185285) (lf 105565330604086) (lf 11611185285) (lf 11611185285)) (node (lf 1153027620096901296) (lf 1130531061630828592) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7315726437) (lf 1044943972181000224) (lf 7315726437) (lf 7315726437)) (lf 3227941))) (node (node (node (lf 2617368583) (lf 3342697) (lf 2617368583) (lf 2617368583)) (node (lf 131403519221927) (lf 114359611817992) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306155323589) (lf 1130534364192292972) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449960495) (lf 9003083073541012045894) (lf 7449960495) (lf 7449960495))) (node (node (lf 7748434236364146507923) (lf 2064508) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 137998641659924) (lf 34638307581975) (lf 34638307581975)) (node (lf 5839151175) (lf 140750642249736) (lf 5839151175) (lf 5839151175)) (lf 17114783975)) (node (node (lf 31337759285257) (lf 138548666662936) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362575925) (lf 17181138976) (lf 4362575925) (lf 4362575925)) (node (lf 8389369885) (lf 891795194289324054) (lf 8389369885) (lf 8389369885)) (lf 17249050849)) (node (node (lf 15503515783) (lf 138552156323916) (lf 15503515783) (lf 15503515783)) (node (lf 954875284611965060) (lf 1130512370469748792) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16443547845) (lf 140753998102560) (lf 16443547845) (lf 16443547845)) (lf 3457327))) (node (node (node (lf 1188989885655097350) (lf 3187075) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 1369129474381430828) (lf 698136016963354636) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 7449862215) (lf 140754334679156) (lf 7449862215) (lf 7449862215)) (node (lf 7449747505) (lf 9076870070726705397868) (lf 7449747505) (lf 7449747505))) (node (node (lf 117108525670547) (lf 123156980039726) (lf 117108525670547) (lf 117108525670547)) (node (lf 1515577) (lf 1130534358286712852) (lf 1515577) (lf 1515577)) (node (lf 999917328870719638) (lf 140753998102536) (lf 999917328870719638) (lf 999917328870719638)) (lf 16443580601)) (node (node (lf 221203) (lf 139648446742556) (lf 221203) (lf 221203)) (node (lf 16980091061) (lf 140748495478820) (lf 16980091061) (lf 16980091061)) (node (lf 778327) (lf 1153029266813255702) (lf 778327) (lf 778327)) (lf 3514795)) (node (node (lf 127555698213028) (lf 7822230229749414133804) (lf 127555698213028) (lf 127555698213028)) (node (lf 57729259987013) (lf 1130517868833275972) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 1153035864822644772) (lf 16577798375) (lf 16577798375)) (lf 3350935)))) (node (node (node (node (lf 1138823) (lf 3539277) (lf 1138823) (lf 1138823)) (node (lf 33538124849165) (lf 9298113881832055013440) (lf 33538124849165) (lf 33538124849165)) (node (lf 128107132035269) (lf 1130534361642156102) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040960235) (lf 8707755016679445807160) (lf 16040960235) (lf 16040960235))) (node (node (lf 95118293049477) (lf 98966247473176) (lf 95118293049477) (lf 95118293049477)) (node (lf 64324987412517) (lf 1098963530625744908) (lf 64324987412517) (lf 64324987412517)) (node (lf 123159329734856) (lf 140747554865160) (lf 123159329734856) (lf 123159329734856)) (lf 13724936101522781667380)) (node (node (lf 47832446984211) (lf 138551351017536) (lf 47832446984211) (lf 47832446984211)) (node (lf 1515701) (lf 1130533258909286422) (lf 1515701) (lf 1515701)) (node (lf 778315) (lf 792711602964267022) (lf 778315) (lf 778315)) (lf 14020088513050138345532)) (node (node (lf 53328528777241) (lf 139649520484396) (lf 53328528777241) (lf 53328528777241)) (node (lf 35738221944865) (lf 1130538757541249062) (lf 35738221944865) (lf 35738221944865)) (node (lf 942181) (lf 140749299908640) (lf 942181) (lf 942181)) (lf 3277077))) (node (node (node (lf 11074117765) (lf 3318163) (lf 11074117765) (lf 11074117765)) (node (lf 8707709976289488437388) (lf 90170355646472) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 51132727140365) (lf 140751448268880) (lf 51132727140365) (lf 51132727140365)) (node (lf 130307497500845) (lf 9003074065242245660740) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11678113930) (lf 138548935098396) (lf 11678113930) (lf 11678113930)) (node (lf 9002857885867424759972) (lf 891797947900542990) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470319301) (lf 1044926379994693640) (lf 134704470319301) (lf 134704470319301)) (lf 139104664330421)) (node (node (lf 1253401) (lf 139654889193596) (lf 1253401) (lf 1253401)) (node (lf 1564851) (lf 138001863180320) (lf 1564851) (lf 1564851)) (node (lf 1663131) (lf 1107966880112705556) (lf 1663131) (lf 1663131)) (lf 140203773386943)) (node (node (lf 15369281669) (lf 109964048269376) (lf 15369281669) (lf 15369281669)) (node (lf 11953868503918762827780) (lf 1071953478740197424) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 7315693637) (lf 1071971067906097184) (lf 7315693637) (lf 7315693637)) (lf 3162407))) (node (node (node (lf 4765048839) (lf 3457393) (lf 4765048839) (lf 4765048839)) (node (lf 131403384938639) (lf 129752774836232) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886822541) (lf 1108015261108060268) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203773452463) (lf 8707908152260916215888) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46731190509587) (lf 100067101294636) (lf 46731190509587) (lf 46731190509587)) (node (lf 101717107859607) (lf 792718756500865044) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426781003847) (lf 1071965570347876360) (lf 65426781003847) (lf 65426781003847)) (lf 16577781943)) (node (node (lf 2214797321) (lf 7822230218754297856024) (lf 2214797321) (lf 2214797321)) (node (lf 4094074925) (lf 828752501791981604) (lf 4094074925) (lf 4094074925)) (node (lf 15101304989) (lf 1071939182068498454) (lf 15101304989) (lf 15101304989)) (lf 1157564759124213952)) (node (node (lf 11879637157) (lf 138552693194836) (lf 11879637157) (lf 11879637157)) (node (lf 1630279) (lf 1062950677531951160) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 1153022670682914852) (lf 1892455) (lf 1892455)) (lf 3408183))) (node (node (node (lf 80396297311661228071944203) (lf 3416479) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 12953460909) (lf 85221546655756) (lf 12953460909) (lf 12953460909)) (node (lf 12322920488879407054862) (lf 140747017928712) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 7047094321)) (node (node (lf 117108525703317) (lf 112162266251316) (lf 117108525703317) (lf 117108525703317)) (node (lf 35737953542169) (lf 140747891441684) (lf 35737953542169) (lf 35737953542169)) (node (lf 9076798001593970114710) (lf 1062926485121400844) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 140753999134904)) (node (node (lf 1269899) (lf 7379508363183486566428) (lf 1269899) (lf 1269899)) (node (lf 1564735) (lf 1130504672680280102) (lf 1564735) (lf 1564735)) (node (lf 17114603743) (lf 1153035863883120662) (lf 17114603743) (lf 17114603743)) (lf 3227913)) (node (node (lf 3154468875) (lf 7822338316140471222316) (lf 3154468875) (lf 3154468875)) (node (lf 7047028807) (lf 1130533261996294212) (lf 7047028807) (lf 7047028807)) (node (lf 16040911047) (lf 8707745999584586399782) (lf 16040911047) (lf 16040911047)) (lf 3506497)))) (node (node (node (node (lf 1089541) (lf 3539279) (lf 1089541) (lf 1089541)) (node (lf 90673421238059478307651596) (lf 16844546056) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 127557309112518) (lf 1130538759688732742) (lf 127557309112518) (lf 127557309112518)) (node (lf 9224444023324234301610) (lf 9076861034940148318264) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 774704907278172292) (lf 116558433779736) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 64325255864341) (lf 140747891376140) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430150867) (lf 114354578259976) (lf 14430150867) (lf 14430150867)) (lf 16980549875)) (node (node (lf 10256777044238889312262) (lf 117661166649416) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12953526425) (lf 1130537656955863062) (lf 12953526425) (lf 12953526425)) (node (lf 1810643) (lf 1107963581577822222) (lf 1810643) (lf 1810643)) (lf 9445872513900345131228)) (node (node (lf 1297089473536073752) (lf 123156980039726) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 11806208975238779502624) (lf 1130504673351368752) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1892581) (lf 1107986671322202144) (lf 1892581) (lf 1892581)) (lf 3375389))) (node (node (node (lf 13221798021) (lf 3514795) (lf 13221798021) (lf 13221798021)) (node (lf 61026184060967) (lf 96767425511432) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827885064449117683724) (lf 1130534363923857512) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1067481769849749676) (lf 8560226107782356140102) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1543675923) (lf 1474612) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424645268) (lf 1062934733740933134) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470204565) (lf 936849882931986440) (lf 134704470204565) (lf 134704470204565)) (lf 13798732086116386390102)) (node (node (lf 1677910037) (lf 9297861658262689251352) (lf 1677910037) (lf 1677910037)) (node (lf 1466539) (lf 129752774836256) (lf 1466539) (lf 1466539)) (node (lf 6510321741) (lf 1153030366190682132) (lf 6510321741) (lf 6510321741)) (lf 9445881521099197104318)) (node (node (lf 1368103) (lf 123158187999296) (lf 1368103) (lf 1368103)) (node (lf 117111747322053) (lf 1130537658700693552) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778560549) (lf 1108013059601661984) (lf 6778560549) (lf 6778560549)) (lf 3309863))) (node (node (node (lf 11208417415) (lf 3195253) (lf 11208417415) (lf 11208417415)) (node (lf 8781505959783715651726) (lf 134150821412872) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854109071898132620) (lf 1099009161364930670) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139654017663150) (lf 1153052360450097232) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 46732801187861) (lf 116559775957036) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642742935) (lf 882790749048438804) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116164807) (lf 140751447654408) (lf 135804116164807) (lf 135804116164807)) (lf 17249001717)) (node (node (lf 101165338640532) (lf 95667980976156) (lf 101165338640532) (lf 101165338640532)) (node (lf 8389107757) (lf 936838892849070116) (lf 8389107757) (lf 8389107757)) (node (lf 16980353229) (lf 1153011674626949142) (lf 16980353229) (lf 16980353229)) (lf 3219847)) (node (node (lf 15637815463) (lf 138553498501216) (lf 15637815463) (lf 15637815463)) (node (lf 118210990497927) (lf 1130537659237564472) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274535) (lf 8707755005684329529380) (lf 7047274535) (lf 7047274535)) (lf 3277113))) (node (node (node (lf 7453250302387237781643) (lf 3539325) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3691405331) (lf 792718755963994124) (lf 3691405331) (lf 3691405331)) (node (lf 6510223437) (lf 1062930883167813640) (lf 6510223437) (lf 6510223437)) (lf 1657385142991847472)) (node (node (lf 99516339626117) (lf 139650057355316) (lf 99516339626117) (lf 99516339626117)) (node (lf 1405158271937314840) (lf 1130494776001740822) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 6510272585) (lf 1153012773467504652) (lf 6510272585) (lf 6510272585)) (lf 2056315)) (node (node (lf 51129505521677) (lf 9371756723147742019612) (lf 51129505521677) (lf 51129505521677)) (node (lf 4228309039) (lf 1130512369261789222) (lf 4228309039) (lf 4228309039)) (node (lf 53332555735073) (lf 1153055655092715542) (lf 53332555735073) (lf 53332555735073)) (lf 3457291)) (node (node (lf 15772000427) (lf 7896026214343152943150) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874309) (lf 1130537660042870852) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 1153035864956862502) (lf 15503777959) (lf 15503777959)) (lf 3195205))))) (node (node (node (node (node (lf 90119) (lf 3227975) (lf 90119) (lf 90119)) (node (lf 26941055131685) (lf 7896107283534492270646) (lf 26941055131685) (lf 26941055131685)) (node (lf 7047094345) (lf 936857584546742342) (lf 7047094345) (lf 7047094345)) (node (lf 1908967) (lf 1153029268558086192) (lf 1908967) (lf 1908967))) (node (node (lf 9887652997285959254020) (lf 3473791) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 16308953267) (lf 936833944040112140) (lf 16308953267) (lf 16308953267)) (node (lf 6510223437) (lf 828744798566531080) (lf 6510223437) (lf 6510223437)) (lf 16443662547)) (node (node (lf 7822122132367603810436) (lf 123157516910646) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953526455) (lf 1130511268676403222) (lf 12953526455) (lf 12953526455)) (node (lf 5704851481) (lf 8781713105571002810380) (lf 5704851481) (lf 5704851481)) (lf 2072827)) (node (node (lf 121506572181645) (lf 100067101294636) (lf 121506572181645) (lf 121506572181645)) (node (lf 17114341567) (lf 1062940781927301158) (lf 17114341567) (lf 17114341567)) (node (lf 1153045214564942032) (lf 936839987327189024) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3244301))) (node (node (node (lf 1409392645) (lf 3342681) (lf 1409392645) (lf 1409392645)) (node (lf 130304812884133) (lf 85221680726024) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758980235) (lf 1062963871671484496) (lf 13758980235) (lf 13758980235)) (node (lf 7315497005) (lf 8781541999571487998020) (lf 7315497005) (lf 7315497005))) (node (node (lf 918828892453707908) (lf 94568469331996) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 99517816152213) (lf 738675560569667598) (lf 99517816152213) (lf 99517816152213)) (node (lf 1089988771796639890) (lf 17180131336) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 16980549861)) (node (node (lf 118209782161559) (lf 138552156323916) (lf 118209782161559) (lf 118209782161559)) (node (lf 417835) (lf 90170355646496) (lf 417835) (lf 417835)) (node (lf 1827019) (lf 675621310113693716) (lf 1827019) (lf 1827019)) (lf 2089087)) (node (node (lf 1315106070263537668) (lf 117659824472116) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 1153027620231151800) (lf 936845489918836784) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990891) (lf 1062957271447273504) (lf 1990891) (lf 1990891)) (lf 3244321))) (node (node (node (lf 2617319431) (lf 3211625) (lf 2617319431) (lf 2617319431)) (node (lf 91277957943850287122169870) (lf 138001863180296) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130305886871749) (lf 140753058881640) (lf 130305886871749) (lf 130305886871749)) (node (lf 1040495) (lf 9003074066341757288518) (lf 1040495) (lf 1040495))) (node (node (lf 12013707411) (lf 1736788) (lf 12013707411) (lf 12013707411)) (node (lf 65424767508519) (lf 140747891392526) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002017000365523092) (lf 1044942872669356040) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17114783987)) (node (node (lf 3825410071) (lf 109961363914776) (lf 3825410071) (lf 3825410071)) (node (lf 2056347) (lf 135250333057056) (lf 2056347) (lf 2056347)) (node (lf 6241820701) (lf 1153055654958497812) (lf 6241820701) (lf 6241820701)) (lf 17249067233)) (node (node (lf 11745419399) (lf 139651399532616) (lf 11745419399) (lf 11745419399)) (node (lf 125908377247941) (lf 882806692436803640) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443613413) (lf 1108016358136594464) (lf 16443613413) (lf 16443613413)) (lf 3440941))) (node (node (node (lf 9740205143286557491204) (lf 3309943) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3288719405) (lf 17181138952) (lf 3288719405) (lf 3288719405)) (node (lf 6376005647) (lf 140754334629998) (lf 6376005647) (lf 6376005647)) (node (lf 7449976881) (lf 1153052362060709992) (lf 7449976881) (lf 7449976881))) (node (node (lf 99516071190675) (lf 105564793733166) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076626847213796245654) (lf 1130531059751780372) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804653068439) (lf 140753326931976) (lf 135804653068439) (lf 135804653068439)) (lf 16577798329)) (node (node (lf 12349284500) (lf 116558702215196) (lf 12349284500) (lf 12349284500)) (node (lf 16980123837) (lf 1130533259848810532) (lf 16980123837) (lf 16980123837)) (node (lf 6510338135) (lf 8781478923887937257494) (lf 6510338135) (lf 6510338135)) (lf 3416479)) (node (node (lf 15637881009) (lf 7895990184446622285868) (lf 15637881009) (lf 15637881009)) (node (lf 126458200121478) (lf 891820488761327684) (lf 126458200121478) (lf 126458200121478)) (node (lf 7986798631) (lf 8781587017975575740452) (lf 7986798631) (lf 7986798631)) (lf 3473723)))) (node (node (node (node (lf 1106053) (lf 3391821) (lf 1106053) (lf 1106053)) (node (lf 26941055082509) (lf 9298059838636526469184) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455614661) (lf 1062958374113345606) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908937) (lf 9076861030542101807152) (lf 1908937) (lf 1908937))) (node (node (lf 95118293049483) (lf 1245208) (lf 95118293049483) (lf 95118293049483)) (node (lf 31339638579237) (lf 1130533258238197772) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027423944) (lf 1062931982679457800) (lf 14027423944) (lf 14027423944)) (lf 2007157)) (node (node (lf 7822230220957885309060) (lf 112163071557696) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106115288703129) (lf 1044920335768289302) (lf 106115288703129) (lf 106115288703129)) (node (lf 1549291054011318296) (lf 666610812324053006) (lf 1549291054011318296) (lf 1549291054011318296)) (lf 2072701)) (node (node (lf 990895282651873420) (lf 116559775957036) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1144019871287656622) (lf 1098969578946330662) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 140752589668560) (lf 936845484885409824) (lf 140752589668560) (lf 140752589668560)) (lf 3424531))) (node (node (node (lf 4630683653) (lf 3473755) (lf 4630683653) (lf 4630683653)) (node (lf 8707655931444491223180) (lf 85222217662472) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388921869) (lf 1098992668690514000) (lf 44535388921869) (lf 44535388921869)) (node (lf 130307900154029) (lf 1153035866970128452) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 95667109314694) (lf 105563585773596) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702591025301) (lf 828747553117241358) (lf 134702591025301) (lf 134702591025301)) (node (lf 5704818709) (lf 1098968476816801800) (lf 5704818709) (lf 5704818709)) (lf 16443547829)) (node (node (lf 7896026202252887867526) (lf 139652204838996) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548459) (lf 101165472088096) (lf 1548459) (lf 1548459)) (node (lf 2056403) (lf 891794094777696276) (lf 2056403) (lf 2056403)) (lf 141304358953199)) (node (node (lf 15369347237) (lf 116560447045686) (lf 15369347237) (lf 15369347237)) (node (lf 1613893) (lf 1062946276330831899) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 1107994367903711264) (lf 7852597349) (lf 7852597349)) (lf 3260709))) (node (node (node (lf 4764852231) (lf 3285391) (lf 4764852231) (lf 4764852231)) (node (lf 131404458762415) (lf 138002668584968) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912724033677) (lf 1099008061853302892) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735143) (lf 1153052359779008582) (lf 8523735143) (lf 8523735143))) (node (node (lf 1220629) (lf 2080894) (lf 1220629) (lf 1220629)) (node (lf 65424633159703) (lf 738675560972320788) (lf 65424633159703) (lf 65424633159703)) (node (lf 7986667591) (lf 936857579513495560) (lf 7986667591) (lf 7986667591)) (lf 17114783959)) (node (node (lf 1677893641) (lf 139648178307096) (lf 1677893641) (lf 1677893641)) (node (lf 4362575917) (lf 17181925408) (lf 4362575917) (lf 4362575917)) (node (lf 15101305045) (lf 936831191234117654) (lf 15101305045) (lf 15101305045)) (lf 17249050817)) (node (node (lf 100617059360903) (lf 139651667968076) (lf 100617059360903) (lf 100617059360903)) (node (lf 1026932878649892996) (lf 936849887965347896) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16443547813) (lf 7674593222366639472676) (lf 16443547813) (lf 16443547813)) (lf 3244337))) (node (node (node (lf 1188989885655097348) (lf 3219847) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 11879702701) (lf 698139315498287116) (lf 11879702701) (lf 11879702701)) (node (lf 7449665551) (lf 140753998405750) (lf 7449665551) (lf 7449665551)) (node (lf 7315726417) (lf 1153052362329145452) (lf 7315726417) (lf 7315726417))) (node (node (lf 117110136283283) (lf 138550143057966) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737953558581) (lf 1098963531162615828) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108007568553951382) (lf 8707529812508821061644) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 17248886969)) (node (node (lf 221195) (lf 6641602571436743295004) (lf 221195) (lf 221195)) (node (lf 12684992669) (lf 140754334023716) (lf 12684992669) (lf 12684992669)) (node (lf 8523604055) (lf 7674737329858134196246) (lf 8523604055) (lf 8523604055)) (lf 3547567)) (node (node (lf 127555698294950) (lf 9297969755648862617644) (lf 127555698294950) (lf 127555698294950)) (node (lf 40136939708425) (lf 1044942876092203076) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 1153049058962374692) (lf 15638257863) (lf 15638257863)) (lf 3375425)))) (node (node (node (node (lf 1204359) (lf 3359055) (lf 1204359) (lf 1204359)) (node (lf 59926403915789) (lf 9298167925027583557696) (lf 59926403915789) (lf 59926403915789)) (node (lf 114362699792580) (lf 1098987171132375110) (lf 114362699792580) (lf 114362699792580)) (node (lf 15906726091) (lf 8781541992974418231352) (lf 15906726091) (lf 15906726091))) (node (node (lf 112710479093893) (lf 105563317338136) (lf 112710479093893) (lf 112710479093893)) (node (lf 33538930286629) (lf 1130537656284774412) (lf 33538930286629) (lf 33538930286629)) (node (lf 5839167571) (lf 101158828113928) (lf 5839167571) (lf 5839167571)) (lf 13724904574675183108148)) (node (node (lf 10256777027746147745798) (lf 139650862661696) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416622745) (lf 1071941933532561430) (lf 12416622745) (lf 12416622745)) (node (lf 680011) (lf 828740400520101902) (lf 680011) (lf 680011)) (lf 114852565098911132447113276)) (node (node (lf 53330676293661) (lf 100067235512366) (lf 53330676293661) (lf 53330676293661)) (node (lf 35737953509409) (lf 140748629696550) (lf 35737953509409) (lf 35737953509409)) (node (lf 942183) (lf 891813885987192864) (lf 942183) (lf 942183)) (lf 3162391))) (node (node (node (lf 13221601413) (lf 3375457) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 137999715434504) (lf 1433647) (lf 1433647)) (node (lf 59928820162573) (lf 1062977065811017832) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127393965) (lf 9076861041537218084932) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11678113926) (lf 139648446742556) (lf 11678113926) (lf 11678113926)) (node (lf 9002857885867424759956) (lf 936833944174329870) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 117112149942421) (lf 1062940778772611080) (lf 117112149942421) (lf 117112149942421)) (lf 9298262528114529304756)) (node (node (lf 18143619768341) (lf 85772107743256) (lf 18143619768341) (lf 18143619768341)) (node (lf 1564843) (lf 138001997414432) (lf 1564843) (lf 1564843)) (node (lf 9224371956932425629850) (lf 7674584206371291693076) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9445881521099734106334)) (node (node (lf 99517413499013) (lf 112163071557696) (lf 99517413499013) (lf 99517413499013)) (node (lf 11953940561512800755716) (lf 1130534360165761072) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7315693605) (lf 1098992666072973344) (lf 7315693605) (lf 7315693605)) (lf 3211559))) (node (node (node (lf 10134610055) (lf 3482023) (lf 10134610055) (lf 10134610055)) (node (lf 7010555477762724118670) (lf 138004547862536) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854109071898132676) (lf 1108015258960576620) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139654017663206) (lf 1153049061915164752) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 29139004497941) (lf 105564659515436) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802102669479) (lf 1130500273425743892) (lf 135802102669479) (lf 135802102669479)) (node (lf 47834326425623) (lf 140750776483848) (lf 47834326425623) (lf 47834326425623)) (lf 16577650871)) (node (node (lf 3825475609) (lf 7896107267041817853976) (lf 3825475609) (lf 3825475609)) (node (lf 4094074909) (lf 882795697320525860) (lf 4094074909) (lf 4094074909)) (node (lf 14832804045) (lf 1107967979624333334) (lf 14832804045) (lf 14832804045)) (lf 3162371)) (node (node (lf 12416508069) (lf 139652204838996) (lf 12416508069) (lf 12416508069)) (node (lf 5839069255) (lf 1130533261190987832) (lf 5839069255) (lf 5839069255)) (node (lf 7449944167) (lf 7674728330355460833316) (lf 7449944167) (lf 7449944167)) (lf 3424567))) (node (node (node (lf 9597722763) (lf 3441021) (lf 9597722763) (lf 9597722763)) (node (lf 105564995961004) (lf 738675560435449868) (lf 105564995961004) (lf 105564995961004)) (node (lf 12322920488879407022094) (lf 675621309442588680) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 1657385143260479568)) (node (node (lf 99516071190661) (lf 116560312827956) (lf 99516071190661) (lf 99516071190661)) (node (lf 11511056563710617616408) (lf 140754333892628) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 6510272597) (lf 1107962482066194444) (lf 6510272597) (lf 6510272597)) (lf 135256306679992)) (node (node (lf 1286173) (lf 7527082315773431414812) (lf 1286173) (lf 1286173)) (node (lf 4362592311) (lf 882796796832153638) (lf 4362592311) (lf 4362592311)) (node (lf 17114587351) (lf 8707908120375079010326) (lf 17114587351) (lf 17114587351)) (lf 3260681)) (node (node (lf 10994736874783114616842) (lf 9298077842039919706156) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 4899528713) (lf 1071964473856475204) (lf 4899528713) (lf 4899528713)) (node (lf 16040911015) (lf 1153029267886997542) (lf 16040911015) (lf 16040911015)) (lf 3522881)))) (node (node (node (node (lf 872488965) (lf 3424599) (lf 872488965) (lf 872488965)) (node (lf 130303739125925) (lf 129752774959212) (lf 130303739125925) (lf 130303739125925)) (node (lf 127557309112516) (lf 140750777180230) (lf 127557309112516) (lf 127557309112516)) (node (lf 1941613) (lf 1153051259327840312) (lf 1941613) (lf 1941613))) (node (node (lf 918820095354028164) (lf 117657945423896) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 64325524299813) (lf 140754333827084) (lf 64325524299813) (lf 64325524299813)) (node (lf 16309199059) (lf 127550328406024) (lf 16309199059) (lf 16309199059)) (lf 16443662549)) (node (node (lf 100615582834835) (lf 138551887888456) (lf 100615582834835) (lf 100615582834835)) (node (lf 1515673) (lf 1107970730551590934) (lf 1515673) (lf 1515673)) (node (lf 1810635) (lf 7674584203072756809742) (lf 1810635) (lf 1810635)) (lf 9445872513900345131196)) (node (node (lf 1351717) (lf 139649654702126) (lf 1351717) (lf 1351717)) (node (lf 11806208975238511067168) (lf 882802294390292528) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1925349) (lf 140749836845088) (lf 1925349) (lf 1925349)) (lf 3391773))) (node (node (node (lf 882795696851353733) (lf 3539297) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 61026184060943) (lf 138000520839176) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344827939109294114947084) (lf 1099005862830047336) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135037413930401964) (lf 9076734941847163109446) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 5570207763) (lf 1490998) (lf 5570207763) (lf 5570207763)) (node (lf 1499191) (lf 1130533258372415502) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364932) (lf 1062950674377408520) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 13798732086116386390070)) (node (node (lf 18143619768329) (lf 94568200896536) (lf 18143619768329) (lf 18143619768329)) (node (lf 1466523) (lf 138004547862560) (lf 1466523) (lf 1466523)) (node (lf 8389402717) (lf 1153035863748902932) (lf 8389402717) (lf 8389402717)) (lf 9408965512754617893054)) (node (node (lf 1324087980348203014) (lf 138551351017536) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 125907840344261) (lf 1107982275759226928) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906709733) (lf 140753058463776) (lf 15906709733) (lf 15906709733)) (lf 3326247))) (node (node (node (lf 13355901063) (lf 3277173) (lf 13355901063) (lf 13355901063)) (node (lf 8781505959783715618958) (lf 138005084798984) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854107422429315212) (lf 1130537662861443182) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139654017630382) (lf 1153055658985029712) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 83418980840616371656237074) (lf 123156845821996) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 135801968320663) (lf 891797948303196180) (lf 135801968320663) (lf 135801968320663)) (node (lf 118211661586583) (lf 1062977062656868360) (lf 118211661586583) (lf 118211661586583)) (lf 16577896681)) (node (node (lf 10268885140) (lf 98966515908636) (lf 10268885140) (lf 10268885140)) (node (lf 8389107741) (lf 1130517866685792292) (lf 8389107741) (lf 8389107741)) (node (lf 14832738461) (lf 7305658333195195957270) (lf 14832738461) (lf 14832738461)) (lf 3227907)) (node (node (lf 15637880999) (lf 139653010145376) (lf 15637880999) (lf 15637880999)) (node (lf 126458200129735) (lf 1107986673805738040) (lf 126458200129735) (lf 126458200129735)) (node (lf 7986864231) (lf 8781541981979301953572) (lf 7986864231) (lf 7986864231)) (lf 3309881))) (node (node (node (lf 1155085) (lf 3359103) (lf 1155085) (lf 1155085)) (node (lf 12282405043) (lf 828747552983023628) (lf 12282405043) (lf 12282405043)) (node (lf 663629) (lf 140747420631048) (lf 663629) (lf 663629)) (lf 1657384043480219696)) (node (node (lf 117108525670533) (lf 105565330604086) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416639157) (lf 792718756635082774) (lf 12416639157) (lf 12416639157)) (node (lf 6510272537) (lf 8707691942095406694412) (lf 6510272537) (lf 6510272537)) (lf 1024123)) (node (node (lf 33537050976269) (lf 7527172387765978988572) (lf 33537050976269) (lf 33537050976269)) (node (lf 8523341879) (lf 936839992360697894) (lf 8523341879) (lf 8523341879)) (node (lf 6510223393) (lf 1153056754604359702) (lf 6510223393) (lf 6510223393)) (lf 3490059)) (node (node (lf 11745452171) (lf 9371846805035894243374) (lf 11745452171) (lf 11745452171)) (node (lf 44535120437257) (lf 1107993270875504708) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266164902) (lf 8707908129171172032550) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227973))))) (node (node (node (node (node (lf 155655) (lf 3260743) (lf 155655) (lf 155655)) (node (lf 24741897609229) (lf 9371864823832450269238) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436416009) (lf 1130517868967493702) (lf 5436416009) (lf 5436416009)) (node (lf 15638257865) (lf 1153030368069730352) (lf 15638257865) (lf 15638257865))) (node (node (lf 9887797112474035109892) (lf 3506559) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 16308920467) (lf 1044920335097200652) (lf 16308920467) (lf 16308920467)) (node (lf 6510223433) (lf 891795194289242120) (lf 6510223433) (lf 6510223433)) (lf 16443662515)) (node (node (lf 7822230220957885309074) (lf 138550679928886) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12416639129) (lf 891797948437413910) (lf 12416639129) (lf 12416639129)) (node (lf 6510157849) (lf 9076861010750892507148) (lf 6510157849) (lf 6510157849)) (lf 2089211)) (node (node (lf 846763051944411276) (lf 105564659515436) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819292335) (lf 1130533259983028262) (lf 12819292335) (lf 12819292335)) (node (lf 123709958095056) (lf 1071947978161569824) (lf 123709958095056) (lf 123709958095056)) (lf 3293453))) (node (node (node (lf 2483134469) (lf 3359067) (lf 2483134469) (lf 2483134469)) (node (lf 130303739076749) (lf 137998238859272) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772246155) (lf 1130533262801600592) (lf 15772246155) (lf 15772246155)) (node (lf 68726792233005) (lf 1153030369411907652) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1171471) (lf 95667980976156) (lf 1171471) (lf 1171471)) (node (lf 134702322573461) (lf 747682759824424974) (lf 134702322573461) (lf 134702322573461)) (node (lf 1744981) (lf 828752495148040200) (lf 1744981) (lf 1744981)) (lf 16980549845)) (node (node (lf 819738705199775878) (lf 139651667968076) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 94905178124558540946620442) (lf 137999715434528) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056415) (lf 6789077440436839301140) (lf 2056415) (lf 2056415)) (lf 14093884496544902529118)) (node (node (lf 10773348927599370608644) (lf 138550545711156) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1153027620231151792) (lf 1130517867491098672) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 133056612319460) (lf 1107993268392067104) (lf 133056612319460) (lf 133056612319460)) (lf 3178789))) (node (node (node (lf 4764803079) (lf 3260777) (lf 4764803079) (lf 4764803079)) (node (lf 131403519221931) (lf 108862053597192) (lf 131403519221931) (lf 131403519221931)) (node (lf 130305886871693) (lf 140754334580840) (lf 130305886871693) (lf 130305886871693)) (node (lf 8523735087) (lf 9076861042636729712710) (lf 8523735087) (lf 8523735087))) (node (node (lf 14161191059) (lf 1753174) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508503) (lf 140754333843470) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098999269653250196) (lf 1062957271447273480) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 16577880279)) (node (node (lf 18143619751945) (lf 112160387203096) (lf 18143619751945) (lf 18143619751945)) (node (lf 9224227824150015983770) (lf 135248185573408) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369933) (lf 792716001010778134) (lf 8389369933) (lf 8389369933)) (lf 17249067201)) (node (node (lf 15503581351) (lf 116561923440716) (lf 15503581351) (lf 15503581351)) (node (lf 117111747289221) (lf 1130511270958104632) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676933) (lf 140753461166112) (lf 15906676933) (lf 15906676933)) (lf 3457325))) (node (node (node (lf 1188989884648439812) (lf 3342711) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 4362477615) (lf 17180876808) (lf 4362477615) (lf 4362477615)) (node (lf 7449747471) (lf 1108019659154571380) (lf 7449747471) (lf 7449747471)) (node (lf 7449944145) (lf 1153055660595642472) (lf 7449944145) (lf 7449944145))) (node (node (lf 117108257235091) (lf 109962840309806) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653869361651826838) (lf 1062934734143586324) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116066455) (lf 140753461166088) (lf 135804116066455) (lf 135804116066455)) (lf 17248985321)) (node (node (lf 1269787) (lf 117658213859356) (lf 1269787) (lf 1269787)) (node (lf 12685058221) (lf 1071946881670430756) (lf 12685058221) (lf 12685058221)) (node (lf 794719) (lf 1153022669743390742) (lf 794719) (lf 794719)) (lf 3449251)) (node (node (lf 101166882275492) (lf 7379508371979579588652) (lf 101166882275492) (lf 101166882275492)) (node (lf 1646665) (lf 1130512371275055172) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 9002947946860493013028) (lf 6912794663) (lf 6912794663)) (lf 3506491)))) (node (node (node (node (lf 1138821) (lf 3440973) (lf 1138821) (lf 1138821)) (node (lf 59926672416805) (lf 7822338327135587500096) (lf 59926672416805) (lf 59926672416805)) (node (lf 128106595147973) (lf 1130533262130511942) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925227) (lf 1153052358302613552) (lf 1925227) (lf 1925227))) (node (node (lf 112710479093899) (lf 94568200896536) (lf 112710479093899) (lf 112710479093899)) (node (lf 64325255864371) (lf 1071941932861472780) (lf 64325255864371) (lf 64325255864371)) (node (lf 15034097868) (lf 1071939182068416520) (lf 15034097868) (lf 15034097868)) (lf 68727329415253)) (node (node (lf 1237015) (lf 116561118134336) (lf 1237015) (lf 1237015)) (node (lf 12953526453) (lf 1130531059885998102) (lf 12953526453) (lf 12953526453)) (node (lf 778333) (lf 6789068429939049660430) (lf 778333) (lf 778333)) (lf 14020088513050675347516)) (node (node (lf 8117414155484147122316) (lf 117659287601196) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1581121) (lf 1130537658029604902) (lf 1581121) (lf 1581121)) (node (lf 140752589652176) (lf 1071953475719790624) (lf 140752589652176) (lf 140752589652176)) (lf 3522835))) (node (node (node (lf 4630814725) (lf 3490139) (lf 4630814725) (lf 4630814725)) (node (lf 8707709976289488486540) (lf 137998775795720) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928820162629) (lf 1130537660848177232) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127590605) (lf 8707908145663846449220) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9597698182) (lf 109961632350236) (lf 9597698182) (lf 9597698182)) (node (lf 134702322458773) (lf 882790748645785614) (lf 134702322458773) (lf 134702322458773)) (node (lf 7852433429) (lf 140748494503944) (lf 7852433429) (lf 7852433429)) (lf 16443416757)) (node (node (lf 963870386017198214) (lf 138553498501216) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1548443) (lf 138001057775648) (lf 1548443) (lf 1548443)) (node (lf 1728667) (lf 936830091722489876) (lf 1728667) (lf 1728667)) (lf 141304358887647)) (node (node (lf 12148056197) (lf 117659958689846) (lf 12148056197) (lf 12148056197)) (node (lf 46734412161093) (lf 1062946279485440048) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 140750776483872) (lf 7047258181) (lf 7047258181)) (lf 3309861))) (node (node (node (lf 2617434119) (lf 3375473) (lf 2617434119) (lf 2617434119)) (node (lf 131403519221903) (lf 127553751547912) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306155323533) (lf 1130537662727225452) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735087) (lf 1153055658313941062) (lf 8523735087) (lf 8523735087))) (node (node (lf 15944596496403) (lf 95669054717996) (lf 15944596496403) (lf 15944596496403)) (node (lf 93696104730989123407855638) (lf 747682760227078164) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5839052823) (lf 1044943972181000200) (lf 5839052823) (lf 5839052823)) (lf 17114783927)) (node (node (lf 3825410069) (lf 7527046284777389129752) (lf 3825410069) (lf 3825410069)) (node (lf 4362575901) (lf 747687708499165220) (lf 4362575901) (lf 4362575901)) (node (lf 15101305037) (lf 1044917583901622294) (lf 15101305037) (lf 15101305037)) (lf 141304224555201)) (node (node (lf 127005875364007) (lf 117661971955796) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026937276696404100) (lf 1044936279022436408) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15369543845) (lf 7674638258362913259556) (lf 15369543845) (lf 15369543845)) (lf 3391797))) (node (node (node (lf 1138699) (lf 3375485) (lf 1138699) (lf 1138699)) (node (lf 106114751783085) (lf 1130484879725854732) (lf 106114751783085) (lf 106114751783085)) (node (lf 12322920488879407054918) (lf 140754334695542) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 7315726385) (lf 9076897092324469669996) (lf 7315726385) (lf 7315726385))) (node (node (lf 86321931657349) (lf 105565196386356) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339772813337) (lf 1107970730417373204) (lf 31339772813337) (lf 31339772813337)) (node (lf 1108003719927611542) (lf 8707538819708075819020) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 140753999134952)) (node (node (lf 1286299) (lf 7527046286976412385308) (lf 1286299) (lf 1286299)) (node (lf 16980091053) (lf 792724804284579878) (lf 16980091053) (lf 16980091053)) (node (lf 1040479) (lf 1153030366324899862) (lf 1040479) (lf 1040479)) (lf 3178761)) (node (node (lf 127555698294948) (lf 7527172396562072010796) (lf 127555698294948) (lf 127555698294948)) (node (lf 5436416071) (lf 1130531062973005892) (lf 5436416071) (lf 5436416071)) (node (lf 15638257831) (lf 9076861023945032040484) (lf 15638257831) (lf 15638257831)) (lf 3408193)))) (node (node (node (node (lf 1204363) (lf 3457359) (lf 1204363) (lf 1204363)) (node (lf 90671650296583557193433100) (lf 9372081002112122585152) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1044949476249747652) (lf 1130537660177088582) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906726059) (lf 1153030368606601272) (lf 15906726059) (lf 15906726059))) (node (node (lf 112711552835717) (lf 109961363914776) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339638464533) (lf 1107970729880502284) (lf 31339638464533) (lf 31339638464533)) (node (lf 5704933395) (lf 107756703186952) (lf 5704933395) (lf 5704933395)) (lf 112434676543674628493180980)) (node (node (lf 10256777044238889312274) (lf 112163608428616) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 12953526425) (lf 1130534358420930582) (lf 12953526425) (lf 12953526425)) (node (lf 104576584825608356753915930) (lf 936826793187606542) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 141304224719085)) (node (node (lf 53330676293657) (lf 116559910174766) (lf 53330676293657) (lf 53330676293657)) (node (lf 11806208975238779568176) (lf 140754334040102) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 942187) (lf 936849882931986464) (lf 942187) (lf 942187)) (lf 3277079))) (node (node (node (lf 11074183301) (lf 3408225) (lf 11074183301) (lf 11074183301)) (node (lf 26941189349415) (lf 91269867290632) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928551661581) (lf 1130533264412213352) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413930598604) (lf 1153051260133146692) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 95667109314694) (lf 1409068) (lf 95667109314694) (lf 95667109314694)) (node (lf 9002839869819446395028) (lf 1044920335231418382) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134705007206597) (lf 140748628738056) (lf 134705007206597) (lf 134705007206597)) (lf 2023543)) (node (node (lf 13745439023113) (lf 6641530511643681980440) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564827) (lf 127553751547936) (lf 1564827) (lf 1564827)) (node (lf 1810525) (lf 1153022669609173012) (lf 1810525) (lf 1810525)) (lf 9445881521099734106302)) (node (node (lf 125906229502117) (lf 116561118134336) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953940565910847266820) (lf 1098975073886666779) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 7852564549) (lf 1107999865461932064) (lf 7852564549) (lf 7852564549)) (lf 3227943))) (node (node (node (lf 11208351879) (lf 3424627) (lf 11208351879) (lf 11208351879)) (node (lf 8781505959783715651750) (lf 130852286480392) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8117504253868195217548) (lf 1130538762238869612) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1144045712696983726) (lf 9076861048134287851600) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 46731190542357) (lf 109962706092076) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802102669463) (lf 828747553519894548) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426780905495) (lf 1044949469739221000) (lf 65426780905495) (lf 65426780905495)) (lf 140204310192311)) (node (node (lf 3825410057) (lf 9371909843336049639448) (lf 3825410057) (lf 3825410057)) (node (lf 8389107765) (lf 891802896575283236) (lf 8389107765) (lf 8389107765)) (node (lf 16980353237) (lf 140747554947094) (lf 16980353237) (lf 16980353237)) (lf 3187075)) (node (node (lf 15637733541) (lf 138552827412566) (lf 15637733541) (lf 15637733541)) (node (lf 12027736550504451858438) (lf 1071957876786708536) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7986815079) (lf 1153029267752779812) (lf 7986815079) (lf 7986815079)) (lf 3178809))) (node (node (node (lf 13624254603) (lf 3473789) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 747682759690207244) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 81366008102920) (lf 1712209) (lf 1712209)) (lf 1657385143260479536)) (node (node (lf 117108257235077) (lf 123157382692916) (lf 117108257235077) (lf 117108257235077)) (node (lf 1405154423445291032) (lf 738675561106538518) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 5839167561) (lf 7674584201973245181964) (lf 5839167561) (lf 5839167561)) (lf 140753999036600)) (node (node (lf 18143888187405) (lf 7896017197248293535772) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362592303) (lf 1130511269750145062) (lf 4362592303) (lf 4362592303)) (node (lf 139653010940118) (lf 1153049058022850582) (lf 139653010940118) (lf 139653010940118)) (lf 3293449)) (node (node (lf 11745468587) (lf 7822230230848925761582) (lf 11745468587) (lf 11745468587)) (node (lf 57729259986953) (lf 1130534361507938372) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781959) (lf 8560181054193896308774) (lf 16577781959) (lf 16577781959)) (lf 3547567)))) (node (node (node (node (lf 1409359877) (lf 3178841) (lf 1409359877) (lf 1409359877)) (node (lf 97318390243469) (lf 130852286586990) (lf 97318390243469) (lf 97318390243469)) (node (lf 630859) (lf 140754334302278) (lf 630859) (lf 630859)) (node (lf 59930564993069) (lf 1153055657374416952) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 918828891447050372) (lf 138548666662936) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64324987297813) (lf 698139315632504846) (lf 64324987297813) (lf 64324987297813)) (node (lf 14295916691) (lf 129749620097032) (lf 14295916691) (lf 14295916691)) (lf 16443662517)) (node (node (lf 118207768879251) (lf 139651399532616) (lf 118207768879251) (lf 118207768879251)) (node (lf 516157) (lf 1130538756467507222) (lf 516157) (lf 516157)) (node (lf 2056413) (lf 1153022669206519822) (lf 2056413) (lf 2056413)) (lf 9445872513900345000124)) (node (node (lf 1315079681447600132) (lf 109963242962996) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 11806208974138999439392) (lf 1130511270421233712) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 1990885) (lf 891820483057057824) (lf 1990885) (lf 1990885)) (lf 3473693))) (node (node (node (lf 1105927) (lf 3162467) (lf 1105927) (lf 1105927)) (node (lf 25841409253391) (lf 101165472088072) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939109294114897932) (lf 1130537662458789992) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9298226494919463764140) (lf 1153035867104346182) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3422740499) (lf 1572928) (lf 3422740499) (lf 3422740499)) (node (lf 31339772796967) (lf 1071941932995690510) (lf 31339772796967) (lf 31339772796967)) (node (lf 990909030104334484) (lf 140749836845064) (lf 990909030104334484) (lf 990909030104334484)) (lf 13798732086116386258998)) (node (node (lf 2214797335) (lf 95667712540696) (lf 2214797335) (lf 2214797335)) (node (lf 2056371) (lf 130852286480416) (lf 2056371) (lf 2056371)) (node (lf 6510321693) (lf 8707908119275567382548) (lf 6510321693) (lf 6510321693)) (lf 17249067261)) (node (node (lf 1324114368627269638) (lf 139650862661696) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 112713432342661) (lf 1130538758212337712) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443580645) (lf 1099008059235991584) (lf 16443580645) (lf 16443580645)) (lf 3162411))) (node (node (node (lf 13356032135) (lf 3162487) (lf 13356032135) (lf 13356032135)) (node (lf 8781505959233624260750) (lf 135250333057032) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898083468) (lf 1108016360619688046) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1144045712696983726) (lf 9003074085033454960744) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 83418980840614172431630340) (lf 138550008840236) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7010591510958326464662) (lf 936833944576983060) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164759) (lf 140753058463752) (lf 135804116164759) (lf 135804116164759)) (lf 16577896633)) (node (node (lf 101165338640532) (lf 105563585773596) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953559221) (lf 1044925283906158628) (lf 12953559221) (lf 12953559221)) (node (lf 16980353181) (lf 1153012774138593302) (lf 16980353181) (lf 16980353181)) (lf 3285391)) (node (node (lf 12416589989) (lf 139654889193596) (lf 12416589989) (lf 12416589989)) (node (lf 117661167575174) (lf 1130538758749208632) (lf 117661167575174) (lf 117661167575174)) (node (lf 7449927751) (lf 1153030367264423972) (lf 7449927751) (lf 7449927751)) (lf 3359035))) (node (node (node (lf 24740957888523) (lf 3383707) (lf 24740957888523) (lf 24740957888523)) (node (lf 12148170899) (lf 882790748511567884) (lf 12148170899) (lf 12148170899)) (node (lf 6510223433) (lf 82465519747080) (lf 6510223433) (lf 6510223433)) (lf 7986913395)) (node (node (lf 117110136348821) (lf 109963377180726) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717107974297) (lf 1130500273559961622) (lf 101717107974297) (lf 101717107974297)) (node (lf 5839069209) (lf 1153022669072302092) (lf 5839069209) (lf 5839069209)) (lf 1040507)) (node (node (lf 85837127663781805736280084) (lf 7822320292945868685340) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8523341871) (lf 1130517866820010022) (lf 8523341871) (lf 8523341871)) (node (lf 12986944728738600452128) (lf 936838887815544864) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3522827)) (node (node (lf 15772016811) (lf 7527136372163099492404) (lf 15772016811) (lf 15772016811)) (node (lf 7047028805) (lf 1130538759554515012) (lf 7047028805) (lf 7047028805)) (node (lf 1908841) (lf 1153049059096592422) (lf 1908841) (lf 1908841)) (lf 3293509))))))
set_option maxRecDepth 524288 in
private def p32040 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7467b4fed87ae04547ea880692ab050c26789549fd7178c26b83d69fd33f1c0238fe790923f9603482e790661dda172c2e506660b9a7f1c04902293f8611a80b48f1721843c54fdf802200340934fdd801a04a27edc1bf1f0601a27ecc5db009e070209cc0bb02720b0c0e081191faf1ee47eac84d0f2d0aee02c83e0856f0aec19582b69fa715347e8c5710b0d3f3e0798559098119062448640825f055c0a68d2a825704bc00a812a896f1b3c25b4fcd8186040a320c54d0b0d18f6320859d0c793f2e43b87c790aa1f1a7e4c18901863a523e4c7f70f913f1e2ec86009f8b37ac36d8de69a1f05546874fc38b9e06e27e0c4b50a693efe37f86451e8d3ef61c382de9f77030c0944fb98b8e114c3204fb78e0e02d27d6c7eb10951f0e7d687c29d8f171c7634fb5804e08540d14fb3818604227d8c0ff056902b603a80ac9f5f01d404f4fad90e622027d0c0eb1f413eae2fc81d09f531d442c64fa784e6163e18c83a88b1b163c28c858c9f4b22243f4c3270fee1fa27d1c2cf11061f5643487d49f4315641ce4f9f8b9e3c4c07583d0831b05bc0c64f9d86320e8a7cdc17302de027224ec49d0d15216e436885a9f3301d40574f978e5a19527cac1f900313e4e16281c09f230e0c1d1469780a60f5a0d3c5b9034e1a5c7c7c7ad10bb213442e4f8d84fa0d1a7c5c32f068208a27c4c03902093e1e2fa85a69bef01140238df69f0b07047c1c65b0edd3e0639780b49eff019c3d4c7a91efb21b43b847cd90c21f327bdc65b10853de60338f77900621ac3b74e858dfa3a127bac5a70e121a2429a4f7380720f3a7b8c377072d3dbe43588029edb148429984569ed70014044470f8dfa1c3a7b4c147027a05446934f6784aa19627b2c1c50cb13d8e37e83570e1d3d6e3848f5a9ec316bc1fd83b49ebf1e143d54f5d8cb207dc1a34f5b8d0a14d27acc2970b6200ac0d24f578b5e0ffc3004f5585ee1ecc43587d69ea71acc38f40a581860412050c0a1001e02927a8c5550776115a7a7c7070aea1b5c39c4f1d86ee3c727a6c35b0c4e1c4a7a5c57f07363d1641c883b0fe51c8638383850ae61d2439c85f106ca15443908613021910fe2b98f44887710ec288843e9e931c142ab86a70e453d1e2a386211d093d1638387491e870e1439d43ab8ab61c82086c7050e3e1c8434185c50b4d041e083801102190ea61d5832907513d0601c83ca8eb7005c00a80ae8eb3002c3ad87589e7f18642144f3d80ee110c04f4f3780ba3cda79dc7070d8a1ce4291868a9e7315fc39588359d0220d275bc26f1d6d3cde2738ee49e6b0e2c39e4f338b820f22798c06d0a123be43ba4f2f8b62068a796c30b0ded12de1c48736896712cc25b85349e57129c1e74f298d82164c3004efd80023bf2793c55508b53c9635786f49e471044790c5ed07c53c7e01c81089e3b0d441cd4f1b807212ec08448239e061f623afc75f1046142278cc20304e93c5e061812c8e7b1c1c39e47db909a1f6a78ac579091d3c4e01d80189e23126c29a4f0f881e3bfa786c5c708a20f42785cf070c011e4643687909e132b0455f85349e0f3c0c4224f058b9e00ec1e647ff90661ffa781c86d0f513c062088eff8bda0f823d8c037055e04223b1c7630f6101ee0b9807a9dfb16bc3008ecd076d3bee4238ef9909a208a77bc5fb04ad3bd60d580189de717ec1f04ef18186049a777c4890b0d1e862a987a09ddb0db40c54eeb81fa03ac00c4ee981ce03dc00c418b8ab2062a773c555097d3b962fb83e49dc720742bf4ee18bf60f9276bc16f1dad3b7e2fd81d08ffb1ff43c2c8610f093b560b78ed4902b21fc40a4793909a1e4a76ec7050e413b6e43687fa902f1e7441b47698ed2205a76cc8730f85207674188368ecf1d9c40e4ec982de3b2276bc55d1dab0d8c0c64ed38ffe20cc3d748218ff621b44104e778aba39da764c55f1d913b4618c860d0ded1cde38387369d9f1804766c7fb10da2112765c173015d3b261b8818c9d8f184c31c431784e20c5a43ec87d0cf13b163e8886910e93b0e0fb82569d8307dc31981ad04553afe2d185a50ca93af62cd859d0ca921c63b588788ecb01f430e8eb48cfb21c4311876510a219f233dc67b10fb21f443f884e820304041e384c690a71da44294ea386b23a8a75dce8110dd3ae637f856f0c8a1c9a75bc36107450c5e18b83a29d6b07dc1174e7d8dfe191473e4eb3884a14d2758c70506de18d43914e918dfa3a42749c3751d251efe3f7879d90e61e723abce99072d07d63ab87bf03e93abe0d4836704513ab63f787cf90e61f3a755c097036a08c2754c0cd0d1a1302753c05d07c13a96311821a9d47152c31187129d4309f474fc1f706ce0d1a74ec1690a9605fa74dc26911ad3a6674187ee9d2f0da4078839c9d2b06340c4836902113a4e13c82ce9d23152c3884e8f81f20592746c5cb079d19763d3865b90d61eca05ac65b0b421972059c0b3002602d23fac889072e1db63b687f4907f1d5c41f85989d1704840b147cb90aa1f2a744c0c300313a1e24d84c09d0b19e438988511d0721cc4384e8190fe21f273fc367045539f61bc856f0e5639ee1cd8e7990fa21fc3f64e7782de02643d0c36d03191dae3b587a0873f120c2b3857e831705bc079818a873b05bc0c5431f873e0c7c1ce4e7582d214fc1a7819502fd39ce13386490cf5) (ReplayFast.packedGroup 6 0x3ca416b908d1a6a423e0ac812aa11b3ca44aa8dcf1952136c36f81d91bce37342d685db211701143008ea720fd42266ac8ca902863ca48448dcd00d6136c2ed87790eee1fac419884b0f7618047f785ad1bd21b7c6f350899e5241f64aa81d91b9d3f9e0118fe71ead1af6125861303a2195c15e87250d793fb67ad8535019212927dcc2231f713ca626d85ff1e5207aa3ccc4d10f313ca67708f289f8b031c29a4fc189723f02795c4db1f8a1802794cca91ba2207e0ab84db0bfe376420d80471fda356440f8de91e52373483e806a903f011c26d85d902ae40542668809100620cc43588490ede207c3008f5700d214242d48dd500363caa794cdd912aa3ca46e74fed995237640ab84cf1fd91e6616381411bc21fac3cc4de18bae37827d6c5c51f59421e25883b6a107176c81f4fed89b61764654804707ae200c435876f00d2000c7f6507d89b617643bc87770fd620cc42587bb037e08d48038de30c923794834c5f120013ca6794901d80b60b747d54f298492092c80e4de19096219c79447998ef21e647f94955a0fa32a44aa84c91bc2376426d82610bfe07a48348d5909ce35fc26d8de90bae102c84190858fd61de4035508389b642064259080a0d3136c205814300d6136c20587790fd6212c8348de90bae420630085ad1e2d41a62648de11bb217ec8344de189b6102c2ec804707ae35fc6f04f1b9eae18046ea85ad1bce0ab478d495592aa136c13085ff03d23b8602f8ee0a0ff007c83bc14d00d13c5e6f386e91bd5255626d8ca904c217fc6ec841b20fa07a402384db0816255469a814d1bc2405483b8de892ab136c205907f12aa356402d82d31e2d41fe02384db0bb2102c09981591bc241246ac507d89b617fc13081ee9f8b16b47e2507b8bb6405a83cc5ad1f8d41de2fc906989b619bc3348de31bd637947cbc6131f2d417e30a8534a0b7184c7d6c7170c6d3a9e7d687789bc3136c1fb905b10051e5e361806889b7417c3cb83e71bc217b475384db1bc21bac6f386e51bd219fc83485e5009e134416686c110c621343dc81c0a0eb02ec09d8118a0e73e0c031503389c240ca838c5ed20df0f9c1f04ea79d4e3562836c05d09ce0f8a834cde120be17b43cb83e720ca373209cc04f0271419e2aa84c089b7419c6e68dd120be1e5c1f38de119520114834800d00ba356416184db1bd217942688401204e04e46ea8de71a6a1704835c4bb079d136e834800d1952378482f85ed0f2e0f9c5ae8b5b080237542e083cf079a155483584db09c21b1c29a84230b4d41ae82f8de10f2e0f9c82b5027808a17948135069a0be1e5c1f38eff1bc1419e6f0905f0bda1e5c1f3906580be0f82831c14b0536416282fd05f1bb141861ca82f8a0bf1e5c1fa8ca8a0b30b147aa8f928f1321ac3c44f31802e02da3efc87f0fbe0c9a3cbcde11e6200fc3cb805f00ba37346ac8ca920b21b943758de91bce050c16685e509a219fc36088670fd61e6408d505980be3734654805d1ab200fc6e88141058641640de905d8f66416e435876f00d5416602e805f1b9a32a46e8803f1ab23e142f28de90bc2379411a80b50d9a183482bc5ed07b93dce30585a68f2f37847988f730f2d091e1238346a0ab05342578508a0a704441eb4865813204123cbcdd11bb200fc654886502ae1e5c6e6904b1ab237642f38ca9007e01ac3bc87770fd620cc40587bb07ae406c2649013857a04aa3cbcdd100b635646ec8ca90f2e404a828c5bd00d921966e88dd902c6016c432504f8b4a19623cbc2c70f2d4136161901aa097179c161901b0f7a1fac4059049899e0f5a798cf311951409e7c9867f10831b0442087bc898f1b5417244c38986146c263500980a64022432cdcd2026179c02984cd058a4054404883310ca1b0433f9026900b1b54277478b8f162012823c559031141162ce8658a08721ac3ca50418b2240fe16181c0a06b00d481a5009a02a40247c9503d855a041a81dc0bb023140e61668feb203640268048808a06f16f401a840f206b114c1e6503389b614d2818c12502c540be2228534a05b184c32a902b8d8a169a814c04720291e5e0a185e30f2d3fc626483e490831fac433459990da21042cc485f90d6217a3cbc047099e0f5c401880710d621343b787971fe1409e6f386e71bd540960228f938bca3e4a036c6130c7501ae035800100d9408e01183b6a003184c32c4f7d82b23c5a798cde120023cc46e88f738dda37aa798c5ed02ae182c30683e309923cc4000801b004601ac6ea8779079e1fac25388250a113cc60ab8f31094e37ac3738de7095612bc6ea8f731a691fee0ff83468d873df43fd46bf8d86165435f502180463ff280fc5e5059a0702800d0011bc140766f2846d1a39406e2f381c09f0b05041618f8500d5405e11c81bea003405c3729000a03308d405b50019bb2011c6f49015100621ac3b79000a02f37640238dd102ae01ac3bc87eb10164054809d0131bd140562f184cd07ad404e3708deaa02300e40b0500f849e02ca806c8490c01402e1568108a01320cc3dd50078b561802802c5f10db2169432f50039ede210a800c06b1aff054c6bf4fff847606fa7fec5b709560eda278c60d083513be277852309e13fee02f8ef29ff3126c2764ff78d06172c2d34ff5895a0eda7f9c0431fe3046400180689fdf0b347ec4cf78042)) (q (ReplayFast.packedGroup 6 0x10ac24650a78f261eb2852c2c31bc5428e07883690aba0e72850c24f015932a601783b7034a129c65442918ee21dbc781865b034a068c0df81c106a60a440f8837b059f1dfc3e982ce88bf011483f445988b2147422f504b8cb6427c7a18017209542060169080a13f179c029865b203206fa84ec2530bea074284dc14505f141260289048a1331a6c2d3509784fa0ac224ec285093942560ff85a6a1271344360509189760f42846c6af097942262f490008ffb16cc0388029042202243fe83b4a10312b41d9507d82f205ec69a5029a02a1334814507b9d7e1b6283ac04f210541b62f983e4a0d7031417450638a9a12fa82cc5af0c01415615e8de0a0a73be42864ff78c263fda826cedb108a3d5a825c2bd0259411e07680caa08316b43004fb580523ed281cc5b7076d40d62e083cca05f0d8c1ce5029900e409e77c850aa03715740c4500b8b220ed27f8c4bf0a56115a7f4c5250b0d3f9e1348e7c9fb712ec7464fd9884a01ea5accb5716b214d27ebc43107693f26025907a9f73176c0df4fb588623d827cfc5c707993dee3a883a89ea71d142c64f4d8aa606227a3c52309813b062fd83e29d4b01147ed4ea387ee3fa274ac16f1f913a4e37e8f469b9f05bc74a44e38bb6138a43fc04520b121ce029904a90db00ec7cf486b86b63a92434c3f320f1218e020907a90c30b148134859808a418a42bc045202d21560279040909b014c81c483b80a6413241cc6fd1e9920ce3828f528e431c8421f41018aaa04020bfc16902fd1c5637e8714830305a40c0418382d2060a418c2ed1d251ca637f87288e4f1bfc393482f84da3b02416c6fd1d451c4637e87108e271bf4389472b8dfe1caa3fbc3ff1b9d03063fb80c080e71fdc03947a38fee1e8a3f1c83b0fc51dee41d877a903320ec41c47eb907620623bcc7eb0ef11d864198760901320cc404478790661e1a3aec8550eb9204642a8810905321a4414477d90d21df23e8c8690fa11f8643987e08eff21cc3bf480d90e620323f2c87f0fc920ae42688628f4b21843d2478390da1e0a3aac86b0ea91a0642c86809053215c34045179062145a413c82b0a2d1f9e41685168fcb209c28b47e3905e145a3f0c8290a2d0c9e3f383268f1f1f8c193478d8fca0c9a3bfc7e1064d03063c780c08efb1e3406040738efe01ca3bdc77d00e51d763bd807280171d7400547558eaa002a3b0c76100153d3e0b790469e87014c80d4f3987ea40a224ec70909393cae2da8fb487571c141d54eb787063ada794c7071e851e860b787a0819705c4065468b8e121a2a39ac7070e691ce638387388e771c1c39d418782de061a0c4c16f0311063e0b7818e8c371c2c30d471f8e0a1c7a38ec7050e391c6e382871a8e471c143914e9186ba3a4278dc5f720d93c5e1c48f4e9dbf017c76f4eb18ab63ac2786c44d07993a8619d833505c137ae0e180b29bd3126c2744de785163f323bbc3ff0eed379635387529bc716bc6f0c5db09b60702119c0c3201508b6116832d046534d628b83271a6a20ba6ecc04f20ea3f5c7ec479987fe1e626eac4c907bd37467f885089b9f00b43cc4dcd8be60f826bfc6130c6d200e2e390348f6721ac3d9880320a607026acc3871d4134d641d87e69a3b080c0424cf78bea1952654c28b02111ef63f587bc96bb146c2744b5b899204b235dc5930d7525562ba8f34903f0e3c17d47958c26169a3bbc02d1eae3b343cc46bd8ad23ce2271cf9309b73dec30042499952136c20581159952207c6e6804509b6207c6e685db0d7a3c6c6548d1d1a6a04546ac84dd09c609246ea8b5b109220cc3bb8d7f00d5092626d8d7f1fcd04566548249103e373426d85db12aa373c0a18fe71baa045430090070b5a378c6f38fb919ee2d74034411599523c6c0a184c91086212443588330f2a1ddc0348003022934766548f1b0492132483f87790fd6209482a8f1696bb1ddc41987bb1fde1b7c6f4481fa0fa09223ccc5af1fe91af678d84c91952136c2ff8dd90836176402383d71012200c419886b10921dbc83c907f1bce34d47e38f570b52375401c906a84933c6c26489551b9e32a426d8dd102ae207c35e803f008a010c0208dcd1ab234742fd84e7049237a40e882bd210a378235ecdd1103e32a40ab84db1e361af43cc84dd09ce138c6f485d71fce37544258b5b8072136c5ae8b5b0c02401c2d485ad1bc6379c25d83d11e1a40ba3cccdd1103e136c2ff879900be07aa3cccf1b09b6374440f8ca91ab21e646f485f712aa373c6f58f2b0baa176c6f28dcd0496074436b80b49bd732a4433c15710972124419877700d51af66e8881f1952055c26d8f1b099225546e78d3520fe1de43bb87eb1066209442588670f7641542858de70af23ca427384e300ba37a42eb8f931bc218048038dcd057a164c6f185fb03a21af41388f351bd61c5c3a94f299e3613246548dd102ae34d483f876f10d61e546ac80bb0229207e40f8ca89e3725546e78ca909b63ca4844908d1bd2175c84081590186424402e81d91efa373415e804503821ef43f5884b1e35424684084db211a37a42eb90891e5232a42ff8dd90836011c80a880910660c244248f7d1eae180483c800d1baa16a48358de6a1033ca44aa8dcf195207646e68045195242346f48d3509b6175c794907f0ef21fac8404fb99f721c5c6f5508da112) (ReplayFast.packedGroup 6 0x3fb68328def1a4602e47f68e60a0cb02e40eb8e60a0c3103c20990aca0871a1c1445027806212ec00c83d1011e042a7f6cce3004201040318fe38ee23c0c88591069e2b418470d47b18f6243646f747b18b52173c2e690871c6902e667190651c1a348c23585f500823fb4723805f20de430471a802300ce1dc43b78edb1e06410c1f284c90f323ff46a08e6f1e2a1ec405c80c31af2050c7f147b18b5e338c01183b7094e1ec46f79151195200c46834f159a46338c7f68e4700be11ac2fa906f0082430471a802300ce16bc3b88edb21760f9426483b508563c540998ce30082409c03350bba0ca42ec70650c19fda391c83290c11c1944b601a83caa183017c857d0af0ce6103472b4fed8bb2338c1fb8d23008244b417388492182338c1fb8d23008244b417388491fda386c0ea8def0b623f1a7f6cce320ca348c02083f7225a0b9c42488691cde17643b78f6f08c6395c8248d7907ae13243ba8ef90bfe0bac0ab81ef1ce23fb4253850d0af2123c86bc3bb09213fb601d85cb08d6315c6299145079e1224224844121ae3fb2896cce300ce01ac0108157225a37ba8a8c5b121b545162e7803b07a13cfe03b8f3ea04f409c3ba5065a0ca076c730506588d617d46918ce3228a45441f383f720ca391a8a8cce30082074c6f7914f8042019a8a6c02300d145168a281d31bdd451623585f50b6243f4723805f20de11ac1258ce30bea16c401087711e06069414581d91c36442c73790fd1c8e3b7c02f877522633be478bc46b19c60f9432c80b5099216942ce8f1702ae1424253873f0d6943f6173884919c639ae1fb8fc688d711ac8988ce310920b9c87e446b9cd644c42358e61228a37bc2d885d50c01452e8069149803a451e0208066a28b338c73591471c0201148a2876f0cb611ac73086491f71451e2358e611cd619a40e98e0ca28b44c48a1cce321fb43f40355141803a019a89fc03b079d44f63b7913b9ede412286ed0dd00d144e6021801d226f212489ac2e700cd44ce2058ce2a263338c235840b1cc1429e85381a4a25f10ac1da500d85ce4032896c1d51c3544ae206911ea25304dc0345127897621a4737512583be43dc70d50fb8b763fd23c0c5c10826447a235cce30f02391c1fa8e6b0f02391c2ef8ce3008e43ec706846b1c6a17048928e01047611840df8e570f76104c173911f00ce0074683512588d638d473587811c8e338c02390fb03ae44942308e56a24b1704209911f1a0e38346718def0042019c3b88f03041a436c0cf85b903ba39bc70d82971a82448e01c8fdaa23f00d4786446b9cd61e0472385df19c6011c87d8e0d18a23154011806708d211ac23087710ede3b6c781865b1ede3ffc1eb8e0103ae37bc2dd90db0fcf0edc1da8541092a10f440887e6a203101c67150ef8b8243827ffc5e11ffd1e0687d8e0d1cd61e04886866b1cad1e0687d8e0d1cd6338c69187810cb64464700846708da395c723805f1e011e068808e1b2212338c87d8e0d00821dbc3c0806700c643bc6838071223e43a68748d40a23f43bc68383e719c6447c890c4011c69447e88485c10072078c1e68def085644761068088a1df0f9c67190e91a8200c48778e35080e170488f510999c600840f18deea203338c87d8e0d1cd644246839101003600840118def1c6a170c0ab911d0ede01ac1f38407223f3c3472b511d99c6196c88c846d1c02391c88dc05f1e1d44068808e6aa233178442b510b8532442a884cce31cd60074880c46708da44248808e56a22f338c889c15700c5442667190fb1c1a0104735846d2212391c6bc8eff0282017c0318e010ede178432d8856a21311b488a8e46a1f739ac671910321f6341c00e81e503b6386c70085e122120f9c8898d23048606fc3dd82e700c611b40a08e471af2445602e8efea227338c8718e47221a101c72b510983b6380467190fb1a0e00748819108a22310ac887c5bb0769442673585e119c6019c3b7865b221144362f690eaa1e7178400e90f2a21716e40d24fd78b763f5a884c649037d441e73886e71cdd4416211861a9047208c17b510399c601140ed8e00a203104472350a7a14e037a87fc5e1037d43f667181531b8143ee0f28e1b21ee39ac0ed8e010bc2338c02281e11bde079470d90fd037e40fc11a82431af243ec69150fd99c6008483950c399c6430c1f680351c6943ee02a80aca1f33c640cf50f782ae338a876c5b921d943d62f0804521e7090c878c0671f0606fa877c40119c543b63758e6ea1d7104415d50e9829a338a873cce303ba43960ab8e1aa10f421c73750e387ea338a870c40f0799437e3768e70a187338c1f383f107da430a86ec13d1b81436e013820d034543660168297034940fe027903ea1af1cbc2bb50aba156211286ac51909d9434e2cd83e0a1a303e474350cf823e032a866c57d1b81253e291858688b311dc71a819d1c1a341c1168459041a10c44a750cb805e16ec7fa829710021d8c0d250c9841a42f2863c7db05f543162538108a187395c71a85c11e1943067ab8e34a15f19a485750bf899e0fbc1eb50bd8b76068c76983b6a17719cc72b50b9827e370285bc431118542d6460888d09fe231a859c36107460cd4117400b8f0a002a3afc75f100d42b68568e46a16306946f74f0b9eb216c478550af9b9a39aa856c4631cad42ae78181a4a153))) (q (q (ReplayFast.packedGroup 6 0x94c05b511799c6010c86e50df9cc211ac2f980b900b241bc6718021033a437c130915103de07a43d7909d05ce0b4c03380431af1437e23585f3017201648378ce30042383486f87af05ce01ac87b8e1b03b23804883c04500cd437e23580b91c1a39842f9805920de16c46718021034a0a2c1098e0103b2386c8858e6f21be1dd4880c15700d5437e0ec8e1b017211ac02c909d049e17cc83791308427398467180211e5e081c10985b1034a11ac05c80a70c86314462a80450f96430689a87ba8f97176c0228fb9038209e41bd8245848a1f2c3c644a98bce008402280670ee21dbc76d8f030cb63dbc1da83b7034606947a181bf07ae107c24a84a906a609e41bd81f10ad634d2858c235016542b602c8dcc8f2f1e5c7fe4799803e41fc3618798a10f43342855061826e44f4034504f82ca04b281cc4b120713f860118ea29fb720248244d2385ce21243bec5db0c0102f67f081be817302e470080bd1c6a1df46718d230082008c03382e710923ed473087711db63ff48834fb58bb63d5a478c4c907b91e3e16188bc8efb338c05e9120897301c405544338b6200842ed80410ee21dbc781865b1e5e06944318fb9038209e41a9823f048205f63ef87c1043502f60be8d07086639843c08e57220202f2219cce3081602f68a180b91c02338c69180410ede0b9c32d8849017a39842ed840b10c612e40e08e0d218210cc70d40bd8eea3be40be8d07017a00e4691846b19c617a42e087811cae44042318e47081e0f3c2538eff07ba01742648d790286142225cc2e7109202e47008ce3085b176c205860082fb02f401c80b91c02348c671817d1cc2176c2168fdb1cde16b4205914a885b02e47008ce302fa39842ed8d2307ce45243b7865b008207041738849086610b470d44658b46413a219c0b91c02176c05e8039058635e430080c30b5216c42d68def1cde0abc25d81b9228a39dc085442d817238046718d2302fa39842ed91490ede196c42b913f1c1905f66919061017a338c0be8e4707ea02e470085e70b82348c038801d007203340208c5118aa0f3421591490ee21dbc3c187590cb63dbc0448087037e3d0c82483d706b208fc120827b09961df43c7417d8b8202f423585e90072103c1e784b502fa149477f83dd00ba13b20bec0bd0b8200e420783cf0972438423585e900fa315c629845b1f820f742b8849081a3007c2008ff4817b350467190df1c36052c05c8e01003e348c02080bd071e03442328e5700c61dc43b78edb0cb623c480b8e0d086639840f5817d1c6a3ed42168d068867338c00f80410296018c3ba87db03c210cc6f748f19a46338c0208d41003e437c70d814b08ca395c03187711db61644203908702fa39846718d4121be386c691814b08ca395c2318e47081e059444b417d99c6350400f90df1c36348c020814b00c61dd43ed87711e06034405e838f1eb205f46f74465a15a38346a080d1017a0e3c67190df1c36052c05c8e01003e348c02080630eea0b9c3ed884908ca37bc0be8e3503c239842ed87b1880641620bec03b02fa3f0a232c7750fb6338c0a58433852e0bea216c7711e063b6c671801f085a16a42e187b108063982216c0330eea1f6c1c78ce3029606e40bec28b05f5034610180bd071e350467190df1c36052c05c8e01003e348c02080630ee61f340688e0d047209aa068c273017b350467190df1c36052c05c8e01003e348c02088f10b22034472b80630ee21dbc781865b202e06fc0e08e0d046a08fc12082bf04ea080c05e90f91bdd02f66718d41003e437c70d8d230082052c03187710f06314462a8203043e341c0388089010a1d64216843302fa02f43f484650a2d034647885911a82338c86f8e1b029602e4700801f1a4601046288c55215a383485880691d4a1dc43b78235047e09043c18f030cb609d40e08203057e43e46f7821f0352341c03880850eb205f40bb80d10fbe23bc3f6839aa1f30a5c0cf50b1a15a38346a08ce321be386c00f8d232266398488b87710ede0784781865b1bde42c414b823521f123c66a08ce321be386c0a5801f1a46010403180b91c0223c473085db1a82338c86f8e1b0296007c69180410ede0b9c32d8849210635e48a98ea31c8d454e23585f300ba41bc30048f191e2395c8568e0d1a82338c86f8e1b003e348c88b87710ede3c0c32d9155046a42c288bcce30082445a858c0b91c02338c6918041216206fa856cd4119c6437c70d814b0172380400f8d23008208e485680631cc21dbc32d9017216306f42f382c31c8e35e4208911491e3338c6a0801f0172380486f8e1b1a4601040a580630ede196c3b88edb22a639848588e0d0472405c0de85e71c8e101c7fa8e35081e242c0f382ed1d3606a447850b199c6101c86f8e1b017238046718d41003e348c020814b00c61dbc32d87711e06454c7309155046a06f476d84631c8e3fd471a840f1216078417690b0a2ab09d40f08203034637ba8a9cce31a82007c05c8e0121be386c69180410296018c17388490bb6102430050df99c6350486f8e61215a383405c8e010816117c2ed913f85ce212430090c18b62077c6f750bb8b9e44fa856c0b91c02338c00f8d2300823f243dd82e7029a018a843cff51c6941962dc829f00c63fb63d481a4817302e47308fed03ba386a7f6cce302ae3fb2654c5bb1951) (ReplayFast.packedGroup 6 0x380486e81138ee21dbc781865b1ede068c7a183d70416081416582c902261e343ac84210eb91dee05c8ce302b615ec22c829109aa35e41098e0d0336341c03a819d08d6079c30cc0572241084e23580b904d642b4723807303b607941098e011c361dbc32d883a848b0a4426a845908d602e413590ad1c8e056c03980a70c86314462a80550c321dc43b78f030cb6068c0d2832706a638340ed81e52142380470d8d071e8606fc146820705820912193c46b017209ac8568e470c321dbc32d832700aa0a442bd84d508b2056c671819b21c90a461488d4109aa09ac2dd85b91c6a448c73746198af6450a109c57b08b201cc0f282131c350a4626a845908d602e413590ad1c8e056c0398ce318a231542bd86191c36077470085e70ef61e9414890768f4b186470d84d521da01ca3bdc46b017209ac8568e4700e6186470d81dd1c02179c2bd845902b6418467146198af6135422c815b00e6338c0a58fe300d115ee23580b904d642b48718e4689ab37bc23580b904d642b4723807303ae38042f381e31c3611640ad8ce307ea055c85c88731d4a1dbc6bc82350cb63dbc7a183d7057a132468e445988d602e413590ad1c8e01cc671801b0042007c00e91091bde35046838e1b03ae01d48618e0110e635e41c9c0551d110c9e0ad80b908d608d41298e0105eb179c0df426b8c1a01ca109c15b19c643dc034419b9efe436a0adc46b00e617a405c8ce3007e010c0228047220635e47008e4721ce094c0eb8edf215a10442078def07ca448472b812500ea1162039c0b908d6338c0398045008e380472382531bd63b7a039c0731c8e398423585f3017201648378ce302b635040cd8e0d215e1e6471a419b842637bc0398e471cc211ac2f980b900b241bc671815b1a82007c85c82e710921dd477c83e5099242b40ef81d31c36380487b85db0c0216bc71a840d0a16433472b415b80e6391c23585f3017201648378ce30336341c00e815b05ce42e20adce6102b638d42d78ce300e6391c0cd8d07003a11ac2f980b900b241bc1098def10921f7430085db1c02094c0ea8edf1c360af485c90f705ee1dd41458ef91e2e1bd20adcce300e6391c0cd8d07003a056c1098def006e398423585f30172016483790ad18ae314c20680670ede196c8578e0d1ce2093c0ef81d30cb23e0470d8e010c32420c7e08d79228a02942ae845a8337398423580b900b24284706819b215e38d20cdc2131bde00dc05c805900ea00640618d7908d639842f9906f19c6008c2d791170ee21dd41738edb1df221240cd90211cdd07ce062828882b739840398e4708d617cc05c805920de338c099815b1c6a008c2d780690ee21dd41738edb1df221247fe8e6f0337084c6f782af1cc211ac2f980b900b241bc30085db1c02094c0ea8edf1e2e386a0adcce308d602e402c85f320de04cc03587751df242b42068e5707ca13248434073842637bc7308ce307a601cc00d8023003e007471a8d411a0e173c0ad9127079e4514226841a82b739842ec8ce307ee01cc00e8d0702b608d405c8075109202c402a8fdb1af1056e05c8ce300e600746838075003e350400d8e6107ee17641098def08d6056c1eb880710163f543de87791f72380402b81d50332006470d82bd018635e40a08ff282b702e46718073003a341c03a801f1a82006c0cd80190186056a0cdc0b900aa056e2678d7880e7338c73083f70bb2084c6f780b908d642e43b7877305ce196c7b787cd10920f5c86f82f5021e01cc7dc8e0104a6074c0ea8e0d1c36410473785cd127e056c6e08037055e0e540dc820304d5066602b909c80e7084c6f78ce31cc20fdc85c876f1ede176432d83d721be1dd43ed80b908d637040398e0100ae42740e981d5057a3c5470640739cc2176467183f7042637bc85c876f1ede0f5c17a84d50cb6437c2b587730f4a02e4053846b0c86314462a8f4310760dec16481131c361d540ef842103e63834039907d033101ce21080730ef6206c28b832708e615ec1c9819a85eb02e473085d919c60fdc85c876f1ede0f5c2648d790cb60bd47008f43057a3ee4813c2351a3b015479881308333099c0cc42f5817201541098def19c639841fb90b90ede196c2ec8f6f07ae437c17388490eea1f6c3b8878308d6427412981d303aa383470d90271a82084c6f78ce31cc20fdc2ec90411cde173415e80b900aa37041ca82f505163474872c0ad1a0d34760bb80b7001e01bc68e81b8a04f084c6f78ce31cc20fdc2ec82e71092410473785cd03a602e402a8037055e030c87e81b90b5e38d481384bb1f2a08bc1b6810aa1bf13241098def19c6437c8988d7921d2075487250e9842637bc8928e0103da3d0c15e8f7d21d144c667181410222386c7a181d51c01437e05c805700aa38046bc81111e8542e60338ce28427398405c80a708d6190c6718c5118aa067401090df1c8e011c1fb821300ae38040f482610f9642e403447cb8b6200843b8876f1e06196c79781a51f720d4c0f887caa17302e402a90b91af1084e6718e6121be391c1fb85d9008e02e48988d07226644d470082130f4e1ebc32d8f6f05ce3d0c1eb806b099204cc088904b1af144d6671804707ee44cc70681d91c3644042d890fca26700847bf9150a263067405c913108d5437e0ce80b908d6016486f8d07226301d485081e92243)) (q (ReplayFast.packedGroup 6 0x469400d81731e0227ac0cd9149008e01148e3cab322422de24f5caf307ea0cbc1088341045e30540ce832f0a420cf4297840117ca00e415c8add09820a7c25789ea95e716d486d87af05ce1eac3c2821100362bcc044800500e2066c03183e70dd60fd40ab8bc9215a2ab28e1c3f5080e3012579c5b500360cbc1a0822f086a471c01c8af307ce104c207819b008e3012579c21113e92bb655a90ad180927d62158f33065e1b9c37586af1e9247345f0829715e527ce3738c0092df08448d2801b065e0d04117853302e214840b991c323963c4c01b81af03c611744fa896f086e2f145ba8adb02960114031876f0cb63e4c36e8bfc92df05bc4b789e90a4214bc57680db097e27ca576cadb0c1a10044f749f58a4214cc22e832f02de14bc39184c5239e27a44b789f513e61a4406d8aeca39f10dc5e28bf915b60a6c8e6c62113d9472e0f386ed16d547261da86c300cd471e37384371801470e59f81d7238647160b99120a387471410891a500362a948e18071238e1dc43c18089086e2d5420990a8a38f006c0ab820496d32dac3738b68a38b075c0ee8b528ffb10dc3fe51c3865e0d0411785330a42116c12491c1886a236259fc341066e2cfc765825aa37b290c01d8a32a3730b4c7ef4af782e204cc0a5813716a62bdc1698126967f46941978341045e46e43328b3ea077010c09b903a967f468c5b38a8f00363cac3d782e7237a00e452b8ae90a6614a4290852f02e62cfc10291bf816e3c2259fc147167d46f654785330a4211745fa91bb886e262a8dcd1a5065e0d04117853302e205bc29081731e2600dc22e866517ea2a3c5748437042225bc0bb8b3ea34746e48d18a8aa37308341088b62a36f46dc11e8239171146de29985290a4214bc553823b1e1146d60b980b6a36702dc55551b18ce22a128d7d1af086a10bc53f51af950a10dc5f451ad8dce1ce280cc1bf20322aea8d5d00d00cd46a63378beca34f19bc54351a582e205cc00c51a3841e29d28d0c173040a02bc53548338aae0dac419475f899a1d7c80a519f810606028cec5c70b8a12f28cdc53f19c54666764803122cd465e0ca819711151f862b486ff02d214fc3f046b1855e460a351c6a30d62169a8cac8170afd464e04a818ea32315a44df518f87fa0fec66f518d9c5a332c2048e30a31715643a586a723130dc438f47158a8e135438a50e58abe43928b3c55f22cd461e07882b6a2f30d341319178a30b171431c85a50d69460e2e681b8a2d3157c8b45181838a079a8bfc3070392079a8bec38b04bb1b342ba873884b3097419a8258a2f703cc7a7515386d2454a8bcc1f1043545de0e182e4a2ab1b5c8aa517581e612fa8b9c62304d2430a8b8c12302c545be134862522db11f4861516b8ae61d141c5873a9d2f154c74b516981e2459a2c5c5510ae61d042c5516786e20e728b2c3711d92113c1d551639cf21ca28a5c5512295458618d915f8e9a0e9218bc383062d45761b2874f0521456e1c1836322b30c6c3a883a4a2130c6c884515786ca3b728aac12505c5454e07881868ebb0d643ae86910f4621ec38a514b8e9e3b728a1c5470e2505f60f8817c8d131a24252513f85a6016c7784e4784ca391a3e0c7df0f82086289ac30f074944c63678738a24f1c544388182a24b15343bd511786fa3c52884c3630749440e2e685c90e4543f61b290f7870609c41d350ed86ca0e143a190e986320e92873c1f104ca086a38ac6270a8e1c52872c3711db920e62b987450b111f162a38838864b0dc40c54321869a0c943f7839706460c8410d82a10fa21f12192ced90f9e0c92871c41f0879437e2b98588864b086c19282a0a1bb1d2c40d50cd8b8a01b2861c3790c8a15bc43e50b9839a3ef2857c3790e513c562b78f149ef70c6c7bd50a186ae1a443884ec586c23b1471a509d8c8e3a4a83bc6a720ed3fa613c8fe8a10f0e5c841ce990e2541f6322887ca0f71884387507786de1d2c2a8871ea0c3107c21c4fe98d2232c27f1c0f909813e062a98f809fb715cc3a085889f031e841ce8031011a038c00c4f1784f232c61ab8cb10e21032e24f80ca9e2b19143954ec59d92157c1118edc9d1306a415947dd86c209bc3ee4e71893613aa737c5510ef511ce20f84729cc33fa422d4e5781f20ad2723c64710f938d618d83a89c371d44706c48d0b1938061c28747074d37be02e8ef090fb21f43954deb8be241ea6e0c381060a0e8a6bccfcb043135761c08305074935062fb83dc9a0f193c3954ce381aa05fa658cec50541321e19d822a9903126c25e4c5780fa060a628c75118a1315607f839c98a30c3c1d4481b8d521c7a403c6a70e3d1f761c183a68f9b154c81747a58d721ca23c6c7510af51dee2b885888ebb0d4c2a0808301b6060a2bdc54d0b11135643b8811087911ae25e845980723e7a210c3051ef50c9e0e182548597154c0c642c980ba0f7a148c38106060e92135c26b0522014c0288c80852309ac658804f190d09ae0218045008e3572122c04507ea179c0348f7707ad084e2dd90da8417442c14c8822840b01040314185829643640adc7a900d502e6018810b02de061429a407388d602e4039826b215a391c0ad85e71c02076c0ee8e0d064e1dea0adc2910af6135422c846b017209ac8568e4702b601cc0538ce318a231541228d79042638340cd877b03ba) (q (ReplayFast.packedGroup 6 0x19c099803d008a05bc5c6903d159d00f60358143026605c40b981d5163200f400c4b1982de44fc08382ad1631416e6338a21147e416c2ed8a3703aa28cc8a887af0ffe316a82dc0290b5e05c40b786010eee21145148edb1e060edc7fe8213094e296c51982ad006e042a633c5af02e205bc63386010eee21144248edb1e060b9c8808a21145200a410983b71ffa28cc2538a5b006e31b6157810a98cf174c2ea85d720b61dc4636910118cd416e76d8c5a98db440452b4c5b8bb6175c2ea85d30b5e316c52b8c6794be3e5c5324c5b804640841da842b18da316c6338f9718d131b62e291c118be416c63651c18b8a1a0c36d8c63172a30563098f8693d7306460e86db18291e560428a7b13d62ea48e88b9914760074205815700d61dc41738edb1e0621243ca4bb98bb23d5a3cad1c1173a16bc7fe8f5723962ee42e985d5177a17143418795176547060b88173238200628e8c31d13d62ea40b891d1024e0af41698b6f234a475c8e68de1008a28ea8e8d1d1234947565ce8ba5237b171c8de51d195fa27ac5d491d116de47548ebc40b147547562ed91cd0c0221241738a3b23a7050c03551d1a3a22e842fd8ba900362bf4294852f1476102c0a191d3173a475427683e4a3ab01ac3b88edb1ffa1b7c5dc51d38086102c8e6801b007600e45a88ad320fe1dc41738f031092069414f8bb923961b7c5de51d180362bf45d485d907e64124028880b0ef228ec0a18064a39f168431d51cd8b5e16c45ce803b16a1472e2eb8600a38300ec01c8b511eb22b4a8dec44b079927ae0b8817313d600628ddc0472367055c03451b188ae18ea8d7c131057a3d0a8d6c4010ee21dbc76d8f6f20423ce45dc86dd177943ae36291ad0d154216555846d17652ca62d0863e93d728ec84285e9010a16f430985a713d62e7420090eb1e022e84594804708021dc43b78edb1ede408480a8bb90d062ef2875cb9d14f62e947b690eb0c7606ac01e508593d62e7453d8a3b080242145d2843121d62b4c8d3c14d15da4202875c401003600dc5a88fd710021de403580670266055c0a1804517322bf489f8b6ea10b27ac5ce8a3b0802006c0428341065e421401b822916a216ec59487711db640841da8bb9085618f438b8bc0965301ac0a98b28a10b02144f58b9d147610045d9801b0b7a29ec1a0833715a600f40a6806b0ee23b6c06890810b2210ac0eb81ab16de095c31d8ea5210a16841218ba121d62aaa842c05302e60fb487991b293d702141a0832f007608a484289eaa347133412250858b7a0efc209840f174a2e84230806d176527ae51d80390a4214bc4f5844b1e66312631e86a7098127ae5d2896f880e2302042d1a5010a2ebc53d89eb173a28ec62483e707ea102c4b750198f52018a624ca3b00722b4c0a6803b16a2056e0ad8f2a93d7021453d8baf234a16cc4f5821516a200dc51d8ad30802053459fc0d115db4214400496f92de2ea24f5c5210a660eb422e808514f62ebc1978341045e46ea4b7ceff17410216042896f14a525fe7658aba92df3b2c042832f068208bc8d2896f17e2006c5458aed16c600dc4bf8c3508062b9c55d80410f3125fe5f8897f07ce0fb477f8c0c92ff2fc45768b6315ce27ac3b8876f1db6196c624897f181a2cfc4f8c1730bce215c80c497f95ce2fc40b785210a5e12fc84084ad0862309420889f1010625fa624c045167f075c5c24aed84261ebc1738b3f186a2bb4606804707da019a59fc2130f5e0b9c201914900ce19a455d8045189246d41298b8495db084c3d787ff05ce41c48a48fd715764434612496f803600ec01c91a316c6294c573896f13d527d6021813700c527ae0a6806b040a0fd4203840b15763034612910d186925be54587711e06068c8a890f90b7230d45e986eb189902161978341045e46940428a21042225bc4f58437237a290c01c8aed085614842978f3313ea13024f5c085167e46941978341045e28844b78dcd148e084400d817313d646f479587ab0f0a2bcc0578a2495e701c404449eb8a6614841d683e908ba27ba4b7c085144225bc299852115e60eb421b845d13d52bce521841315db19bc52749eb810a0cbc1a0822f144208444c5496f84220cbc1a0822f0a66148422d91c11495021604291a7010a25bc5418f01236125be04291a507ea006c02380670ee23b6c78189eb14ea16d44b749eb82e205cc789803714fe29b42d980d092df468c0d18a74810b2cfc8d2896f13d62bb40428af28ffb3b2c55b4085808e084400d80710cde1ff45f6803b00722d7c5718f2b0f4e1eac3d787550f0a0b9c04280cf00c51ff61f687fc95db2bb43378c08a35310dc20183b495db17cc1f083e7081a2bb4579cecb0cde2ada576c7fd235127ae4b789eb086a19bc61049eb8a66148422d8211065e0d0411788d892df084459f91a500360cbc1a0822f0a6605bc290833d12de06742da90db0f4e1ebc1738af313d6116c57680470336018c1f683f117d230b401c82b915be0a7c4b689e90102033c3aa4aed8a66148422d85b521b61ebc17387ab0f0a1e9c108801b065e0d0411791cb07ce2bb4031801b02de23644528435235e020401c8755019e2b7a576c0050082022421a8aeca39716d486d87af05ce1eac3c28211033645240028089086a46bc55a8c05081e42b24f5c96f0b6a436c3d782e7167e) (ReplayFast.packedGroup 6 0x42024f1c75502e605c400c803716fa2dd45678431234d25b60a6806a8eab00743aa8b7d16ea2d3c467c2131da63f5a3aac01d008a019c3b8876f1e06196c7ff8b6704262fd2347cf0f034d0ae620781e706321a3a0d3c0cf000a1e540b88173150e293c6108b81034e2fb478981e8834f011400e843107fa019c3b8876f1db6196c1da859110ae06fc58c8ab6819f00143ca8df7034e2a1c61c8a4f019e0ae43aa8b81008a3ffc3da8f03234a00e401b8bed04262d7a3aac17102e617ec00c8039006e2fb45af82130f5e0b9c3aa8ab718be0f9c0358153166d1d5683791488573033c00281a7149e1e545438df718720d040b8832f066e05cc15c8c5f04b62adc11e87551e2608a45af820d119d1d5600281a7149e033c6fb82b918be2a1c55b8c3917da1d547798b808eab010420090f285732b8c290852f081a12fc3ca8a8707ce10345f684ad05722d7c0a6801d010a01ac3b887751db63be481c9081187a10ac3aa82030c7a1c5c622475582e605c400c83e718721e543aa91b5156e08f40d589e28eab0d0419b82570bf6374215cc01d2191033e00281a7149e1e54543801d010a0d040b8832f02e6302415c8f13089600641148039019e0fd47bc8c410db6311215ccc09149e2fb41f691d0819f2b8c5af820d008e0074197816f067a30f415c85b9053e419486d89e912da033c3d380810ea93d165c48b791d3711b455341a7868205cc0b8832f034e3bd41144c499e8a0e7a4f0c2572369183e00e802314fd069e6fb80850c1e069c306879506820cdc624825704b607744f0832f066e0e8a624cc49065e0cdc7ce4c498f2a27b64f689f784ce099446a49ed919e09a447249e1a21a1aec347ce9b1215183e2de85210a5e112c209845918920f221dcc46d1e02291a0d3c7951bee02142de8a21034e18f431c860f02e605c400c83b90dce2992262cf5f01110ee65218a5706820cdc26283b9144a096c11e89e0877310ac8868a470bbe07740eb8a3f14b616dc014832f067a28cc159820d0532436c4f687a70f5e20fc3ff868f0771278652d832f067a075c0ee8a33147e0acc106829913c113165218a5b0b6e295c1a0832f066e148419e852f146e095c11d91b5144a012c8e0803703c628a426282b513ee28fa8e0ca371466436c32e8ffe834f290c52b8341066e069c0eb825703c6075c51b823b14ca1c5c51f8a430a4214bc52d91a5006e06bc51484c513ef12c414d89f69def0c0415a41a794ae47042de8a331dee10ac31d860f0b7608343868029065e0cf410987a703ba28fc532871723ae296c159883f0532177c0d38a47075e10444f351d78e2e296c33f86e114bd4706519820d14ae0d0419b8a3704ae08ec4c14ef78b763bdc86d505b8dda1bac38f4ef78b76083401487ab0f5e1e143ff8af3076a289488683e9148d37de042861323823bdc6fb4a758042007453a4ef78b7a18e42f4832f0a520cdc29086550e7e1c7c36e87389bef02148e08b8d000a1e545438a4f17da00746fb8b5f042616ec3d782e71dee066c8a48045156e47145c04ef787ce0fb46e68c089bef293c77b905b0ba617cc2fa8df71702019c3b78ecb23a5416e309905b23ae01048e28ab6a3af1724036842b171a2fb403387711db60ed42db8c3d0d62420457146b1806e1ac28e9c65b10ae2ada8e0c341065e470411451d1883223028e0c17302e23bd27bcc0471ef23ce28d0c4c905a9448634585a6a0b70d0419b81730cb202bc12a503d8dc2299277bc17302e23c4c1f38dcd0d76291c1f48a428d7710041fa8be4800b02141a08171065e05cc00286bb1dee3c1c789822917193c1e1f38dcd0816291c1f58a429def001477b840514953bde197834102e605c40028ef71e2608a43ca8409150a092410688b69def3bdc201840917d13bde52583fb14851aee002840b0d75319e3348bf498bf0d0419b8173016e3bdc15d4c5b88da2aba600c66918212f76173884920b12e362e38b8c963308d48da4a6d8ce619a461446bb94ae19a43ca403d8cd2295a002c79502e205cc01e80051442290c7898a3322a219a47818a57108a05cc0b88f13146616c47e38673148e2c6452540058f2a02140028a7f14da19a45fa8c010c262f743b78f6f10be316c5f285f307ca3e5c32a84c917fa1c942eb86bb2395316e79c886917fa1b6c5fc4bdd80d6054c5984a6d803a21144248f0305ce4544035806716aa055c0228bc503aa2dd2002c795010a0d040b8832f02de05cc7898229000a29d42d8802117ba21144248f0305ce06948d0828b0266050c0a68a7114da2f8601c8fcc97bb05cc0b88f1314ea16c43348fc70ce62a3c5418a85163310346e640058b8e2f7458c800497bb05cc0b88f130b8e19a43398b6704922e36225806c963316c48a88f072395001600e820d22a244cc33487ab0f5e001402380450f0a0b9c044842b0c762c643098c10807b1e5401e8084965b2cb42fa85f117212cb662f85f917112c6659685f30bee317a16ac04707ad00f601e877105ce3b6c4248c5b1ead00f682d8c670b5e00f476d88450cd23d5c8e58fc70ba6176c58c8b2d1506304460c8b7922920b540cc8ab2965b05cc5968b9118be2a5c890914915852cb679b8b2d1f2e474c58a4b2da3a62c8258ccbd717ba3e5c5f0403d804616bc1d687f7076e3ff4253803d00d6054c596403d80d6))))) (q (q (q (ReplayFast.packedGroup 6 0x144f28a2500ae374462f8a53144201645238a3700aa28b451981e71e561e9c32d8f43059a1b9452f4c5f9ba200144f28a2500b2015c51b805514760d0419b8c5f14ae095c11d903d18c5317e6e8800513ca289462f8ef29deb3e5c0864ef380aa28b402b8a37147e0b0c19e833705be22f262fc5e918bd374600289e5144a015c51b8a3b1de608ec52b8235149e015451680591ba219bc5294dd1948e3744309884d0cb217c452f4ef3944a015c51b8a4f00b2291c2f38055145a00fc0df87bb101241246e8c3f3148d318e5168a37148e14a419b833d0a5e297c17484f309ae0b344fd49e5800a27945238a3b00be28dc11c8337014e0d0412a88b8966f17cc8004b199e0a27a6225822e93cb00144f4805b13ca28da4f4c3d30a5214bc51684eb099e231a4f2c0a7000a06ec19b834104aa28ec11c85e7007e405c3dd846d1012295c4f2901514be02d43968a6493cb0f4c5108a3b06820cbc294852f07e60f5452785e9016a40041178a530422279436684e893c30fd443949178286133c12248af805e16ec457821291af2d9c2368aa4915f3b4c1da47958cd22a3a22bc30b024a069e36a82e281a714cc29485210a5e2a0c1068b58819f2adc11c8b80816f1cfc38f4085922e22bc04188d680ff0d0419b89e08017118c557400586820cdc0b980cf0016034c60280851852001412b80b708da2ad2002c0cf01a6292c0058c05008e069c3ca8a85000a01fc0b8817308ae092410681dd179a2c6400c804713d200e41f68be896332f3456f8b19203243e24f4c20d00ce066c3b885bb1e062fa487c8b3688af1e5406780050016075c03f4085810a184c3ca8005019e002c03f85e90cb20d0419b8457119f3b2c12a4457810a1e5400280cf001601fc1dfc341065e0efc0eb8228877f184c2de89e90c71034e23e80d2834f05c40b98a751e26183a069c0850f2a0014067800b00fe14cc0b8852102e6034c0d38a331e26115c1df85e90b7a184c31b833d0a5e299438b8f972241069e1978341033a08a40698795010a0014067800b00fe16f40d383bf948e118452b41a78c2618e44f4832f0a42416c0f340d3819e002c8e1800b01a62a0c2318ecb14d5034e3ca8005019e002c03f80850a660d041978521003a318c0ce88cf0452034c22b8be520a2069a069c0d318c60cbc1a0819d045223640b8817300320cbc1a0819d04520efc46b4c63801614cc29485210a5e318c6e88b5898c7034c00e8795019e0214002800b00fe14cc0b8852102e63c4c22b8ef303ae2de402280670ee21dbc3c1865b15e63ffc6314ef3808e14cc067852102e605c4789845701a600743ca8005001601fc042806708c21dc43c18af318c7075c0b881730ffa3bd482847fd8a660d0429483370a4214bc0b98257237d069e2308bf481a7069c3b7865b0f2a08340678085000a002c03f80d30ffa318c6e8c4631d962a924f4c32f0a420cf429789e91f0d318e23082030a6605c429485210a5e05cc789845720a2118c4bececb1e111ff610682030a6605c4290817316ae3c4c22b905118223ffc0eb8b7881a71e5406780050016034c03f41a78f2a08340678005001601fc8a080d3808e01145bc81d716ad01fe299817102de14840b98a87149e3084604801d07e2011c23e81a7041a2d7c7898457082e2fb44be807f003200dc57180d307671dc403340d39db61d6406983b2834f2a1c5278c21181211f402383f1003a019c3b8878315e61ff2005c0cf000a1e540d38c21001619ac61c400b8f2a033c00281a7149e3084543817302e2006400d80850a661484005845717da233c5af86130b923bca53fc69b0e3d233e1fe88ce801702143098005034e2a1c0b9817100321e541a0832f0b8e3c4c1148b5f041a18ec01c8ae3149e2a1c00d816f08560efc1e390ad156e236c452804100e22bcc069800a834f05cc0b881a70032033c0428341065e0cf429785bd14fe184c7c381d7045218ec31c8f6d077e3b043638c2d8d361a2a53fc1a703ba41c453f4a938802101c5f44a7f8f2a033c53f8c330cd6318a53fcdd11e1e05cc0b88019003630b453e8a7f22021dc476d8ffd0dce2a4a616cdd11e1e05cc0b880190036033c8378be9179a44043b88edb1ffa1b9c616506f8f2a3744787817302e20064837866b17e941be218801b0f2a19ac5eb91010ee23b6c7eb908116ce00dc5744f5f82ae2f12347c15715ad0ae60a5829712a1069e0d39071019e069c04285bd0a6605c429081730d1e184c15c8f130032115c779c1ab0c750ae604281a70d1e184c3ca80cf0b7a14cc1a0832f0a4208a415c91b08d1f1a3c6e8c0cf14961e543358a5698bf16f419e852f0c26169c37586e50d151a3e3ca80cf034e17b404285bd0a6614843478a77008a374462f84570c1e29fc03387710ede3b6c32d8fff151e184c31b8ffd0b4e1a6c5494c5f9ba21a3c53b80450f2a069c0b881731e26103c62f8a75151e37de0338f831ffd374634780cf080e2a12347c1a720e21a3a62fc32f068205cc0b88f1304521e5419b90ad04aa079c18c89ec966f00e456f4b1995be052c5e649e3808a41cc7ff468f8f2a033c0d385ed010a16f4299832f0a420cf4297868f08ae278c30986370b4e27a634d868b0dc21c7a4f1c01d02e205cc3aa8019006e278c02280670ee21dbc76d865b1ffe30a45fa8ae90862) (ReplayFast.packedGroup 6 0x1401f80670ede196c19b834104aa01942368b2d1766184c0428f7917792cb61fb80651f923d1430986591ef22cb2771c5af07693746002803f17522a1c55b801d07ea019c3b7865b1ba22c3402d8b811bcf179c42b4dd1956e0014067810f1ba20182396c6130e5a195a6e8c06508da30e4109c5f50c263d92069c0cf000a00fc0328341066e29d462980670ee23c0c069821318db071412a40d398122e840698f2f16ad084e00281e9039600fc03280cf18a6084c63688d7189a44cc3ca4c6da0020192109c00503d2072c02d803f14ea01940678c5300ce1dbc7b787711e062ea45af8a87156e2c34109819b08da3fac5f685b9187231047fb8c3c98a73e2c82d83f5181210242018c0517ca2e346004c4da10a2e82067c00500be033c0f44bf1881a46f255fc5e11ffe06fc1218aaa819f0cdc00280590682017c12a805d007e01940678b37181a2afc5d98b9d16de2aac5d48a7b080643ca55fcbf1189a2afc3348ab6989b29cc3b7865b186a218c88c8c38986b2e04612c669171130362068b8497e301941f38b8508162f4e2008bec819f00145e980cf0816101c61040cf80b2017c01f8bf1150e2adc06791e697e300fc02f805d00b219cc5ebcab5150a2df4539807104724792539c06b229229ca5e9c337000a01641a0805f04aa01740328b6f15562ea453d8afd174a007420490f522922ecc3b786130be6196c7f78bbd0cae1cb45e04baf9dc61c4a5c2c44b1e092d8e180831502552cee3768bc09623118c5124a5394a62f5a573c5f504964002539ca73027a29c255dc5f520012a2e092815e94a711b45564a1d8bd640b24f8c239117125fe62f8dd108da30a2254c44f1f3505ee19785210c7a18ec2e2871e810b17c432c406594a625fc606804702f62fc40328b63005e02141f384a91622050c034808512fe05ec20c8c0d17e20f9c3b8876f1db63dbc8108f3923b512a6042897f02f61064606804717e201945b185bb005e0f9c50e81670952019c8eb8b850ee2080c02d8edb03b6477c002497f82f62fc40328b63005e02141f3897f13e201a40a98b3a93e327c4573806516c646fc6128085082230d40bd8bf10b7600bc1f3816f0ee20b9c76d8f03109240841db81a523963134253828b18a6041c79b86df02c527c68df8c25010a104461a817b17e20f9c3cc897f807e01044bf406582f62fc404283e7237e30944f8803714a62b9c0328c0d082230d43fbc14d15da1fda032c9f114a6011c01b8ae7003602141f3814d00ca27c404283d302f610645f8803715ce12b4529814d008e006c1f387711db640e455d8c4c93e305ec5f8808507ce46fc6128a8b186a10445298c0d0046011c0f18bd303c2075c0ab8069175e2e143b791e10cb627c255dc6dd0ebe01ca545ca5302f62fc42d7808507ce05c40b7817300462a2c6068019007e01743cc8b1115ce050c03487711db60edc81084a718da3132545c17b0bfe02141e98418847f08d48f4417ba37e30940bd91e3151505ee8df8c25010a294c11f8ae7029a05ec5b1817302e23c4c00e840d181a011c2098c350bb20f9c034876f0cb63dbc16a904909922c4402a805b15762e147e48f43175e0af40ef8165025508fe0bd8b63007646fc612808514a600742068c0d008e104c61a83e702e205bc11f806905ce21244348c4d0ee712ec636423f8076294c0b8816f0266055c08182a917a505ee529801d02f62b9c01c91bf184a0214529801d02f62b9c2098c350b62103460683e702de08fc6268869108a44e47518f03162204cc6f381a4847f05ec57391bf184a02145298413186a16c42068c0d02e205bc25d810502663a8a0bdd1bf184a02145298413186a16c42068c0d017f05347514085810a230405f8abb00b247720bcc5b9053e429a05fc8c1010a02fc588805d23b902fe3b98bf1010a00348df8c25017e294c010801d16c62a2c2e78f0c817f47ac5c2877317e2021401f91bf184a28740b3832f02de14848f18a8b00e22cec451817902ee05ec57391230e46232c52991c10ee21dbc3ac91b5017e090411f87e910f61c4a8e0c085007e470403151eb9182021402f91dda3ba30328f4c65b037d479e8a4807123cb46d43b751e1807e179c48b8b1100aa2aec86088568ee723042008a52828f08e40a082c3040a3e0c0de4085a3c230d404291e4810f0ffc460408582e205cc00c91e7151605cc0b88f1316c6009c01c8a5315ce02142158ecb157601c40208b3b028e05dc03180870f0a1dca042ca530682479c197817302e23c4c1188a8b23c230d40b7840b0109479e8f08c35237e30948f191e597e2294c20188c08cbb19740d151e3806a11347cd51e1a37e30947808c0d23ba23028efd1bf184a1e045f885bb02de05cc04d803101a22b9a8eec3f514a5476e62686dd18a547660b8817300be00628ebc5bb005e3dfe7bf81a2a38304f459d51bf88ee14a42908b3b0b0e15f446451b58f1202aa474c23911d146c65d28c291ffe2df28d3cc1122432c5448b8b88a193152c1ae8712a0df04f44f1505b97520fdc5d0503d9ba2317a3f8c7c70fe13bce2338a8e9ba3119c631c4631821317e29985290a4214bc55a8f0908c22aca510caa71712119c5be49e5800a27945128057146e01545168dd118c6078c51f82c3144228ec62f8a5304220cbc1a0822f067a0cdc16f88d298c7)) (q (ReplayFast.packedGroup 6 0xc4566803515b616ec56f801b019e01940ab806b0ee23b6c781910f034610ac1019051001a0014018866b15d1084e069800d000a00cc018803500362dd45678b4f0b761d8c4b6417b801a001401981710a5214bc79181e7063a1b94184812709d9034e0069071019f034c20580d3019e01941f3880317a5034e06780d3175205ec5f6802307662e043f38c090d1e179c02280670426474c3b7468f81a60ecc5c08045019e05ec5f6802300ca1a3c0338b5f0ee2172411381b91db607b415482ab15c640e461e47e781a60ecc5c08045019e2ea40bd8bed004601940b781730fce003402c868f156e019c5af87710ede089c76d865b0146405c3fbc42b20151f9e06980cf02e205cc3f38b5f006600623f3c0cf0766034c5c0804502f62fb401180670ee23b6c2dd868f00623fd457143b381a6033c0bd8bed07664764018803315c62d7c2dd81850fce2f3c0218b0d237204cc59f47e781a6033c0bd8bed076647640198b5f0b7600c43f38ae2876705ec032816f02e630243fb8b5f044e00cc051844f07651fde023817b17da1a3c0188ae30b76011c3f3c02300ce1d8e3b88edb1fe91a3e0bd8bed082f16ec011816f02e6019c8eb877104063b6c89780a282f7019401a816788a63e6a069c0cf00ca05bc0b980d3082e05ec00d80230042007c8ec8a8702ce028c4318227022905ee20b80d3019e05ec347876312fa1a3c0328a8723b2471401a803100662abc56d8b550082019c0a6877120ca3c0c3f38bf88ec7033c069817b0ec6476401a8c6717391d8e06780d3082e05ec34780650ec6218c614866917491d8e5ce8b750ec601143fb806690c7171c89547f7973a46dc3fb468f80ca2a1c0068f9a82f7105c06980cf00ca05ec347800d007e01642548ba510c62df2347c17b01a625f43474863956a4304431497d80ca233e1a08337119e2cda347c17b082e033c3478b6f174a01143fe80310f322b4a3fec4a900c91a3e3b191b70d1e010403387f78ede196c7dc8c348ec7029c347c6690ec505ee06780d323b200cc01885fb00be16bc20b80650d1e1fdc5698acd15be19a42278ae90c26471454f80412396475c57782031f2e05ea3f3cf2f0b8a080c03647638a6614a4290852f12f91a3e006884510923b6c78182e7076e019c035804302661d8c56491b90d1d1d8e57b80d90349105e20b80cf006a11dc381c41d1181105e06784170e06034c8ec87e70ec6019a3f3c0650ee23b6c3398a1e8ec70114539470381a64764067806502de05cc051822703d1105e06780650ce61e520b3cb5515b6172411381b9055207b2069c0cf00ca034c3fe81670036008c010841708ee1c0c22983b28e0705bc0b980a3044e2d5420d8802882f2b0c032416780ca05bc0b981670ce60274254809b082e080c11388010ec6045220bc42b1dc62a1a1d9c4171181059e032800d02ce1c0c21583b31db63b8c3398a8682cf00cc01a800d00fa14cc29485210a5e080c1d98edb1e063cbc5ac816716a90ece1d98173008e011402091c68e0705bc05041678b5e059c02385d900ce1dbc7b783d70fce1c04381883e8ffb01940b781731742011c3ca80670ee20b9c76d8f0310921ff450f80a3239a3f1a50fc42b089e114c5d28f6117391ff60328203044e3cbc5a8479582de05cc3ca47638ec63cba069c0cf01a629b4600807d00ca059c0b78173008e176403387710ede3b6c7818f6f07ae19a450f8b1d0fce2fd43fe84531e5e080c05147e78ad616bc33987e707692c7650f856b00fa059c01a803317ea2d9c2d7910f0ce61f9e20f87e695873e6c543c44f08a62fa2536c0650036008c01086690ff910ce299816f0a521484297817316b210cc5f247fd82de05cc5fa843316cd034e06987fd18991e5600d87948ffb015c76540d386820cdc12b80d317422ecc23680b315551e560118021173a2d44219c453047f089c0514213801a3b2a069c0d3008a033c03e81670cd2287c109800d003600cc0338b6708661ff2109c065095229b2069cc2516dd033e00280d300ae084c0678c3516dd033e00280d300ae084c03280cf047e2a1c561801d0f2a29ea561c005007e019c3b7865b1f721924002805700aa469a543c005007e2ea45438b81187200746fb4213819e0194109823f98a60fd45618c088427034c0328613000a015402b80cf007e08fc1098a8316f22c1c00e80670ede196c7dc8fef046a021460c4213800a00fc06780d300ae01540328613047e2c7410985f1165b3e5c54d4b1d80ca184c00e80670ede196c7b78b2d15f23ee411a80851ef22c7211fcc09150e2e04586801d0bce21340338c410ede08fc0424a738ce62dba109ca8714e229dc54b83f71099034e06780d314e6084c604410d9ba21cb40864dd18a520cdc19e852f0d161c5c39c421395662e845418065158645243b7865b1f922de4002821318012b0e2048c0507ce100c5c28be494e7033c002803f1ba20fdc561805b14e60074033876f1ede3c3402d8b2d15453c36002805b00ca11b4596821316292cb62ec904894e717641fb8a6b14e244f45394ac38bb20fdc002803f00ca0d0419b82551586007453d8a6b14ee218c23687bb151e202430983d7010a133454b4ac3866e0d0412a800507ee00fc03285330a52148429780670ede196c5968aab154e3ffc78486131ef202145614b2d87ee) (ReplayFast.packedGroup 6 0x1fdc0df423f80160194067807f021a1ff454180d30136001401f80670ede1e2455983bf00e2304411e80aa821b002c06983b3180a04343358c10821b0ecc0058065019e08fc20b85ef0b7a184c34183ad0219105e00583b3047e01fc03280cf02de05cc5bc8045082e0674113843303c6028c0118bc90856019c3b8876f1db6196c1da8f930b6e27aa20bc3b300162de402280d3047e01fc03280cf0b7a2d5c01080670ede196c7ff8c110c2617a420b868397ca114c31b86830b4d0ece03f817302e2006411f80cf00ca40dc03f91d901a60d040b7833702e600fc02e805904aa183c8db83b3044e078c051842b0d8a008c03387710ede3b6c32d83b5236216440df8aa708ce2e22362cb0316ea2fd45e285e11f09183e2f6900087670ecc3358be92362008c86043b382de05cc5b38bf50042475c03382030ee2028c76d9110847f002c069807f00ca033c2de8005076608fc36291d900b243843078f8b20a21d547798a6a8d8b01fc069800b000a0ecc11f803f00ca033c2de8a83003a019c3b7865b0d8a015c5bc8fff1822184c2f488568d8b0efc81e460f80fe034c0058005076608fc01f8065019e16f41a0833723b2017402c90e104aa183c0f186c514ee29c4535814714f91b1636290b716e91b1646b86c516061f9c55148d7978a2ab43f3c43111d11b1619b833d05d60b0c0a382df155e10c448043b3807e30148ec805d00b22f5a11fc00501a601fc03280cf0b7a0d0419b86c5047e17b48ec805904aa239c8db86130cae0ecc2d3423f800a00fc00580d3019e019454187e7003a019c3b7865b047d1b167b68005007e002c06980cf00ca103c541801d00ce1dbc32d823f0bd20efc02b805516f22c1c60e8f97203e306211fc03f18223ffc5bc80572079002e03f80cf00ca011c005801d013608fc53a8a8503c629f40ab806b0ede3dbc80a8a970bd611845968a8e847f0194067807f0016026c01080230b7a08fc1248b5508a60f4425386c490af195431b82130b4d1b1659281530afa01ac8298774847f0194067807f0016026c1e9816f02e6089c05184530219026e010802302de05cc3ca860f16aa113c11f400b80fe019436284a900161b141e980d3013625fc08ac0571f31043620a88c081370d0419b825701660f4c62f903d021a2df2005c6c500ca033c2de86130bd2026c31b8639089e080c113811500ca114c22785e90c26011c32c823510ae094c8eb800b17d1215e0328453008e019c8eb876f16ea196c17a4115808e0454033876f0cb6118c32c8aa5046a094c17a8b4e81370194362807f02de05cc04e863501351a0e2f486828427184c197852104251b160028065019e215c1df805500ae16f42f486130b4e011c033876f1ede196c32c8655046a0bd457c8feb0d8a2e421dfc5e90c260d0419b83bf1ecd215e02380670ede196c00280d3019e25b442b805b13e616442ef8a8f0336075c46b49f3808e019c3b78f6f07ae27cc2678b1493e711b42678aa292db011c033876f1ede196c002805700aa25b41eb89f31ffe133c57c49f3800a015c02a912092db177c2f38b8890af0f4c7a291b705e91f9e2de86130bd2169c32a83b38a520cdc19e852f21d5034e03280d30fcd059e1da8ed30345034e42b8ba500ca01fc0698ba10766033c2de841502ce29ec00e84611ef22ecc50e8bbc82cf019403f816690af019403f80d317420ecc0678795173a008c5d08047235a019a3f3c07f01a62e841d988c08f2b104c8de43b387ce0fb41f891d481a701fc03280d3080e10045d28bf11739034e069805915560cdc03f91d9068209545b78045019e17b4032879514f643cc1d9479581a6017457e8143066e01fc8ec834100b209545b78045019e17b4032879500d21dbc32d8abf076740045d940d3a34a01fe0068005006a01fc5ce8401001a0014018807f15a600cc5a88035173a033c59d90cb173101fe0068005006600c401a801b019e034c03f83b30fce215c0ee896d008e294c4f98a1f12fa235a50fcc5b17e927ce006800500622ba42368a9e92fb1d8c0a58fe50f5d25b65f28add16ae06145e44857801a3e6400247e7801a001401a86ba8767033c03f85ef001a001403285bd0c260ecc7c3407f90ae034c006800500ca033c2de87e7001a2de45c4807f1d35215e069800d000a00d406780650376011435d885700fe46dc4b6876f0cb63ffc0df85e7182125b600d806690af003400285bd0fcf184c2f485a707670ecc341c613065e148432a82139dea3742086c0450376019c3b7865b1ffe318c8d840d3801a001406780d3037605ec02285ed006600c401a801b001a01942de8a9304260434566806723ae1dc43b782031db6196c8878fff08564144574410d806a2a4c022907f0ee21dbc76d865b1ffe034401980650b2216ec0df8b67046a16f419785210c26169c32b810d076718dc04b863884272a4c022806515b62d540a6907f13c641943b78bf517f2196c30985a70d062ff42f288571d962aba069c0cf001a3c04067800d000a00cc0698213006a006c1d981dd029a01ac3b88edb1e061f9c5e290fb16a51f9e0068005006a00cc00d87e716aa40e45b447e78ec6442c4f98bf8830b16ec0c247638b764362347c68f1126035c454468f81b6036444543b3819e003400280d3042600c41d981dd15ad0ece00680050066))) (q (q (ReplayFast.packedGroup 6 0x6dc35682b695c7126c7e74adf82e209fc74f4ad78a960d7456b817e95bb06d407a82b695b703ec8c94ad790e23a42569d1790f3f1f1c3cf4acf8f7e0e6a566c3691f612b262cd904490cb00c44324ac383520ada55fc1c503d52aee30686f88d170a043454aaf8c122aba55bc60d0de92ad613e8ab383860b824aac6cd12a92abe35686f4955b15541dd8a7309792aae2ae818e95470e74551818c954f42541a34aa580b21062551c031013d2a7e0c6839d00623eba54bc7bf063d2a4e1a381fb0b4d00d601a83d0951f15746dc844f03192a1e07f818e950b0d445384a838ca6169a53ec1fb220929ee3b6839894ef0db404c822e94eb1f1c8bc48e786d2239a539c52b08a929c6310914294db03e426143bd877a1742535c3bb0985073e2d386d3039e0b8252fc27d14390a9615282308da71b2436985a694b70da41ce4a5786fe391a529c02b20c91af637f86bc883b0fac20e43b980560ee20a3c045028d291e02291b294870fd48dd4a3f87ea3de23ccc3ff0f3128ee1ff8de28f4b1abc3d24a3786fe341a519c5ad2395034e2dc80d2945b0e248aa4a2986ca4582512c49b22e928860c9919a93eb007c4fa4a1f86aa338a50ec3671d11117e205845e93e700ac87c4829804e3f5a016c02d1fe905ae0259016818305ac06047018e0220a2340c7010d011ff61ac87fc8e5b0df4396460f86d6183a297c35d0a5d27ae017910e85eb014c17a49e58a8642824bfc401204125b6016903891d3056489f48e78ab23152471c5511fb501460288fea8eaf1d5c7b148d786c6062a228c5c908a10ece15383b28427172c10948cf86ca452a43ec55f2311218e02f8ec090af00ec7e148358a7612142bf47fd8a92467a3fbc569090641f23f3cf05100608a207ec0fd031d1e9613e80ff1ded1e261b580f90d660ad23aac1c31f791cb62b687a48e5315cc1c487388d8b0db47c046bb906a1ca2193c387064d1a0e1bc864704ce21f228bc41f0a82145a32cc6af1fc5183e354871c8a670d9c18981a9190e3a22297c54b030112e636686f2895318d41d544678d9640aa228c033044e06e2222c44508a214d2219c5c51829107601184178b5e3a8c2ec85af1f8e008c42288431db63dbc1db84f905a90efe01085b11d450ee6257829f01bd0ece0629042866f01147dc423f9db63c0c6544213807242420bdc02f0b760eda0b3c613021b17cc32a40d3853e0692067c24304be265205cc00d07c1028e1dd841c810b0b0c6f0403d889618da002c06506820cdc00280cf144a00f452580850146291c2f680b904aa119c8008a568173001401e8a4b010a279403280a3148e40dc52183f923b2075c0188a331452432c0ee8a3e8147001401e8a4b019e2c42042c005007a292c5278673147500f6067800513ca01941a0816f066e113c042803d04aa096c0518a4f0172291c8ec8863003600c40198a431e0e28a451980a1095a080c85e40b9800a028c527808513ca0f4c1f991a5006a4742051c065019e0d0419b803d04b6184c12a8085000a279422783450a6605c4294852f0b7a075c3c08f0120a218dc5198a43148e080c01783e9217a129c25584ad14b628a435480b8807b0214067800500ca028c01e85ef200228941dc8a56807b001451d8a4f007a028c55d80648147021400280cf144a28ec0328a370472012c0518a4705ea1eec40480d3149e0fcc236901514ae41a452f40d3800a019404280cf144a028c523846d2112295a051ca3b119e295c3348a4f02e205cc0bd8018810b00144f28065089e033c51d834102de0cdc0b9800d007e028c1018227146602141f3880314860fa41ff800b148e293c3d391d90cb628dc12a8fff0c1e295a042c00513ca01940068173089e05bc05182271182021452391d9082207a2042c0cf06820cdc6368065000a28ec0678a2501a600fc086805b146e11b417a8a570f76184c4048085202a297a086c3d30a5214bc51684eb099e2662069c235047a08e452b8abb146d033e00289e500ca033c00684a9000a033c02c8a4700aa28b402b8a370bce00fc0328a4b07de118485f884d14ae202c52f87bd0be20bd411a872d14c9033e0028f9913c901fe2dd807e813704c40af407f805e059a005c02f0b76068a002c06500fe002c00280cf0d761e548e1400580160f9c069807f019e01941a08529066e14bc2f691d9021a001402e805904aa183c8db809b07ba28842768213080e30a2109c3370682095419e86e505be238c109846716160b0c5e6421395460b0c556409b80fe476403280cf00161e5404d840116e9026e06780d3001601fc8ec810d000a017402c8065066e0d0412a860f0f2a026c2f683e70a5214bc10986e509da0f72109c40117ea3d7c4f1410d80160f9c0328803019e04348868a92821b019403f91d9019e0d0419b82550c1e01fc00583e700ca200c0678213222a0432109c0650046026c5f48aaf08ce2fd2086c00b07ce0194401807f23b2034c2008b7516622fd48378b028017034c03f8065019e0d040b8833702e6043404d800b23b2443412a8b37003200fc25491b700ce1dbc32d878904262afc53b84b9154d084e29985290a4214bc54784b91e11002e03280cf00fe043404d87950016034c2de8be50ffa001401f80670ee21dbc76d865b047e015c5bc8fff1822184c2f486550b4e196410982350c6e) (ReplayFast.packedGroup 6 0x1aa47c0508584d20e5a83ec53f114541c617683969da71d34769473787161cda7d2c62922091bfe37f81f11f4a28da837c35502fd2cfe1808b3e9def0c7455d4a438042290a629c36f1ded2bf61838c5294430dfc57e47a586d21e92069c02b01a50d061aa8a20865f0d04002861d065e08ba089c0530225412e02a904a809301248da4baf8a7a2eba834c4f5138d0a1e0b88286a0cb0494402505b8db21bd2585c31516153e8e0728fa293b315a42b289d8a0a7172c1e850478ad22332438c8710f89411641b857ea08701741f1503d8bf6169a7f5c4f513a5246e4dc891989ea26da01ac4530069227644e889709fa246a30dcfeb12310806100861aa0730d3c7a550378a561474260502d86b205fa7c0c36b0e45221e7c088868d771aec2bf502b86660ca415950218ad20de47a54017802e004404f4105818e041280bc55f0e45402e1bc86bc913b141c44e4f9186be3e42543c369150d3ec624f8fb09233246444b4ff7844e461a0c0c34f03013fd61a88b909fd7141c280889a977b2ef47d7489d89f622727d1c4a31f453f9629d853912413db67b688b69fc716fc2e182b29fb717041e74fd7a28a0aca7e1c88d0326228a351c36b0d461c8a5a8c88d0a06231213fc27f067e0a045a84e8f86223a3a7dec8b711461ff44614fb9931e275c31389c89f6309fc8234fa384fe433a594c59b16512a4e1b38a92930314f429f853913013e763ce87fc9f37171c1e440358b8e00d24f7c43713dd3e5e8cb88ad032622527c5c8bf032a228a7c2c53d0a76272a6c3c23d0472361a7c0c8190afd3de674c831e9eeb22dc13188b89edb1f144654f67911a065c45f49198a06246238ac62706b61c5240dc015001a042a34ec69d10351efe3fe87bf07351f0e87387c3146d317e2ab8c5e9ecb21f486690e49ec7171431d4f619dd205927afca3705cb3aec53841cd8242073417246f18b7a17143784f4581e6063a512c559144925f6011897c9e4701a43d481a29e2b15640c64ea18612070c75083269e2301540944f0d8b9a1ad258ec5c90371074602d81d088ab215c0dc85c908a906ae0d58b1c9e13024c07781869e0f003c00680ae9def18c4352871c9deb0c740b14b3186362cc2779c5c50d693b0e2ae80ef1d85314e08e8c528feb1fd43964ee786a20bb44f28e991ee11c3e3578e5681330db404c40fd8ab20db404980fc840f0d4c1038299051a1c3a769c365100d3b2e1a582a09d8702540c44ec1844609d23f6c7ed1d3b3a0460c4e9b86a21c4a744c5f71ee91d5618487549c8f0bbc1504e01801e005c08445778aee14d26fbc0b50bf92a5e8b39199021112a61b784a8943f0bcc54b8a1e9a2706ac6894a7f86de29fa6f1c1ad0451116e1b7834680f301e422d4c35986a3a7222dc55508ba435c22d4dd18452184c2e486369b1f1b347fc4d8386c209cc7004d598062040a689c0970451341e14282e099c709b40e183871d852be61bc8af88d5712fc26086ab079932c62488db8850f1c241438346813b005c008809c81b31a442a180d91961046e1c1836104da3e7208bc11b000e045a654c6a71d61315674e8e91019a3152643c35714e130f62a2887113c929ee1ae8a7a96f30bcc5bc8a1e94f722044448c3d14f5201e2ab8806989b044462642e385060b8a418c6b9106131b61fa85e71d49319e2ad862f0d4a1c6a36bc3890dad0eae2ad83ab0e3e18a4317909898c717b42d34c5f8d4e1c6a62dc60d03d931563468e86987b0d7461e4c5385061d52626c37d0d723e8c396470f8fd221ec3874c418d1a1bca61ec79d1d063a7414d8e9098731aac34e8a82986b0a7c748454586aa151406d817e98530dd41cc476586ba152c3ce8e830a5e1d943894c258bd61b6240dc6ab0b4d1a661b5881a8d270e0c1b5830f22bd164e34c85930d2530761c18a2898330de478a4c11869a0862541c6511505086e1a6821a98130034082411584b6045412b4c058026003404f4c0186d61acc2ab872297fb3bc41ce4bf98b8616fc15b4bf589362fb61dd8ee697d3171431c4be580b6096257ccaf90e552f5e7e5870e97a7172431c469f84fa1ab434f81ce8ff71c2c3fd4bcf89362f362aa83bb09792f262d08638978b15547434bbd806200cc15b4bb38ab602de1b586a9016d2ea62aa8f10974b1aa439f887c95b715741b48ada9743128c29a439b869a0e6a5ccc6af0ab22e625cec38922612e6607f8e868f3f1e7c10d450f8a1e1c4a5c8c3790735085e0f88216971310bc4f54b818aaa1152287c50f0e552df63b58886962321bc7408b1096f31efc1cc4b7583ee09b411540d78a8a035a5b7c545069e035e06b817e96d3048485c4b6786ce06d458e46578bea195a5afc35d1d391a2e25086c70d3e1a2a5a7c07d169d2d6609d8c7c81f70d9c07d8093030d2d5e4378e810e592d566c18d130486363a5a9c23b1b892d462528534969f1dac2974b3f84fa1b3c1704b3b8c1a07aa598c27307512cb61f38600964b12bc3884b1d812608a2543c559150d2c3613e8aab1ab21c245864b159f1e1a5239ec3510e211b5e36b873c962315b451b4b0d84fa35641c3870b039d2c2e35780f9056d2c1e82886f89607187410d4afd8ade341a57cca7b1111038609183db09dd0376070800301b92bde28d852b08b92bbe438852e95570d9c0db86ad0565026604c8aaa95d3)) (q (ReplayFast.packedGroup 6 0x1ea488540038dc21b743728049000e0f9c0b68e390006078441290b91996375c71380211e3606641054003822e38b41f38e0505a234840258239104a42e46658e271e3635ac1618147037a000c3dc8fd5023213246a042d1a21a20947134199858635aa0b6c6e107ce10041f4816d1e3633520b6c6e10092001c37283e908020f9c0cc816d03c227d485c8c9319aa32e488682c3009e31cc11c81bd0f721f6c17c8cb9046f0e5465241998dc21b742008ce882db1b8402484ab0802066414c816d192506663708cae822f11dc4fa40078dc2001c08b8199046e34da13dc1d7196d08de203911b196d06666fd911b1a6d045e00386e1022e34da0b6c14503e9045e00386e1022e30cc2038a64822f1b8436e800701be08dc08b83e71e360664024860b0bd6051413d8407049242ec78284a703ea0a6c0b68d3c84f7037c37086dd000e08dc08b83e71e360664024860b0bd632bc85d8f05094e07d414d8c7d02db0f7436384e102da169a0fac2c305ee1f5c0fa865b10a908de72e840719d1045e02486e1000e0f9c78d81990586182c14c85b9022e0f3c25381f5028a0bda0fac7d90fae216c32d90d8833335cc2038c9282db108c7e04117803600e468f820a81bf182c2f580dc800f182c2f5800701bb1c2438585a6800f037c003910d07ce3c6c02486dd0dc203746348b21158a051488d8b9514ca0b0c00e814704162f040f08b6a81bb0f9c00380dd000e0f9c2f580b881bf001c3c086e101be446c67d40df8f021b8402483e7000e3c6c678814515361b746858a9d0586037400d803b041633e206ec0090c161b742f583cf079a11242208fc1219500262708d40800f1b8436e860b0092001c3c0819901ba045c02282d1003a41cc06e86e10f020b4436e860b009206640038117008a037c00482bd0d9e3d0c0e081bd0bc208d405a8e4c81bf007408b80451a8a0f9c85d8cff01174064885400981ba1b843c082d1003a1b7430580490332001c08b81f50896110421580451a8a17ac25383c70116018c3b887750f061e44781885b0fb6442c67f81e104f6002414581b9065e0fd40228c1f13c63f043988ebf0db202d427282351ade0b0c0de4009801206fc2c885950d29002617b82c1057e08dc004408b894e1b8436e8d450092022c00e804507ea3924031829b003a1dc4781910b19fe0e440f0827a81170fd469d40098b260bec37e8351072a098c044808b02da00242a587df01be1e6c0bf42d187ea340213dc3f51c0d07d61f3848c822f0fd46fc40dd83321b8436e8d450c160124003878107ce1b946388cb719aa045c0f08cff053216e4013827b034a0af416187a70f561eb4649865b0f0a1e4c17a81f51e660f34253803918fa03740bb8ca483eb009c215844b19ca0854579844b19ca0854220842b046a29945348c7303ea31f401c83cf1f82139468e41f5804e0b441dc4117996e179c63883e703ce32e45c290bb1e0a339421584490882084408b8c9303ea31f48338e87004a0a6c24f827b057a0ea46398055209d0ea60b58af30f0a1eda1c8c02504221e0c3c880df05a30024044427b9eaa3d0a0faca6514d207d47e04117899e20ec16187b91faa045a0faccb909ca0ea4652839507aa24420ccc6e103ea0122003c78107ce075c0ed8cff1a8a001c01c83cd0f2a10ac0cc81f582ae055465241998332008488587ab0f5e1e1417383f50042381c680820d1ed6018a0ccccb918e23394795820d004e1eac1058785057a2bcc63981990cca339a003cd1f17e2001c63e8c71004a034c10587ad03ea431a003c021000e442a0fac3750f5a21743c987a70b7206ec35b800714c6299c65c8c7d18e20e4425783b9041a1a5400480bb04f6165c64982d1203a1f4c11a81f50efd001e3d782e70f5a1e4c5218d3b0772001c5294d4599d20fd472749e39c0e37e44f18e4c9a6f34dc1fa84071c7d34de66d83ef19a9347e0ab814f18f933fe65783f51bbd2fc614b82991a8927d64fa8ccb07f2336a4fac407080238b2412c3e907ea332a024c82507ce384437286dd0dc2387c3058049007200ec69b8dd3197e034c1fa87af1c2e0b9c78d89f51acd01261f38cbf080e0fd470c8e1722562fc48868f1b223633fc70e8d1f1ace37c400e804100e2050c03187710ede3c0c0248f2b0472380a412c6e50dc2209465f4e039ba6078470150e78d8e169a865ce8707b9209670886e50dba1b8470f860b104a129c2578d37007218341e748258dc21b9486588250ef236740a9806aa04f0af481350cb9c221b843728d9d02a614342bc857d1c32104c2484e118dc21b9470886dd1c3e32fc4bf88010ef2008c8658067008e010c70b8d670c1a3c6a870c04300d11a5e2f38696a1971b9437090cb1c21436634a8595207d3e3e7c781a4a1af04fc6424acf9cea065456750cf8f3a20dc1cf4ff586f215b48b18ff4a19b153c3bd50cb880232fa443c887215d14ae295851d097939c62b88e70a183148c2c250bf82aa327a35dc5690d7542f62aa84bc9813005460450b9a172055c2008e10a173332c65f83e9028a335478d8c92a16f0d7c81583a4a14f153425e85230b111d5e1a582690c461d5a850c553031d42662a68e869ec3003c0068f60a0bf467431b870b20bd313613c8c4ca12b09a41cd4e5784fa0bfc72b508386a209a43119083073542463a691569f03) (q (ReplayFast.packedGroup 6 0x1f640ab80691d4a1dd411a87db0fbf207c13a47d9970e055c2d58ea28f63007400f8a6e8c0f165c2ff81ed05ee28e42db83f3201229842f886068ee700ec3b945978b6e17fc0f68597149218462f9860790e629622cbc2f70bfe07b42db885d0b2e2dec60780450b56198460985f10c0e306a2cbc5b70b9e1c2c29883450a4e147c74485f30b2e318433080728b2f16dc2f9859718962e2c2d580450c0f102c27145978b9e0eb433086670fb2309c812912b0f762a34173801d09d7102c52342f785ee2f1c2db84eb179617b42f981ed0b2e2f42275c2f7178e16dc275860517a113ae17b8bc70b6e29045b980450bfe0fdc0f685d30e0e21745ea866117b2401c42180bd8cb602f217bc2f7179613ac5e8841d148113ae52082f717960fb45b9834306721c1c0f085c31736037430385e904ae2f6411d864513f90bde385870905ee2f442e18c6285ef2dcc00d8a41008a0bdc5ef85ff03da13ac2f9859797b2198442e8bd489d716bc2f28a41008a1c2c38487070b4e17242e68bd517b61ec433f88451086166432d8611037e165c5ec42f78e1614c438483450a4e147c3838f1b09ce17dc74483e70db216a430582bd1bc22f4200dc82503c2006c5208b7317a22c0402285db09d62f7c3ef82f7178e416442482e702861e5a17bca4103c22f443ef85db0e1614c41a285270a3e173c7448bcb05ee149c28f870b0a620d142e78e89179629040f08bd10fbe176c4348bdb11e208848038bd491e3149c28f870b0a620d142e78e8917961ac456c8861803e245a3efc40307ee2f1c5e585f70b6d13ae00d8a4116e60114580882503c22f447f787bb0cb60b9c42184eb081628cc5ed86b115b2007c89444eb904a078400d8bd1148208845ea87df07ee13ac5e547df8d6e1f7c275c10d0cc22f6209cc01d0b5646a2028c4370769006e41281e1003613ac0288b83161e01142f2902502821eec17389e317de008c03483e7072221fc14581391222460c0dc8c3f0b3623c44304139801a00dc5728dd50271278e0f08b83204a1eec17381411222215c145887e922307845c18045043e24445444051904a006c028885d13c619845c349e390ba13ac02290250f760b9c3308b13028221fc14589e30f2e2fca4f1c85d10ae087c5468911803a018a3eccb7f16ee2dec6068b8680a3006c41284eb0bae21743ec8b8715f62e2c2d589e30c02210c7b780511221278e1fb8911821a2dea3ecc85d0bae01147c9865b10861f6458b8b13200e0fdc0868b0890bb1c2c382885c8fb301143ec8f92821b1c2c383810c89d707845288a39145e13ac4398a590be629241f9884c90e71c2c382866114aa21761108bd289d71c2c38487070b4e172452a86610caa296200dc82503c2006c2758a51147228bc53085db20ea17dc32d85b710863d5c52244eb8e1614c41a285270a3e13ac5c18afb1726010c0a085f71d1216dc2e68b77171e21743cb44eb89d617dc6218b1f20ea1f660a087bb05ce102c035479788064532275c0450e161c242db85a70b52173427587970bb601140428601160a2c6c3ec88448f2f13ac5878bef187e0504011879690bb1dc43eccedb12fd13ae205826b88022fba00dc82503c20cfc19c82df003616dc3ec826b10e613ac5288a39214a2912275c87310ba13aa439c7090e0e2c3c58f8b09160a164c36c84c907ae400c5dc485d8586050442e883b20ea302a42ec7090e0e1ee43dd8fd505ce3fcc03484c900461b645ff44eb97062bec5bd8b77028216bc7f0401b904a07842e9801b170628e457d8b7b07ee44f40a083f700d50bde89d8842803720940f0801b0be2310c5308b1f18360fdc83a814120b9006e2e9826b104a078419f833905be17f400d82c316122c5c43988430cb6192417a401b8a4e14b427585d30382196c42187b90fb6166c0f0870b0e0a278c439885d046a09b431c801b1222294452c866114a9006e2e9801b14a2401c52a401b8b36174c0a08ea500360bda4f1c5d31816278c8208c1f0db6305a4f1c40b149121762e981c10cb6210c0f0885d10e524460a083f705ee0e44145885680370a2c00d81b890e728bc58783f720822c8c36d8b1a90bb21741f3887290bb21744888a5918760fdc46049118e0e191c2678a0890bb133c4fd482583da1814412485b98060fb4534482583da170c06e47df96e62c045e5884d17bd1f663ec8a4507ea2f9a3ecc3e9080229223ebcf8b11911f4e3348c2a8f6f0fcc1ff8be68f5b19a463247ab8cca30da3d4c59718751e6e33f90928f2717dc27386d88f2319a45c547858be6197a3bfcbb50cce2e9a398c667174617cc5da46958e161c242db85a717de17344b68c3e8bd717c432f45b78e161c242e785a68b2f08d432f45958cde2e1a2c9c5d90bb62dea272c67316fd13863348c12877319cc615439198162fbc1f68a50865f16bc2d68bfa85f742ec244914485f3083c0d142d18b96426213dc4850c422eba11bc6250c4624920c3c363030d082e25585b70d29066632386bc82db0d6c3118bae82330dac2a890dc822f008c2d983b6800f083c7914003800e0f9c37286e121721b8400389f5104a000c02486dd022e04640ed8401196d046637086dd0092001c001882513ea045c200827b19d232e4657802f0532442c3d687db046e0bea08bce391bea332c71381d7221a375c6908021040a) (ReplayFast.packedGroup 6 0x6a0d7c01b0bb63f240228fff035e210c42482e7228206c410fc337036708d47db41b19ede173c5608a91225601d4609909f2092015458b41af808a3ffc2db85cf003600040f1870b0a620d14293851f035e17c47448c1310d21b7c62e41af8cde01147ff85b7036217cc0d741b18b6e17f46068c4a835f16dc19b823501a31c1c6fb40bd8552215a056c70b06860ce438385f3215a095432f401b8002078c5c18a5103be0c4c0568b0f017a03445f78857003606b61fa8c0a81a3100452840bd8626078c528804503be2eac3858709017a2fbc01180670ee21dbc76d865b1ffe30ec48b8c0b0be6169c2d485cd204612ac61f40bd90ae006c605884d01a2310a056c00106120c4c18e81e3170629440ef8bab017a2fbc01180ad0802441c52880450e161c243b8876f1db6196c7ff8c3b0be6169c34a85a903662b9481180c3218902b65288bef1706302c1c880ad0bce008c0228707220e1dbc32d8f6f037e1a5c11a84c9200a04e679c8c42815b2e0c0228bab06860ce412b8c3b1ffe11b43dd8ab905ce01548a080ad151102f642b80bd01a31b8c62340bd9706006c60585b7188617f405e8a89003a28fa05ec01b181616dc2e985cf0076011405e911f089a0f9c8a284a70ebe054c59c40bd808a1c1c61183f108c62ae402a80750032030c572801f00ce02f43b7401b8b6e2eac2f98c3b00362a2411387aa803716dc2f98c3b17560d0c198807d045e30343358c2280030ce419f801b05ee00040d7813903da2e0c06882e1188606c460581ad0076087c27384e315c9087e62190250f760b9c022821f1512007488941ad81a2310c162870b0a621c2428f870717de13ac0d68221043e09b42d38c3708ba2a242f9843713f230ec3238a0689d7008c62190250f760b9c02284e715ca052c200806889cf1ac437a44e38296216443f8c3f0516460a0d8c2f7000204e45c181af003607b40688c43204a1eec173804507a606c45f783910046138a0d8c139000206bc00d82f703da2e0c06883d30e0e16dc2fe81b104da02d20d8cc4310ae0a2c24c887e81a3149c0d8851f0e1614c41a28e8918160fd40688bef0b6e17c461d85270362147c3858531068a3a2460586d10da6139c2368ab900aa030c789812d00ea04cc544801d0c9231b2273c46d15720114572907f0ede059482540d183620eb4011859309ce291c3b88edb0b3230dc2d984eb01a21ac457245998e161c14110863f0d6210ac8408ae489cf0eb4273859387ce3c6c1c844e7987e008c4bf804509cd13ae0118045043e2a2421b83b509cf20043bc84e380d212660a88b388363011438487070b3617242e681b30b9e06c461b8c3f17de008c2718c0b0722179c24c81c1057a1b6426481570489138e5f78c3f008a1c2c38487071e36139c1f386d9057a12640e081bd0bc21ea224cc0230f6a1eec76d82e712da045c0348ae5094e04cc7d9446998160fd403343d18f760b9c52341af8002294409cc5c30c0a0372025c70b0e12318a000c2f7003617fc0f683d1027228e452285af035e292423480010096289c79b8a61058a12643be83e710e642b452c449994c216bc2ed87090e0a21144218edb10be126426486c10cfe0ffc3bb8a5d076e28ac2e6881e8933017430883e488d306bc52485db0e121c1c7da88430cb63e4c0e08a61057a1e4a0d7cbb90b5e0fac02984e314c2176c50d810f0df61c1c422884310923b6c32d8f6f037e07041eb8235057a0afc264856b200a296423684690c96289c2cc8055015a427c24c8a2300de00a43b083b7076a150428b8827018225b4380413987a217fc0f682f7027210741fb85d909d60fdc42482e716660544035413987a217fc0f682f7003604e45bb8045035e409432d88430816176c275d00710ba2fca0d7cbe70e121c1c5ff860709ce17dc78d85a90db20f9c82a413985ee006c2d7840302721ec40d78edb108a18043be85931e6e2e4a0d7c2f70272100c2d784eb05ce21243be81ae89d7008c17b813909d606ba3d8c4030b5e175c300884510863b6c32d9025035f25fc5c74139880616bc011870b0e121c142e687b10bae1804422884310923b6c32d82e720460ed481284a708561ad40d781a9055e18fc5688b87029604e40348a7900823ebc55447b18b9a100c2d7870b0a621c241a285270a3e1c143ec85a71d12174c300884510923b6c17390230f62207e25382af0d691f6620185af00462dec3be884905ce13aa3d8cb9315e201140a587968c0f1c2c29883450a4e147c5ff8e8917cd165e0a88b3287a30bdc2ff81ed0b2e181c1e887d90f6216ac2d6885d189d1ec600e81571d450f463d884bb07a11f6617b85ff03da181c40f81570fb1207e2db87050b5616b454a8c4f043e114c59447d985ee17fc0f685970c0e1ec43ec83f710961df23ecc5b70fb2007453c821f10ae1ac45c7886910863dbc79c8b930be22e2c236846115522dfc2268bbc8fb3055c3ec8ea3044216b43588b8e8f631ec4568801f10ba1f623d8c15707ee16dc2e987070f62207c1fb801f15c2402457885f108c22baa3d8c15707ee16dc2e9803b104a007c3d8821f089a40247d78af1154217c42368aea904b0fdc383881f9d463a942d58649046a02d442e8c4a87a30fdc02383d30b6e174c2e7803b0bfe1c2438283d121761ad420d828b03520abc226844b0f62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6623eccd891b8a090c68d47d386c20c5a3dbcd8716a91ec6066817e8e871d0c79440d786b2035a3d6c74d0c1d1eae13887008f530c3c1388f908f2705a41ac86ff86fe1bfa3c8c62514ad1e1662c820f17851d861a187608d7b0df435e4761800208aa3afd18f23190e463db83908e631d346ae470186c60e8a37dc30922ed1b061c2874722111a5639f84a88cd73e7441b465fa1ca0dc454744d588fa107c26a46578d5e29b2325c47d21c518460c88a1e8c0f0dc40c745fd94e2188443b8811087517c61b582b48b9b0c4c561438987122cfa2e4c569215d170e1868f908b6f154c2c4459987ea102c2008e208b2f0fa41f98cc48b2b0ffc667409f889e088c04f459388c23712275c8710ff9139e1338f1c89cb1a340668ad689c701f457790c8800f16d400344e18b36473a105c5b9005e3e3c105446980821024033442d808610b221bc04700423dfa216c021028201a220ec35b0c4614f438943b9886222ba014c5b300510ede1db8d4b09a236b21dbc4cf099a3552197c4631a350be62da82f885ef00bc1db42dd86023c92157c5870ea50aae02290f0836741347fe405197d619cc5f74029805201420d8c047003e052c03441ad8e161c1c125865682732ffc0398437153103460d68a5080373f0c4644001800203441f38ffb01a2006c00081d71492102c60540d18002075c00d81391816074c5d180d109c104e600081af0b9217ec0e981d702722eac5d8870b0e0e198432a8bb4827300040eb81d5027206bc2e485cd036217ec0d9421f8cde309a0d9c70b0e0e06cc33786690caa312a0d9c02317a230fc0ab8aed1ff906c60d8801b0002074c0eb8be717de2e7c0d785c90cde2fca0d8c01b0002074c0eb870b0e12173c7c381af1826302c3348ba2835f1c2c384903c8037006c09cc00103ae29440e98a3d0e161c1c3348cf714b1006e1fa800103ae006c0ea8bd10272202c3bc91008273006c00081d7035e16dc2fc8138835f0f4c023801b0002075c5f78023035e1dbc7b787711db625fc79c8c3f18861b6c62341af8002075c23440d18e161c1c67b401b8002074c38587090bb20fdc00d85cf1f0e03443858705200e06bc0d88669185600f462541b18e161c145d8803d174d06be33986671769034606883f710cd0346000801b0e161c242e78f8703aa074c5cd866917b1006e20e801a817b0abc228401b80362fec2e6800103a62e7c384866f17e619a460a8bf6815b1c2438385f905ba1b6200dc3f70bb200040ea801b20822124173806b0b2e2f1a00dc3f7008e008c89b9078800300040ef801b015a2dc451c80bd16ee034420e8b7a81a31c2c29883450a4e147c0688b931d1217242ca40d1880616bc01187090e0a175c8e58777108a2b4476d82a9027a3ff42538f0d171d02f6056800103be2dc400d80bd16f616dc2f98790817b02b400081df16e2006c27280ad0002006c51c83f70b6e174c05e801d003e29e4568844d04262e3c43488431ede0b5479c904909922e4c57d82d7211d02f605680010036077c5b88a390b6e28fc5c985f10f2102b605e80ad1086196c00081df147a034452480531ffe29640d982f481a302f400d80ad1086196c2ed870b0e1203440d785f309ce16dc2d38235148a17340df8efd095629720d7c0bd14b200040ef8a3d0cd2006a068c0bd0002077c00d831307ce0d0c19883ff080a291452685cf22562c6442b40ad817a02b452285cf0002077c51e801b0bb61c2c38280d1200e2954339863708962932068c0bd015a291400081df147a006c1f386730cde29345c28a54815b00040ef80bd147a006c2ed85af1772180452483e70cd202b452c40bd8036000406887b51db606c40d7801b03620cbc00d80d10cb6210c73580bc8363006c05e83f701a2196c42187bb05ce00040ef81b1043e41e45dd421f8002006c06887bb05ce196c42180bd07ee06c402291410cde21a454a821f08a2313a0d8c5cf0e121c1415586b509761ba41dc40bd81a2196c42187bb05ce1ed476d801b0002077c05e81b105ed0ee622f8af4836306c42db40bd817a0bde0d7832f085906be38487050556173435a84a70dd2300c09ec5af0806408a05ec477017a06bc09e40bd817a06be17b86e9035d02f62ed84e3017a0ee42068ba289c72cb45c243b9817a10343378c0e817b173c1a183310a3e14b485d911f098208bc05e41b1836219cc39841b1974e301c2f987d281a3006c20580d0835f1eb40868c1e827b16ac2d68c4f185e303460b40d180360004068813d0dd2300c01181ae827b006c06881b10772011400081df0036034409e884905ce45044218fff1f920cdc11a8bf715622a0403a84e31fde2c1402a84e7213e2f9a273c70b0e0e1e12271cbf70e161c1c2f58bfe8773006c06881b110920b9c011910683630cbc3be413d8bb601145cf80230b5e06bc5dd86010b5e21144248edb05ce408c4b68797094e2b540998037055204240618aff027a2caa0d7c5af0e121c1415585cd0d6a129c1db8ecd0ef9034600d800103c6077c3858531068a149c28f85cf035e06c40688e89177e28cc5dd86e9178503460d885b7066e08d45d1907917761b7c06842f78b9e1c2438282ab0d6a12ec22f8ad483632124173806b02a62caa0d7c04500363ffc0d781b10771087e2e7870b0e0a0aac0d48c4f152a114c31f41b1843e) (ReplayFast.packedGroup 6 0x19761318f708c7f1d1411246398ae21d2c2c445f986321eaa2f5c31502bd17762b98749070a1ce22e9c79d1d0631522e2c4c117c212f2279c55f21ca21f41f88f6289af1e747418b5f1d521c42112c55321bd070601080450cba070210ec21d044a0d1a24cc5730169117638f851908ce1ce222cc5af008a348c3cb443380460ff402291c88113084404443fb80ea00c41c943f186de29fc6298edd072318ac2d342f78d9e1ca2174c4330c261a8431f42df9f923e0c10242c79eb612cc35a42b98d9e3cb2158c5711bd10abe7a3857a80ef185403b842884d70fc4035424387fa2e2211fc5db008a16c4010823f0382090c03482ef21561df2121c5b1201908fe2ed85b109b5087e1118fae841f0f842d08428839701143e58150834f15d4366873482b30084870408580022c9a017c8c1010a00bc20583f31ff62922017c0850bfe00bc0e541418896116206fc56910de21e474088190e56199c2bf40cf85da30a2025c5c10095021604287090e16033a068c70b0e0a16f431b40cf8c0a3dca042c001005e02140f588c114a2033c068826b035e2f445878141008600045b080210b96022c61f40cf94a2033c78d81af118210045f785cb0de9033e0008b6114a200845e88c0b008e0344067813300d21dc43b78f031ede442c61f86db202a310a067c0d114a2033c0008b6117a20cc419f80df22460acc61f82990932254206fc00116c22f44198833f05620ae457240cf8722230203fc8290d864502017c085019e00bc528800116c21c14383802101be2eac1d087530dd21b8c2bc8b39187e310c0a985b902b2302c0868c3b0bba07645c1804500c61dc43b78f030cb6068c03f81be82b3011c1fa902881bf037c3718c431ff6302c0008b61004228fa0a8c045229d037e13080de807b102c460402f805e2304205870b0e0a0fcc1ff8a49148a043452c866114aa171c01e407f846a3c62017c085019e00bc03f80df800207a2017c02f019e037c0d68bab174e1c243858f870cda2ec42e38b9f07f6230206fc02f019e037c3bf8baa81bf021403fc5270a3e1c1438383a1055d00be067802f00fe037c6118671186d037e03f8673043d01fe130807f0e161c142e3863880ff00041a183310452200c3b0402f819e00bc5f78c2300a30fe4460402f80a202143398beb000209243858705149a100c01782030c7a2fa42158c2f13d63b6c4228a330dc630c2017c40300020924017870b0e0a01fc797842b0f5e18dc3ff85c512fe30ba028c0cf00a2033c04280df0cde19c461140df984e30dc1fd86e9186e000438587090ba2313c06f85d30b4d037e0008b65005e06ca067c6ed010b021460f88c107ea29a2042c0cf18de149c19c833f0a5a037c6018085164613b42688863172e0ba41668a05080229a2042c0df019e31bc0429115188d02160008b6d180616ec01780850e121c142eb83ff03661ddc7ab8c6b15ea211415680c302b23b6c11f82f70062129c779845c81bf037c2f68c4702a2033c06f85fb0bda2e5c1078a6881bf033c63780df188e00045b685b1034e472c4228f03010a29a40108f2f041e2e5c0d781d90b8e1e12107c00116da31bc62385b12396008442482e7008a01a40a98b4c834f037c6238151881629a206fc70b0e12219a067c8c1019e311c2fb870b0e12169c53485c10802300a067ca691e362c8c0a1800116da0084205804300d20b9c42485b10efa3fec5cb408580022db45f18a69019e069c06f8c470b62083c0a88c1f1e362c8c2058043085a02141738b9710923eac30081ef0baa092c6324151800205445b6420f80022db406f8c470b62069c0678be314d231bc2eb820f1ff6307c1fb83bf1f8e04cc0a0814b10862c8c57a8f6f01862d6c16a420f81be072e00081ea81bf037c37980df18de29a45f1815700022db4010870b0e1216fc2d3804b0bde307c8d18b96834f090c0e5820f183e218c19c833f034e3c6c37b42438396083c60f81af17c600045b68a69004216fc2e08c6b1806442c3d787ff12fd083e0e58be300022db438583430e120cc419f8243188e17bc2d385bf0b8216f47f181db18d6216c62c8bc304560a6410789e6848700045b68a6917c605461df81511699072e15e8be300022db45348339067e2e5c17082df1e36090a067cbe300022db45348339067e033c15e81cb172e0b7c02e8243983e3d0c40487ba83970724067cbe314d21c2c38485270a5a033c02f805b183e2c8c0a0824318de13cc16384d7140a072c42d83f70b4e1704623424380be307c534800116da1c2c38485f90b4e182c1df8c46819f00fc5f1870b0a620d14293851f172e033c6378243183e01747448b230c161be42e582c3188e28ec6014243819e31bc5cb8be30e161c1c2f388710f760bd481f82351646015456382430bd63192438cbe300022db4534880985ce290a067cbe3172e00fc7c987bb10120b1443880cf183d21c679c8a68819f2e5c1a1833900b22b1c08680cf18c9219e2e085a688bb300c62c800116da0d0c29883310a3e2a74118845d042a27ba09bc35d0106449a09ac1351a92325409b8d2a826b3da463c81351909217e0088fdc896336942588dbe90bb25640c9893c90b31aa48c3484d8bfe19ea1ccc34b05e60e62425c5730e69209e3a68e348f6f029c3db48259a2e36cc2368da8903f15a451b419986fe)) (q (ReplayFast.packedGroup 6 0x36ec05885fb04a6400202ccca300e20f9c02c8d8100a636240128dbb1a6600ac0209147226609ac3b88cf500e63c0c2e38453006a3cbc06982031b920ba4058426b804a08363378dba80e301646c080251b76328c020866f00e6200c67a913300e219a41fb800d1b8a37346d640718b6201c410684c50cde10ac7cf8072847319bc03940599a66016400f8ca280b3016465142118be602c202cc0251b7634cc0a68059042208e46d6421185be36242e7866f08da118c0398dc51b6e184c2fa844b0caa18dc471848e80b30b7c6c48f051ff636b4337846300e6112c6db40259a66016468d82ab1b2200946d68ca3003e446c6c480531b023c3c02e8d55028e078c6cd40258556364402c8d1b1a6610246db8781082633d401280891e0a328c1358d80811308446c4878119ea01c4215844b00e602243c387af03ae3cac6c042118f0233d420985e700a636045c28f0500e610ac10883a88813016419742ab9946016468d8d33003e05340f281e103b6366c0b28d81052e067c6db840708c636b42078896833f362468d80410f0233d403187710ede3c0c32d819f034a3cac101859100e606fc5c687d8834711b46e240599a66068c02a805900ae35546518dad10c236220d1cf0f034636b20e5c1e11b21068e0d18d811946075c6c48d33029a007c0228917048a0fd46aa84c900d21dbc32d82f5204e3d0a0d1cd33034636240ed8d91039636dc3c0910d19ea36b4651826b841a00ac0a6804714a6018c6e487711e0627cc3758d9a839734cc0d18d890396328c203814d112e07740b241cb9a66076c6c8840f194636b40a6826b08c21dc46e28f0304a607740b28d9b112209944f941a380a6364465181a31b5a103c790910d1b6e07946cd84070395068e651802b022636dc3c08cf5029a0fd4022806902b61dbc039909f001e1e520bccca30042015402c8d55122e36b205dc0bb02f1044e6518407022636ec0298d91194607946cd81570042011403487710ede3c0c32d910b1b920aac6999123081e36b484f82f500ea068a155c1131b76014c6c881e51b36328c010804502ae01a43ba87db0ee23c0c14b89f3034a080c2c88ea5046a1f7a0e5cca3004201140ab80690ede3dbc26486971e1e36b20d1c23508c233d46e2815b211201ca089c0a700a62d0c5a38ca30812199c0e5405380a6328a058c6691b89014e0588da70802068c6dd80b11b4e16ec010804500a636b40cd8cf50226346c8868db7140a10cc8eb8dc5085610bc101905100e5068e0588da700a636b433782ab0cd201cc11a8b371b8902c602280531b5a02c46dd81a31ffe3f246e28d1b215a08e620681bb8ce636da0d1c0210f6a196c7818a5722a20be41f3816b99ea200c03940b1804201140298dad081e02c40b58d1b0472451c3b8876f1e06196c17c81bf00e6164440190db19e905ae0298dad215a28146e240b184c206740dd84071b6e02c40f34113847216ec08982f9001601cc101816b0556068c6dd42ab808a100c19b865b14ad068e8288dc5080228120b5c42b089e10cc6db41138f5e0b9c20091468163014c6d684110bda1704780800d0dda12441ee9125079d014e02983f51945014e65180b10bce014c010816b1b6e044c67a819b055616d4502823500e642246e2416b804202c42f3805308c237140a885e90ee21dbc781865b05f206fc03982352001044e01080b10f02369c2dd81130ede1e9c3fc914705f2068c4f58d1b00e6080c2158a4c8227179c029865b037e05ac11a80b31a3502c60298dbb0b62044c651819b0161044e1f98dba816333d42d885e700a62d0c5a38ca30042295c32d8de7066e346c11a8075016201546aa87b3022601a252bc0210ede019a502c1511f062812526cfaf0c7a46640504a3f8cda01ca51ec14d028634cc1fd8d5494771bcc00186f8946b12245c0412d86e2405a008c011001a04b2519c35b04d23de438944d58a8e188426a8712944f3af47c34a1fa19e151250dc5750d9a1cfc1c58738867b0c0419e421d800208722fcc3830bf104de2a481368b2f0fd42cb4a09808a4502503c2ef189923662a688d8940b01147ff44c78616131a3ddc5570f7527f60c88b6e888f153464042f78e8a0bda03bc44700ed1d86198876093f718b453e49f9800228d2103c215040d073e1c381ce8d3f0d5461a433d870e1a7a13fc33d04fd27d61808b0c8337009c0cd470f862a1c3a4f7cec90d4e3d2422984bc900f1cfc403409981e602624f3c6a706e203cc7a48a6b0986200c303425d870a1d1c12e47b7893e12fa22dc70508b5131601384c5034508ee3db8b551a3208ec68849e385da09e4765496d8d523ac24a8c34f159d0bf617e8ab49223312418f40d984f20362478c53d0e7923662b885848c0f157c30348af86b609ea43fc14902a6055463c4873860a049a438c319157517f60a48153027e31d210dc87710f61f1c3b6821b06460e5a1d7c3af0bf9219e2a78e6090c713346d7485b890245ca414c54d10710a8634682a090470c2455b480989121612263c125098d1f2e3a58e6e8f771a9c74347ab86aa06445bc47858aea363a3bfc4890b191dde14b8f59029e208a239c47d08e51cd635990d0846f08dc46c862111bd1ca623d88c28d87165c66046a18cae3c1458542b584fa0bfc15a46358c6a29da338c37704c61efa0ffc1ff1f49) (ReplayFast.packedGroup 6 0xa66e485bf0406001c6d389eb085605ec7b7865b003e36242dd8b43168e346c03f806d00e600a4104861f19ea30147808dad0bce0bd434b883f048212543f486808113125c060851680ff36246e287d921fd014e0038da713d610ac00f8d8900a63644022802300fe090c67a80730062414410f8dc521ea346a038c01f1b12001c6d380470046291a023c0070802369a00fc0071b4e328c20080891a66001c6d381d71b0216ec651802303ba366c0ed8d91003e36b4023819b19ea02c43b88edb1e0627ac17c800b00e210ac03982031b6e41442c940b1800e369c0119147085a05aa038c0071b4e075c6c085bb03b63644651801f1b5a011c0cd8cf500460be400580730406113c8288a4d00e1007e0038da71946008c0ee8d9b03ae360405887711e06442c00f40b1811234cc0038da71946008c0ee8d9b03b636440eb8d81228e10b468d8d55221a0fec6db83b919e902260038da71946008c0ee8d9b03ae36040a587630f5e0b9c1028d1b011236b48868db707fa0612044c3ed036101a60348d9a80e3068c68d40698dda372a00fcdc90dce372a003cca3000e36ec0388d55003e36b402e8f0e803f007c0038dbb00d236040f18d9b00e235540eb8d890186055c1fa80891a3601541fd8cf5003a01ac122876f0992196c8d7408980d236040038dbb03ae36241fa81e31b36055c0e5905d1bcd01c60038dbb00d236040f18d9b00e236b44f081d71b1101c600f80071b7601a46c081e3021e058c6cd81570b8200e42078f0f223643bc89183cf002a36246e484a703ea0a2c42b8e77020501a60038dbb00e236b4207911b1b1244546aa814300d205e477f4069803e001c6dd80711b5a446c6c480531b22103c8918dc9004201a46db819f03ca0a646cd4069803e001c6dd80711b5a446c6c480531b22011420791231b92008420380690ee23c0c88581e51b3501c60038dbb07ea011c058802101a636240388d55028601a43b8876f1e063dbc82485df1b8a044c68d84631b6e02240ed8d908227076c1298d9121120be4039407181a6362400f80071b7602c421580210072030c0ee805b1b360064521807100de1dc46e487832246104c6db832f03b60fec6c8911d19e9034e00f80071b760fd401c80d31b6e1e043ca8cf500e616d410a843681a7008406940b18042007c0038dbb0b8200e487783cd1b5a104c6db80b11b12034e48b8d5508c6346c02a81128163007c0038dbb007243bc6d682131b9201c40ee8d9a80e316e40108a4305323fb2003c01f000e0f9c0a88d8900e236b42ec80b1042637240ac8d81077e21a40ab81431086366c6aa8f6f00b60b4c8d08f7c8163056c6db81511b12034c058415b800e0f9c00f844d089633d403981591b02056c0998143042235520acc15102b236220a8c007041a0eec0a8876f0cb60cdc11a81bb003e00e410e8d810552077c42b8d911cee3f24085881b1e62346a10ec1510ede196c19b82350ee23c0c0dd805300423cbc6c882031b960e8413a420d82a20b9c424800707ce007c1098dc90b5a1df20a8c00707ce08340a88d808423030c01c83bb089a11246e780a4841b001c1f38a0919ea007c0dd82a908a201cc0ef866f1b2106ee00383e71b3608fc6c081bb07ce44020ddc5db000e0f9c00f876f05ce196c4249075208235546e480c304261ac473b877282d735541fd8d1a82b3034c6c880711b5a011c2ec800707ce007c5a28b490b9e07546cd86691b8a056467a801d0cde019c03982e7182a21248208dc904261ac43438685088a08743998251016905666d685d9000e0f9c2ff801f02ae106c035844d05ce084c42490411b91034e0388dad0bb2001c1f380d31b3607546c0816b1aaa050c8248f7702b105ae474801e81a7055c1df81d31b0101c6003840d1b6e01c401240b18ce63642038c007081a36dc3398d9115ce28fa003c00705d617fc00f91230de9001e00f91231b9216b46cd80071b0242ec25381df03aa36446518d8908161df43348843108e21246e2865b1df20b9c7e48a091a3633d485683fb147a0edc28440079b3602c46c48ca3004207646c88071003e23a46aa8043028644cc003816a816301c400f91231b9216b45a18b470bb6328c01080450efa3784422884310923c0c32d82e71e5e06940df806905260a741bd81f102860b3a038c40b194500963338dc4803f007c6c880711b3602c40128dbb003e36440388d9b017e328c2058d330b62034c8458d8881a7007c6c8807103b2366a05fc5db03b23622038c0711b5a00946dd8ca30816007c6c88d33017e360411f8f0b0eee36242ea82bd1b8a092c76f40bf804a36ec65180711b5a102c00f8d911a66074c6c485db08be0b9c4249041200e37240398221181a36dc3338dcb1b8a1c5c76340719a66328c0128dbb0816007c6c883d30bb201c46cd816503623c2c3b78d810cb63dbc16a84c9076e074c6c490131e8501c60128dbb1a66328c00f8d9100e202c60ef8d8080e305341df40599ff6362200fc0591a36009400f8dad1b7601c410880b080e306ec6dd401f994600946dd81bb00e234cc00f8025017e36ea038c0251b7601c46c086691b8a173c2d685ab1b9201cc22586130c6e1c5c6e540b1881a0aea038c0591a36009410680731946014c6c48dbb00e236b41fb8047226619a467a8dc500ea1862038c0531b12))) (q (q (ReplayFast.packedGroup 6 0x21bc7408433983223321d9c50113650b9600c80e10dc610da111c11f0031061e0c3822311ce2d42111c8b9117639dc46183b304ba233411182e51195061e1d9818708660ecc46b825d088a0ec646288b9117623341d888ca81f703ec21944458e9a3b1221bd17100310ece7b383b908660db47b3818b1cee10dc2ba83b3117e231446188b91176232c133848505263b9c32186d711790ece1dc83b2886f3d9c1dc836d031639dc82388bf118a230c46688b911760d2c13384850d06427430e88cb21ca04b48b38ec90a021b6c071808d1182038400c443381e23e8c8a9808d0032048c2f543b3a2ce3b24071808d0032048c119c6cd046613ba172c35705ca207a03dc08d00f6147405d40d985de036200fc3b303e604b42cf801e84471d342af8ed52122088c2c7443180ee15da217c015001a0422204c55f081110b623387368857024c00c44178abe03c435483151f023fdc3034409882e0e2c1b8816f0e0a2e9439f840910fa439434d86a509c22a0c55384b707660a2400b860688130dc439f887d18ce0eac34d8408882f1cfc62983f114fe102654186cb0e6d0ff629d82aa872318c41c843fb86121aa452f43f786be45621f6c54f0b0212240ed43d18c3a2bda1dcc36d1e110ed67e5886a8763207c1d4cebb13c90e8613785c2872714f42bf881d0f89061e0778093030d0dee2b78af8866f050c6ab432fa25a3d047a642f98c9a1c9c2f1846e80d30d6c03442e986ae09ea0cdc19b0e210b9e3a387dc85bf0e143a3913485b70bcc16cc37904810b5631187c2859f1a443ab42c186f2099c73d8a36857f0de484142bd8952379475840df869a3f9a054c0a901be19da15dc26706ee3d2a0a5c35d02964084332900a8557120c322900a8553188c1ad8483175d0a7e0fb826d0c690a763358834852b1d446ae429386a2099c74942858b960f22135c6af179d09461428c2c848b1b4487342438c621c8a120c7ed022508fe75689e28473120c82242338e7e069c87285f306e21cfc0d383ab0c2613ca112c1231d920256047809500310886179821f8c4628ca10ec47f0afd08462af849b0d6603fc260415986020562106c749044908263a885b6840b0b346ec41f58b161d048b241e58ae23fe20efcee900320f1c25f41db805e14d20e9c74b0951072e1ee83df0b3600341e641c1879a111a0dfc3cb0792003486941bb88fa11ba0d9ca711d3a21ba0d1c26706a211f40d141b18c8a2be20d1c6491d25067e13e82ff1459051e1dd81470d1a2ab4295861d09c63d420cdc68d0e26187455641858a9e20220bdc54f1ddd05e6321895482d71d242c4416786be3e320adc2cd0381056613e85f082a311047e28f1e82970d745d741478aaa2b5c74880cd10f22d3c7f8413d84da0c9a08bc44b1f35044e1a6908481a715a44ea40c1869a408205fceb10ea502f600c81030212023478a40bb86da0632058c745109502a642788511d023a0c2874089853e2c540d2404f809e407a03fc4af005602ea034c62300d101c62418f4a80df0dc44034069890614f4742405981062b4c3fe4053a31a1d7c72a840319b5011e1ad87c50c4e35e2016c6231d0900a62ac8eeb1d0d00962ad872280170b6c16c8346800f002c6dd80071b4e0ffc0128d91000e369c6518023001636ec01685db0baa02fc6c48dc51b362b9c0ab81d300e636048078d1b00821e5c0148770805b001c6d3800b1b7616bc26d800b1b76328c0128d91005a346c023806b02ae366c0ec8d8921620cda023c0071b4e002c5ee8dba805b002c6dd80071b4e328c01181b31b9216bc016813d094e4034651800b1b76001c6d380410f3234cc8a4879719ea04cc0ab81430062366c1198d54805b002c6dd80071b4e16bc7674025801636ec3348dc50472002c0038025083200b46c485f500be0f946d38ca3004636ec3098b3702ce094c12885751a361ce48a387711db625fc7718dc908563eb2016c0071b4e002c6dd85af0efa328c0038da7001636ec02288431092196c1738fc90f2e282468d8a3d19e9009601680471b5a001c6d38ca30046002c6dd884905ce014c0128db680a7002c6dd80071b4e328c01188451db642a47714047800e369c65180230016105c6dd402588d2346c8568024805b001c6d3800b1b7616bc7e386011b5a002c6dd85db00b100a67818f2f1db61894771401f8b4a18ea005cca300d2007c6c480071b4e008c02383d1003e36240038da70046002c03788008017002c6c0801f1b1201140038da7004600a46d680711aaa0174780897f1b6e372401685910b6606fc0298072805b001c6d383b5005a10bc2188d3300e602f467a4071805236b40058d81003e362402280071b4e008c161903f10aa06f42f083b5046a37148448073085e36dc0f0910d1b22051c68d4029803e36240038da7004600a4405806f8ef2291a014c01f1b123d0c15f82f5046a20ec0058d810d2e00a403990890c923712014c045000e369c01185b3022e0ed40148771148d014e11a801f1b1207848448b531b2100a62b58d55000e369c5a18b47076200b46998089006e1d6403780a90726346a005c01f1b1201140038da700462d0c5a385bb008e25f469980710ee21dbc76d8f030cb63dbc4f5817b00160694885854104060a3414a80531b6e00a48868dad05ea3d0c34b81f1058212542b5841f1a69) (ReplayFast.packedGroup 6 0x124405a88b91b66345c11e8d8c8497002c13983611b8202cc125422b9e0a1f9c115424b846a002c1398361003615e4247848304963b7c1d18385016a2092125c4830af2123c00582730036345c6c689f11b09056e2f2815a81c307dc68981f7105e0714541828701c109267d0842a846b0c64005422f8e1213143b041fb82ca084c20c41d1a22a13a202bc05703d904be0978c77029e32520dbcd9702ae326a0cfc6150c6d060637084188203146c19d8def09d103be24d846081db3b7c37085ef03a213ba06ac27901aa391a05fc40b07fe330a005c00b117d025e242819880f7155c39a400b801601ec124868b003607dc04b80ef017e09ac076862d0c66091425086f7062a2d42076c26b06ce08bc076809116a23e8c18a843681df002c03d809704921a2c00d80bf01de18b431984a1048a1bdc37783150d5e2d42077c01b07ce1a2c5a681f7046a13246e180ed01de403c126824b15be362c07083db1b5e1a5c40587bd05e903be6e389fb094219846de40ed86ce3aaa04bc58b00f7025c03d8249003615e43a9868b12da1aa4235848f09062d4418a8add01da18ac38c8631048a1bd407784f281db15e43a986a920fa3e0407686b7098e2332076c5190a3636d437a84e921de368425588c4812f1c1c005824907162b7c2ba807b0d162554366873f1506025c13e83011555025e356801b000e15e404b8315155e1bd409180ed092217042de851b14e5025e35681b70036001c0fb836701da18cc1188e7f012e093c070838910ca2ba437683bd0c3503b62b381b720fa15e424784830afe20dc41e879d1d061db4076861d1d36232a076c1f706ce08c473f807d04c2092c0c0831f1b0a0b1445540bf8af2120c658400b833e092400d8579001603b44b6875316962d344b68753062a02fc818838c817f06a418a868b06ce040436880bf098a07ec1188091012e088c0b14101862a1bcc37b86ad0c0a2a4c153816481db067c124888d0a0e23041358b508017067c124800b1f460c540599171062a038407a81648017092436685750e0e067c1b38b5109361abc3c2838920ce0404076800a833f006c2bb857904920a4c0cf85170d4213ca0cfc19f07f61d4a28bc249052615e424783150352183428b841a85272d44124846b090622e446188cb0c920a4a2c5c01b0aef15e424784831b7102fe18a80bf048a1ab430586f88713126c274805d1ff1002e7ca80191de205cc005838888d71a2c4198c0108d6155c1c880ef0da20c4c79244e586f20dd44d8448b8ab61a8a124c07b0036092483e857711de22b450f890f073e20dc3ce906f019a2fd448688ef019a243c2b383550f7609ec489447f979e13945fa424980f6006c2bc907d0aee242c47788ad08fe159c2bf88370f3a1514487906f019a3a0c1aa846b12261a7c38885d30d1a1554261848b1e0a09222bbc48300f6006c45d88a320fa159c2bf8837107a1e743b68e750682033c066888d117a0c2c545446b8936155c1b786a70f763d24758846a8a1314fc29c8964824713b427481231b99131e2b488868487090c496446993aa140c4a642899caa198472c4243916a23ec61e893284230d441a788b2839305c45d040bf8d9a1b6c05f40fb86de1a9412140ef86de180c37383910e4503862348091003102f634788b11136035447a407b86da084405e807b0ab203f4079818f011a088c3c240bb86da006421580ef031d01ee05e821100f6049426381c9017501ee05e80fb017a084436685750e0e0db40b784f301c202ec284811f085639dc1dc8f95044601ec059838b1e6a1944144824f0c6e3ad205ec211017a2d42144c59b0b3e16741448f5c8a57015477840bd8f0a1b342ba849b09d201742ac8b9901fa0db428e80eb017914761b6839c87670ecc4db45179dbe07aa05dc6cd0aea0cec27684a301751426091811f0a2d138e0f59145083108464668e7709c622fc28482110ad2006c3538ae3055614ec4798899069619141798af88a2f10ac764450f9fca0aaa284c8bf1cee3f9400d82aa89c7138c4664501a0ca3fec26344f39182140446244e39cee006c45f88cb0ad20d4413d88c289b7243c48989e511dd02ee21580ba8677146c86a42a586760a92262c6330c5a169a234c46900310e661bc8398845307dc1368228895b1bbc15686f68953336c0a18d728943180c30485a6892f359c0a18cbe892b1284276446d841e14d2234cf951fb106ae0fb826d06da06aa233c1f704da3abc1888b6708cd0c46188826d03524602067c34b019d088e091822288570234215445b8506116a233c08d003111861b6851b094602ec1ce80930211117e5088a0f13ca27fa229c50313a50ec628189b6830f1a444e3401b8af2061c3eb825d0af2061c3eb801b0762113c46543b1919a15e40c387d70036228c18d8eb71172207c4408e830f3a1c341ae8e91219229c4346861d1186114c1d882730a65114e2bc81870fae228c83e849b20ce03340c1807d04e642ca227c74d166110e624d85550cb1061e21c81870bf23d9a21cc1870fa60ee41b6818b117e231421c88cb0abe459c76480e3011a006422782e501c21b441f8444f8a02230221cc0fb11760d2c73b88c3090a0db40c588c51fca061c0fb816f0c421a444f2887510ee1f44408844f0e0e0e2c4aa83470c8609dc749841f072a10e42568eca889f)) (q (ReplayFast.packedGroup 6 0x185432e86731296253449a80970332251c23b8487028e251233bced30cb919ce29e853f127518b627e807a84f710744c6405980f622e402c84fd128618542b2893505c6252c32e834f09ce0aec13d87ef09f611dc4a38e830336251202cc8b900f6016430a89430ba624d230ac8e70cb9016602c896d0a2d016603d88b900b213f44a1893d0c5a252a02cc07b11720164339856509fa24d44a68615128519ce03d88e709fa197627a894880b30dac45c8ba517661aa439f85170e3a18744a38943127a016449a40d7936e035c4af407b918e01ec45c865d001609742429047116e1e44466465d80f6197445c466b8cfa107232ec8c3085a18d600588cb00d222da059c9df0166270a319c0cd051d09ae01b894d077a140c13589d48c5f22dc76b807d0769064e4a5819312d112e6154894a87f70aa41cf83fb13a50ed60f88265076a1072234c93d0873140c4c642e38a7a14fc4b4407b918e22e445f82e300f50f6e1ed89cc80f701ec24182670af2002c13a848f0c7a08dc704407b890600dc18a82670af21aa403d84b91fca159c21c87d704ce0ddc0cc863512d510e601b83150d5212e405a8579082e09d424784830c92382a171c65d05c610e43178669058e11a2317c26706ee0dac354896d176600942b3861d0c6627544c984830c5d0e8e4ac841d12d10b8e1d1866b0ace0b8c241819905760d444ef42e38a7e19a447382e28cd70b745a84469989211a2334c53d0a72274a234c24b09ce26421d1c36b0d522ecc012861d0c6611a42e983a28ccb3f8c37a465d9ece428c7c542dd8aea1b343c2826b09360a3c1c484e91de23bfc16e44b98e7e12e2171c2e312d1034e4b289d501a6185232cc6050de90a063578315159a0a045438b990f4a0da432b88071802279c40184e10c1a416a327c3590f620a3a326c42d0a2d15860c9895a8a5f2884327841f08f6220444287e10ed21932196c32d22090f4629790c900fa0f4213fc56104fd1956243816c8c9b132c23744c78d721214263464b8a720aaa31ac1952071085e1a68263042d174e1a781950ba518ce1bb82670fed07e60fc8fd88ba714fc2e9463184ea27b46c945d38ace174a317c34d0a723d2a316c41d1d32092a2e9c48305750fe618a86af0e1e395c37c86f305023092160c34d05810b8e29e8c4909cd0a3e3578bc4851b059435886f883bf15540ef4219823a0b8a0bec1f10c461bf410c828d040e05f210cc6fd0f820a3c5eb8218817f0fe405f85d287f30fe420284071989189e64f814d1a61187e692814318ed186e66b83f31999186601c83cc82530174094446588ca2b2435a4615869e0b02008c0111f99032e14180e70195184e185903082fb09940be460989361712216c55b084d0eae3598bce855f1b4c15741ff87161cfc633842d07560cac3048a8303fe169a304c73f0d363cea216c5a10ca610b2245c62f091518060f8824b0fe230422fac191064500ce1b8855f220600ca2f8c7cf0fde08ea199c3790fe90a4e32382671c1d094639f825081eb0a4c354831506662872072c0e501ea0062128cb9d0d9e12dc18585230a32194c32882510b4e1a94378871a841315c410445ef819a315a0dac1b5003117ae31387c514ea21da26ac35109a917a6325881110ee43222f3c25d118d178e1c381c306121b4c68344d786ba135a2f0c32d03fa2a8a2efc2ed12711766134888e8ba738a42008cd688b707dc1c3845a8b9f166436145c78e8a45f22e1c6cd016106ce1a881b28b270d9c2c940898b7202222dfc017180a04a22ddc35f1ab916ce13489828b5b00dc4dc429386ce1cfc354860f18a618ac14945ab83fa11622c9c1a90451056635481588b2313f41634111822222f22c7c4fd118d162e1b287308a2f13f4275c037118d11ae8cc8fb322cd118629f82aa884f1d3434c4037806e230a191c62504d20d343df8323084d00de235803704ba3d9a01bc48308d6002c01b85791436123c230446b806e11ac7b385f91f8511ae242846b119912463a690fc88d7002c01b853b0ad215fc41e876d106e3a0c3ce8fbd116e3db423588bf06f24252235c3710e9a43da230c63d046e36c222ec1c303d511661c38f8c886f13ac46540839146020c45b4037806e097421b40698c9201a221bc8c3117223342b4800b116e12143c844278ffa020c3cf43fb902e035a1edc9df0f8a264a1dec94d0a0e27121d1c8e712d50e6628189d4871b22d404188e0866b19144ce412f90fe04ba124c36d049103561aa80d4854b0d9c1524301863a0592154c5670551089608f822482cf0e040b342fd877628d217ac19707310b7e18a8858858f002c46342518d920942162c35f05bd04f60fb813c855f0e1c17e42a78b960b1a149c73f08b9081e37e820684370d3410d42878a9a0aba11ec2f1047900de0058036849b1cfc0d3424b86ee098c1cd423d869e30a211dc34d0cb901a61328068846b1a2c35685a68403109c10040378af2123c13a8f6713da120c6c64033837200dc01986068237100c22c401b8dc613b2005c00b0236006a076c6450d79025e29d80968167121c0cc401b80163e9c059800b04e60d846e0824b047a002c00d8edf04e60d8418c80ed0746106c20c8335089a27a200dc00b04e60d8400d823b070a08d41d1423b816a08ec45c423d846a002c139836100360e8c1c285790906) (q (ReplayFast.packedGroup 6 0x474012834d117609a410d827511720ddc0f880f1119614f420e8623076a21dc843807d0f8e05f48bd8c11175a0a648c28bb681e3086c45c8275004a22ec08e91671d9200cc06680e300fa0254078917f1179086e12588cb083a188c29e8269023a120c8b9802d119a190c13180f322f601f410d82eb02c9098e46284f512aa231a125c11d1d92459c0718095004a00cc1348483038a07fc18e88cd03d63064322884c84770ea460c41618c920cd208ec8bf114604740b04239886e230a0b0c1950475047645b88a3032a14fc11c8379114606540b088cc81970474065423b8a7e159c39491951f79058615485d3119607fc45c4121861604840b0419d82e606720e6c6cf039908e61348c49073508d64cf84fb134908664fb85b2839b0c2c0e683870432006210bc8d50552244a0cec5550a6a10940ef418f871a249a0c0c60d03d63b7c20c41679e6e06020accd71099e38f207cc0f7078e130a04dc34b013503c60f8826306960bb42f8823b13c61fbc3468ed9160604b2069c269122102de3ce823881671cb473c80ce81370bb4199404785da0dd40894025804a011c7b380b311ce02dc12590a322a6301400b80f1062a056411a809a816f02cc012857d214645a402385790ea618f424782371cb102ce0238f8b004902a645a81951229011e02387a90c2900b61ad802c808f0b1482388b7008e10744378e810f52014e45c8a371199011e18685791196209c74786a90e9a10b485b8ef703c24514460849300a500960a580470a6e009405b80b2804b011c29c853f0a6e009403d85651172052c05480b39f0a428c17140a9884e02a405980f10c0e0b7c140807d033a063c4db40b392be0b044b540a992b20a044c64047804a01ec45c88b702ce02a427a80b3004a01ec27d80a902ce22e445b81f10aca052c07c86af161640dc0ce89f7008e0ddc1a68f4b0c02063c23b861d00fa10d479390831395011e4de89b3008e29ac4da40b393a626dc1bb9082815302a40b388b702960c54012807b11720dac4038ba509ea13ec10b89648153009403d88b9116e059c06984fb02960c542bc89f70ea602a435786f31dee1adc4d982650165034e012807b09ea052c8b48167116e0c542b288b913ee034c5858c010f12067430e82770c0226fc3c9895e81a7034c4db42659fea2712054c4f513aa274c13d82650c46191c1bf835b0151059e162835f004a22e445b807b0aca052c0b3828f11ae1c3c46588a304ee0d6c46681690dfd0a3e012824b81da01ea0b3c14b062a009403d84c902cd085e35485970e7e2ecc37c860d141619c450c4167884e148428c842d0e9a1eb435487050de61be430590510e86138431d85a50c2e059c36c418f84961fc410b402582963a3c012817f918e03b627a88c4804b052c01280f102b245a40bf88b70cd20c5411a80ed0906173c3f787f31d0620642bf856907b505fe3d488be82b303c41b4816f04fa0e1c19e82b481db03c41b48adb0aba063c047822302c1009601280ed055e264a076c025131a14240bf814b062a05644c284f5131e0afc4c5848501d90096284817f029600944b282dd12be0d3413484f5062a0a3c4b382bf12d6258c2429020804b14240bf828f004a0a744ec814b02b213941ac826900e10a760a58315057e0c8c06f89cc804b052c18a817f053a10b4012891a853b05fc14782dd23220a744da42dd82fe30740a54025885a00941d94159862a0dac38280e502b1009634586a906d6122c0128629048a128437a42bf8d161aa41b5848b004a18a42d382450cb10abe0bf828f8716052c39f83150d5202dc0ff860f0a322c1c39d417f93020a3c4c6899112b20e7c41b835d0f3a3a0c592817e846b0c5434586cd12aa194c3288a83046a2fe437a428f8552232a072c27d16d20874072426b80aa2f9210ec1730b55052e446805989fa0b1c02c40d78a2e252a02cc05901ae13ac2b28517128e252c457893c81af016425c80d711ce052c15484688297035c02c88e708a5035e02c84b901ae159c14780590439035e15780d704d60b74154843881af0abc02c82e301ae052c4af82bf12b1052e2b482af00b20b8c06b83ab10f210744c3848302950eae3b5881916be18cc31642af80b20b8c4b48991055e09ac16e83fa855f016406b89bd05c60aaa06bc059058a12e402c80d713b20874147c28f09fa263a147c16d0caa11dc28184fd139e259c0a389c0843b13f44eb40d780b20b8c135856901ae25644c88503131a1abc2aa8bcf0936135c4c488370439035e2b4805901ae0a3c066848305c615fc0b6883712d21e7481640d785c60fec060c2a912d1016602c869301ae0abc5d28517128e250c49e894d0a76121413480c0855f016434980d70a2e251c4a18935064624f206bcbb3085a035c4a1893d01be253206bc42d1766035c47383b1055e264c325898c855f037c1cc40d78b1e159c245836b0d5200943148059055e10b45d980d70c5a0eac241857f0a0e14fc4b0462d8a120e7a06bc83d0eda035c4c28987047a256206bc83d0eda20dc3ce85cf12be035c29f864e8b9f139484a448b8b36167424545998eb63c4225cc4b91279165e1b588068b2b173c2cc85970b29183e39f860e867b1fec19e461580f622e402c862d0c2a3f0a316cf670a2e19347e188cb1cee18ba02cc8b900f6016431682c50cee) (ReplayFast.packedGroup 6 0x7c22288be82ff001446640b7816e0d0208ac2c7003d03d600285790579039600f80e192320b1a069c6e90b890266002824b058e238204bc005114101ee07682c680f3001446688b9012e230c03c88bb029601ec27a88c509f6195c1dd88c080f3001482388b9119a28dc444876d11023a0c1bf8079058e007c45b888d083a425428188cb117e3b4c4624079800a411c45c88cd146e22047418097118613d44628079119614f41ab819908ee121c0cd88c080f3001445c88cd09ea231404b88c300f213f444640799952007a037c099003d01a6002892705d223ea002c00500de00941b380690af2002c3eb823902fd001603c800480e3241c5428900800b01c4037814b004a002c0fb83670e0e0e2c56f857903520c44233826d1d5e2dd40698b0b1f32045430e807704aa1cbc00280e104fe3a7a069c06f029601c401281f706ce0e2c188826d1d5e04547cc857701c20952048c36705fe0874072827d212e2da40da406f80de22ea038c06f00e201d602c88ba80e301bc13b88b903be007c16380750aca0ddc46582670a7a0d44038407580de077c00f80f5117501be048806900ea04cc0378f970202034c0ff81950a7e13f416382211195065603a810101a604cc037828b09fa231c4aa80f90aaa126c3c28c390b8903e6281896481a70244034807501a614fc27e8611058e27b2069c07501220bcc037806902663e5c27e82c713da18c418f87ef1d061cfc1d1409180d201d4099806f1f2e040404881ff019f13f41638216812301bc034807502663e5c27e82c70c621cfc10b407580de01a42bc87d701221c3403a82c704c901d60488277111a159429e834b00de034c241857f106e20f4741876d0e221c4c067868d0c3a007c27a85650af2087c46288bd01f201d40e640d389ea159410f88c51172228c0ca8477090e051c4604091919601e6034873f0aee1a540ff863080eb024403a807880df09dc03480d3003e3d9c037853d0443223411088b684f7159410f40d381a601a4005836d1cee231c2b28239043e01be069806f119508e60c58f66843f0ba446140d380d205fc005801f1ece08e413b827b01a614f4132850305e6087c4c640d384ca264433482f301a509ee034873f08121a54318427780d222fa12ec26911b508e601b800b003d05b624188d10ace05b447c40698472223403482e7003d01a68768069047309742c740699b0601a20c9c01f111901a63a3838504ca01a41b190e880d3007c42e819300d208e2132c01f0971094e0a5889284a315942b48956847b15647a242398ac224fa10dc51508dd077e30a894083073a0c3ce835d2192060c30e807d2165069e41a89a0832b0d3c0ca853f0575048e3668123034d06760ce81de81cb0bfc07242198bfa187a103c5431fd107e61a5821882e3167c2f14151832208f208ec17108b501660998058812302440fc41018266145a070c25301c1030622481508113146408040538ade0be2015c02b0111011e23b857f106e1e747418046803f007c45b404787a2135a00fc11d040e014c023801f018215944638181919611fc11c40c1919608e40b68477028d007e1038047003e047446b80c080a7014c00f85e709f62302029c0471182081c82386551195011e00f811d004a0c6c023825d0e8e231c71a827109f623047b081650c1a21c415c918309760602023c01f023a3b4c465841d10de3a048238053003e0c6c13880470436007c18b832b0706047476988cb118213ec4638457117a10744378e81222e2332023c01f04e238d408e831b1da6009442b816501ee1ac40dc8b1d0c161bd402388cb0c4615e4460857d09f6231c24d90bd0926394c1ff8e2a847f3a2c00c4207803e3b4c08ec8b7023a2312092c07d076a22e208ec01f023a049412886c11196411c46689e510de3a0451b85f911710496012801f023a14e446588a311760d6c348841d02d2036c43a887909ea1f443b588c703060974466863511720e0c18b832b08ae22f41be82791e2e081c151411d89e6007c01280330e9a0c6c1b28a290e620e0c768860d02ca0a340f5881b1f5500ce3a6831b06ca00cc764910921ca1cc41c18035030103c618d8162808f059c0b1401f917e22dc08e801f01e209447b6887b0eda3bd409280471179047600f80f104a2047477a8ec900fa459c0668325118a0d3409288bd06ea0bb41348625090a044c11f87ef101a12ac21d4251804a22ea11fc23f0431007e08e801f030f03cc18040f181e2230a00fc0f104ca061c12888c7003e11ec2b283931fd5094683489c8830f15f401280f101da04741328fe5134a09444eb818710f61db443b885310223ee44eb8025134a2724392834d0c7a09a43358679043217544d786cf00e61afc4159061108e3d5a128c9c90abe0dc48b3873f1d921c7c06690e500fa1a3423d841f0c3a10f440788130fa21f244f19179135e09444cc421986ea41c200fc0f1023a459c764807d0e7e439430e855f06e21c7c352868d019a1c1c0b780251eca18ec25b8617003e0d1c1c5821909ea268c4d682ed06410996463817f023a03cc07888cd064a062c7a788c311963db4195832900fa21bc2f58e8111721cb42e488bd0d6e0c2c55941878f8a23c40c389a084c70c1c22e424b855224ca10dc60d03dd03c607888b683e3113425f417d8c1a0c7455f40f1917e))))) (q (q (q (ReplayFast.packedGroup 6 0xb8442b8166808f2bf4023405986160e1c0e1860d04be41b427140378e960fc2005c01f1d2e002c45d40259cee1232005c03700160094079801f0c7e3bb47ba8059133a026c4ca830b02c901660798f4d00fa18fc7768357119a22dc2b682d4804b00dc005801f0c7e00944ce823b132d0096005801f0c7e0092023ce8b012900de01b800b117e22e446b820d004b231401288cc806f001400589bb1336235c36089d113ba009658889e48017232c45c800b003e00cc1b882cb071e0092019c01f0c7e2332012c74b21ca3b042db84990525002e45f8025001600dc465400b800a22fc012800b13b6157481780e31dae235c39284c90e9a1c140b7887d21ca10c434284a4804b22fc00f88cb05161d3c46b8024803f0014464400b8066002c36089df003e00de3a791651f51002e002800b006626fc0fa80368067011c02c8033008d009622280248067111401940598d82277a023c005001600dc47189be806f00144dd403391ae0a2c360801f0e9e00960198e0c803f0014498400b942a18fc50b4005801600dc00281971119002e01b8005071e15e402387d6800b001401b80690049001600f802502ea00dc2bc87d7000a1f4c45c4005804a0014466801f0016231c2b2805906ba207c7af8881118613ec4608037004a05d42bc87d7063601647418e910d1a007c00588c70a7e13d44628a6b04e603340c14059804a016401b806982ea3f0a02cc01f00b21f4c012803702ea3e2a02cc0591196113c00f40599226239400f800b118e016448680f51231016601b8005004a05d4054801f0016231c2b2852e804b01640128fc3006d009601285f900d1009602c802500d201bc0808e771dae049445b406f8c2a001449f8193001639dc12888c3012e3d7c1ab889280d301647b3803680b3228c023c01f1dda01ba012c17f1146232c02c804700d2231c005858b0bf200948b380cd1d9201f42b488bb1172223445e88b7103e0bbc13c83530f86220430e87cf054204b2034c04700d239dc012858b1176223450388bc80d304044464059806e3d9c00f8eed01c1011e222801e806f011c3868037004a052c03c83a10af2002c1b380050ea60fe403d404780b200dc012804712da232a023c53f006e052c023806902fe045445e84c7118501a601b814b004a01e41d088be808f01e401b802503ee052c1d08367000a15e4023875316962d3422c405980b2228a023c705023a024201bc04701661c3401b82530b2205b2023c099016601d401b8079003e0454005836104de15940348765046a20dc02381a68133026405b8068816700dc4d380751da6026405b80b2813300dc04c40b78a7e00dc15588ee816701d401b805912f23b4c01b805900ea02cc49b81010a0e13f43538973179e25da059c059006e25c4002897b00ea007c07a83fd12e901d601b89a3006e140c27a811504a501a601b805912b900de05d803700ea01a405980d7187a15a406782c7118e30f429f80b71136223c23f8655112d033e29f84c909fa2274067889a81af227c27e85030a0e0b1c463892b123a060446f40bb806e01d40908059111613f416382a9114902ce01b807500d2035c0808569017501a601b8075016601a40768059000a090c45084fd0a0e231c23f891e80eb00dc03a80db022a13ec00f88cb1182011c03d40db806e232c13d8114808f155429f81150aca011a067c555008f0eec023814680eb007c01b807900d21f4c090853d00b20aac456403780ea00da059c101012d00de01b817f117e0de407280b3058e231c067853f0f56036c3dd80cd01f9033e45f817f006e03941a5856900b2033c0d840e5822a02ce23080b2806f05fc01b80e501f214fc1bc87ab1119036e29f83790f5603ec44d80db01fb17644a840fb8cba0b1a07cc0e500f20e1c02c80f90aae1a9c07d88c70b5a1b5424d81030f7503ee27e889481f30ec444a40e5806e05fc230801f06160dbc07d80e4806f01e41c3805901fa045446380370ab61b5407c849b0f761a9c081cbcf217a171401c880502063fec83540f980b203e402c893481fb016427e888b09ea016400f830b11620dbc07dc5570d4e3d2407d862b0da6127407e412180b225a207ec6f50c0a0e42067c2f30bbd02ce0598059115501a602c806880eb124403c4069800a22d202cc05900ea01a204cc0051351016602c806901fa04842648099019e001403481010242120c02c838f026615e432f83bd1bca2f3a090c17d118d033e03480cf00b203f63f682f4819f01a4002839880b303f402c40cb9da6232a02cc05900d21c34067405980b204844de80cb00d206544638a0713550486090805980b205f446389bd032b0dc424d8069020215744f7417d89fa01a202cc9bd00d204cc02c8a9708d60a0c3aa80788243032c4d589b70906191429c86bc8197032c07ec5f900f103b600289de819700144df40bb85d2251a034c88d02de01e400f81150fa601a405d817f117e0de445d88cb1cee27d429e88bd0d721ca435d40bb80f2007c3e98069082e22ea034c069022a22fc059806f117a007c1b6823d011a03cc2ac80cb024202ea037c0ed022901a607e828b022a1594002893309ea24b4037806881fb0a2c03c801f06da157c14f819503321a9c079823d01fa3d24261808d1f9e11447cf849f02fa02ea0ccc01f00f20a7c287817e832b) (ReplayFast.packedGroup 6 0x1d1417b81b5095a18340dc858502d6048c04441b98d9a1d140da84ad0c1a433424641b5862603220cec5051181047e24d83891ff2047c0ce402d81f600b20d8cfa9003d06a636384948337122400f40118c1a00440cd81a788320424244821283371d440618f3700ba1bdc18d887280231d4437c831b060a0c3c008820901ca04aa008c1070022153430441258ae204920ccc63d010608dc67941978bf6017c2b883e4832b057c45f413587be0b240b18c0881930594097888c816704d40a280b2818f031c064815d82ba059a0c9c153027e323a0c3c157030d062e25081ee817f02fc3814187828a32220c1c0011e0a42ec2208ba88303055c652417f804616bc20191aa82fb0f5446041098836042446041798cfe00aa0b8c05d20d901f603e84d4813b02746ac416d83c242da0b5c51b2181020e04188c282cf03e444641418e961a9c62f8287214e05042c6415f8322228a0a5c3cd05a20f2a0a3c34f0e7a4324346861d0b9a28740668c57054904f60e084470072426209dcce50cc2339a079c0f30512198c3338e62825b053c6ca412596ba1622090c60d0776106207ac54701e904566b1814319750156656868d019a0adc65384af00a904260848407080a0fbc66741098c36102c1fa8e3a820732840a18d528203354c0a28d9881fb055409f8d64818b084c0628fb11fad03ee28d894e81f317f410c814d027631fa07ac6210bd103ce7368e650cda396a058c3dd1a8217cc058408f811e1be2076c57302d503961b1829481c7126c251810881c3188c1ad837504d20bc484340db8ea216ea06bcced029e33f2067c271117102ee17e85250c8102de2cd8bc8816702cc0ab814f18e902ce642814d1a4d026e11b88cf003d0016002850a812f001428640798e9615ea02bc5710f19015614d814f12a5000e0018ce304da026c19581c3070e015404b822d03c60b8436e860d0dc201e202ac26d03860c240f64003861209b409e81c31f32015402b86fb18b6000c46040a9866e329204dc1f71ba23ad204cc57102f5025e2de8d7e811f0124620873c806f154401b40758aa6296a038cc1916fa1512016d0670bde219a00cc08f0016231c01685710aa63f4423b863f00de005400c807500f605ec280807080eb00b42a9800b118e3f4423b863f002a01bc00c808f0ae2123403a861300e345cc038408f8016231c01685531fa211dc31f806f002a23e4499826906f215c48618241046e0bb40bd8501120d00b6002806f125e002c463802d124601ec4948543002a237447b82690c463a6c43d876d03f2184c482402d800a01bc497801511ba002c46380050a8e09a48b781a308fa00b4498817911d501be002800b118e00542af806f0c7224c446e83790016231c2af8639011e089412082eb02c5023e002916f124501ee079806880eb005400588c702de2b8c0c5917b144a0f0c1988f3d054d01be12682330e7e08947b240699d86057480d808f04450166226912c802b002c4638e770772007c2a98fd10d8a004c00a85710b120b94246403384ce23b2005c00500163a5c464400b801622ea00cc8f911f645cc468400b803e002c8ad801f0c7e006401985b70b1a148c03a8e7722ca01ec037805900d101ee2a980f303e245ea03ac187003e00640198e0d09920c7403a4033803e154c019807b01e645ec04b86e902c9025e83384c30a4611342c3407b803e00cc73b874b003218fc034807b00b3007c73b88cb1d86154c264831d00b2025c04d88c109ee097204bc8d310b623fa03dc01f0c7e00643a580331cee01be03488fd16ae136a034c9bf00e2277a02cc17b09121834292845508363b840f54033863a007c3a580190992016403d8099006601a44658097019a01ba04bc0971e9901be03782ed0136081c12e406f920613dc47f406980d201bc4378e810e5a280427b8a02813303cc8bd8097980a3d340af8017026101ee00c84c9030e01d6180860d01c6058c098805b00ba138a038c909125a23841768375059d01be643845e80b3007c362816300b601540878eed00b2154c3d0807d001607dc3a580190c7e09b412a826b06e6190c037807508ee161c2b18071123e11e4493407580ea15b4038c72b1102220c74187d5106201c203ac34b123e249c49983af125901be00f8eed0e9618fc4df856d0e562204741845f190e01a650684f71425016600f86c502c6002c02d804784da316a00cc059003e01bc3bf8ec31cee0c2c00583870c7e2bf40e18e8b008e006416581fd06560b84034807504c61b7403cca3b118101d60f0828c80d301a412b406f803e0164185800b1c1a01d418581c3167618341464059830e007c00584c900b23b0c73b830b0aa605bc57e8e8b008e00641658425065601ba02cc01f00b20cbc019874b0616002c1c3863f0aa613240e18e8b0d8a0f7c31e85e100f6098404b8079153e02bc127832b04020b840b881cf0db61b842e840798ada097c321809906f21cac4408e83069608dc03c916d1249026648584f7121d025e0f080918b2a230203dc5530bc2070c1c3832704ae3c1c034cebd0372079a02cc01f0616002c03a805905960cac034407993ca1c4c2a3892080b3007c2a9800b061601d42f084c9180a3e6402c40758d8a1e841dc808d002a08fa037c38703860b84370868903d60fb422a406986160e1c0e18b3b0eaa)) (q (ReplayFast.packedGroup 6 0xdc0e2826d03560db40fb86c7018e024c03b8eb51bc613140cf4077803e06ac01281c5011a031c04981c3002a0db42a9807716ea07545fe8015032a2232063c1c704da1d8411780d1003e00042b88553043207ba049c01f0ae200541b6855302de14d40e480e308564282046c08d043e007c2b88025038a070c00a836d0aa610ac2518bfd09d9023604980250386005409581c504da0db40fb8e77111a02cc063808d0c1a3c8411240c78456084c55b4093804a07141b681d503ba08a45ba8249006a02367708090808f125c0ab814519250096063827d004a065400f836d0aa606340498047002a15c42c4802504fa21fc06a808c818f007c13e80470ae2009406a801506da154c0c6839d0b12024c041808d9de23ecc1c486e103d9020e0418136808f00544638025111a011c0fa4025803e0db42a98025073901860308b59192501860a681431a51009600f8553004a005406a826d06da06342c68fd1111a1bb40f4822703fd009600f801501aa09b41b68553004a183424481e9111a00040c6808d044e031c17d886d096a1034030852b1ce2035c4634061803e00542a9816f00c209640958f3f0511031e00f801501aa09b430681e906da154c0c68227000222340b780c701de096479f81ff051315c429a41ff918e04ac06b40ef954a3e6206bc1110512035c077866f02a63542077c1531a9d031e00f80150c1a07a41b68553031a089c4468523018e03bc2c4842b118e04ac371803f044207fc088828901ae0a340a98216851b05fc3378d6885133234641866f19150a0e07184ec84fb0054446424f8c7e007a0f6c26d03d90896277811d83ea231a06ac01f002a035408e918b152d024620c8090832b020c0ca8155026d087e3d0801e841b054c6ab41ff8bae179410b81531965073e0e783e30121073e1f28418832b089404190d6831f1bb40594177801a40d209bcc7f028a0892080c0b50c7a08dc0b08c4a81eb28c40aa8a4081af054c6a340d59cee000a067c0b50197058408140ab82ae2cba041c15302ae0892040c03d03fa38c2029c053184200f4525405392de064c527404d86ba29c443b8853102221bc40a8e810c421bf42a48169083e11f4322856f01ea3ae40298a2108e641843f2867508de02040e784d3009a02ac3c581fe80af015c45e801f01061d442c68477224a231c4148ed302ea230c18284211aba09841a483610136032c7df88e1031e033c20f888d0e2a1a340ca40cb8196020a067c0a10c7a063c06b827d002207d2041c057117a020c00f875101aa45740ca821f230a026c06781750142370c0bb8d08819f03541c0801f22b20cac22b88c70ea2087c1a4915d032a1a347bd82f7118604dc2b688cb1ebe033a06ac08302ea041c05e801f0ea235742c58361013618f46a14057803e1d4406a8e0d020244944638057041a0824446420d919a281c45d4057803e1e34291854d061e015c84640d5918a0354041c119061e0d7c080801f0ea231441d2838304e6026c31e8175014202d40b080831a0904de47081371265035606a801f0ea20684104c60d049d068670d801e832b0c6c00f87510df21bcc0b28163002206e478d8b31013618f413440d5911a0354446801f09f21f2c46340d591760d54461820d01aa1f44465887520f50406461801f0e420b1408088cb11761d746c188b682032314414801e81ff3a5c00c40ed9ade134472840db832a2232062c5b10341015e02b80ff06be036c0648213205603147c483f7003d036e02b801f01b6084c3a890b681b7015c35782b680af007c8a2854d01da036c3d48e8f016a05844468057025603f40804057803e015c8a240db81b6007a07fc01f1d2e223400f87cd01fe231410484f9118d0a0660c86450cf509fe22080391f823f6a13eccef028a33f2045c021011508fe11f81fd03ce367a13dc27b03ce07f4713427b99aa0734665422d8bca08b213cd0331a81076e2c181da84cb18647e080138b36099400983e084ef01747dd812e825b04b4696426f895e34e2135ce2503ce33220efc26b03be00f4668426b99ba079c720408784d6331c0438cdc84d707f401e8e2e84d309a466881cd198d09a60fe81e71c4509962ce83c50851098e0ef8c9884bb0974716896f1995097602881fd19b5090e1218c9c830306046ce425788823f02129c1f1118909466b084cf1c0d093e77b831d0dee058c79b81fa849b127c260415982b213442668d6c8497337c0438cca8487021c64b424199be077c66a423f9932073464b423d8016231a11cc2390ee908ee23e88c284733be400242358ae22ea2119c4ab12fe208404b422d809e0b344204225992a050c6a44221800e054c09f8c90843f0d84148421d86761dea0ccc0a1033108663718588842f13446a7420d8d22232a100c54d0d55019e1f38066800b0f9c002409787ce025a0ffc3e707ad01ae1f3806a83fb100446041f9890223020fac4ff118107c627b88c083cf0fd446041df87e623020e8c3ef1181073e1f588c0839b0fa44604193880a2302062c0c30189026e30e809a8207064c08140b1811202c20e0c31d1675046608c801e8373170430c41b590be3f32044c01f0b8e170c3a280890d9a44943bd8f53024a0cec02e8f010dde1f2c232418788ea144c238416b8d5a199208ac1870229048e7fc849b03a1022600f85750d9a) (ReplayFast.packedGroup 6 0x394c220820100e6013c16488c709a235d2027c5e500ca1324056853509ba35d4166804f0f723f54415903b0f3634fc8918e5e818f04f4007802b0096019482b8eff001a3f6c0e08441018d04f60158e2f0bda44546b4905709923fec6f9800f0062012c03280ff206601cc116867f1c661b9c71b40ff815a06a42118f72801f00ac025802700ca003c246896f1c55003e0e580ad03fe052c007800d07c2083c2cd83c9096604f2025cc3700962fca05cc1630dca1bb40e340278056331c66e85c10bda009c05c83cc804f170452a806520ae3bfc00683cf03821104013402b80ca00f46638a55032633640158ce1224631ec07f8031088208047fd8073196a06fc26480ad0a6a13741028c8c81ff172c14283cd001e00340e5820f01fd00ae0c98cd914aa019401580730013002410085f71a8207fc1f0800d02950806018844104f100ae0c98cd914aa019433f802b006211047fd8cb5037e1324056853509ba07dc64641bf918e0b242688c8c805729540328f05195606fc253802b18f6072c05681ff84ca3d02082c49b020907460ff8cd503a2336a0ffc96f03ce38fa0fbc67f04590206040824a839b07dc0e6826a838b459c28e863c82ef090c01e81fd1b45014e01e82628027004c0bb8efe802707fc0e5802f093602b405580530a6a004c1e68619001a07120ffcf3307920f2c2cd80b9021107ee7ed803902c907de13581fd19a507be891816483db00c41e441eb8c8a23320f4c2671171079602b88a283bb074c04941db815a088c26f817283b300c4056818d8042023206ec0c701ba126c24684410319075600a801f05da234a080c101002a234400f88ee824b1b74373812483a7038c018848c838b02ac0e28053001e11b20b9c03102e63aca0e1c49b038503fe05684b2803f03fc00f41cf83b6007a0e4ce71003d071e10e801e838b080400f41c3a0c6007a0e0c235003d065e0cb801e8023004400f41a7834e007a04cc099003d00b6016801e830b061400f4125824a007a0a5c14b003d04f609e801e8283050400f41af8842007a058c0b1003d06b683b801e81cb039400f41ab83a6007a05dc0bb003d03ee07d801e834b1f2c00f407580ea007a03cc079003d067e8b5801e831b0fb400f418b8b6e007a0bfc1e5003d05ee0bd801e82d7236400f415785ee007a0a6c5dd003d0526158801e828b0a1c00f41398932007a09bc77f003d049e3e6801e821b0bec00f410ba14e007a080ce97003d03d67e8801e81df462c00f40eb8596007a071c77b003d0376892801e81af15ec00f40d59c1a007a068cf7b003d033e7a6801e818f3f4c00f40c58c82007a05ec43f003d02b62b8801e8157153400f40a18ae6007a04ec74b003d024e2c6801e811b162400f40858b0e007a02dc585003d01062c1801e806f160400f40358aa2007a018c54f003d009e00f857111b21b8409140218ea2007a00bc261116e14cc45d400b9072007a002c1490c4d000600f85270a3e162429883450a5a0fb40058021073a06340188005153e301400b80010e0a1c1c0804001803e0ce429883450a5a149c28f858903b6000438583430e121c1c01381d90382097c3718313061222340868035024e231c1db8153006d009e12a8a2704b5002e002802100160c4c012400b8a3e00841ce818d002a001400f85270a3e1624371888d00620c4c184800b1f663bc41c4812a80171c1c0674005803e008429383450a6214b428f858907da0ce43828707000a1c0413982710201001600f87090e16149c28f85890a620d1429681db004212841ce818d0002001400a888d03d60654061805b0855001600f80270e0a149c28f8589068a14c429681db0e121c2c1f6802109420634000863d04ea301400b81eb08ba06b40e380dd0b520104099800b046e30dc62580050baa3bec5964041911a049c0ca4027803e149c28f8589068a14c429681db0e121c2c000818a8043008418e801f0042149c1a285310a5a147c2c481db07da009c384870b0942000428f852d0382058c02084bd0dea0f0412280ac808307ec2fd869c804f007c0108527068a14c4296851f0b12076c1f680010e161c2419c833f0942058c0b280c3004e103402e8f370dea01040b580dd035e0f64170813080831c2438584a100020d0c382810b1de600c41188f07118608dc09c8a55186e2fcc55e85d7008205fa013c16502c6030c04881fb00720acc0854021803e023414585270a3e1624446809d0126008404280f5027e0ab45178a5d004e1bb45284027803e27e42dc8527068a14c429681db07da02ac51c85db165a211478180c5034a080c01380a1144502ae00f89f90a4e0d14298852d03b6016c16986e31efa2984274867f081a082c5224085911a02340a98021803e0274049828b0a4e0d14298852d0a3e16240ed8a3101560ab45a080850b7200840d287af1e061ffc422897f1666104c2068b3910d22cd204ec149029a28c2046c01f0a620d1429685270a3e16241f6888d011a04bc3748093098202f2049cacb02a628aa046c88d00020d0c1a285270a3e1c14296809d020e417c118823714aa054c59e4077899a231a01bca2f099e292201ac01f0ae23bc41414025803e1e840128037011a007c00a888d038a10ac0e1812b038e0db42a9819503aa077436f8b75039e00d4075824c806f007c0468025038e))) (q (q (ReplayFast.packedGroup 6 0x2b40958005111a00340db803703010036090823b000f0b5c05688c7000e133405688c71b5200dc4314005911a02b406d800d008600dc0cd80450256012400283090c1a069c37c40058a3214740e28237000a350a024c11901de11aa022c00d0086066c01b888d004704fc011404381b602b4463809300860bac371803d02b20c24095404381b622340aa803d02a632ea01ec23b1cee22fc05088cd05b222da01dc5ff009d00e600086f88053104c7994009863a2234004823b0612231c00984a900371b8c11084d11a99004e0888153191100260008009013208ea004c0090162024a004c0ad00a2011466d814311190006004801300020422007c19d118900062468001004200ac0074001863a123400980090122014c00080db001a0302009c31d111a047400d8009002602e400dc01b063a0c4c24681d30dc61ba40178029061200e402e83e10b3600ec7ef83ce80770c7418c800900c900e618e81d30626123437186e9005e00a400d8107063a059a00dc31d062612340e986e30dd200bc014801b00ba10bc0b3401b83a600bc24680ad063a030473b83130dc61ba4014809d06120f8405b80390036128c04a8af680731234056816f006213740e784431fbe3a52014c031015a126c0bf838902e600a42e24009863a1bb400486ed03b90026184812b0011009e20f81ba803b343c686400f80620234006c0ad2169002600481d104ba00340078e5512de337a007c03d0326336a006d057015a05ac02d80311e65002600e800d0012090401e81e71c8500260078081005e0022007ca65007a3112006c01d0102011401c84d1118e02b42778ff9021a045c02c800f004e3a340068ffb1b9a00ec09d8cde807700f46f68d031bfe16d410a815a804f00e42688026807333ac01e8e68804f3fec013803d1bfe07dc733402799d202d465b401d803a0f4c13d802700c200e47ed81c90239009e00e83d304f600bc02281e7099e299446380ad09de072437286dd1fb64044674802718fa060c03f8054803b011400e804319aa09ec0a18039007634ec6ef804b118e0124076405f80562232024ccd502860122025c04509de012636e807f1c9d010e00e800d1e0100760258fdb0f02011402f8cd51a02072400e88c701da1b740248e4f008a010c0a1806301161dbc3ba8ddf0cb61f6c0f081d704a237e416181bd04ce426a02fd0351fb61104017911b20ae02b409181c100921b543c78b948097123413d803101c6415a022cb231642012c6b98023033601146bb805f1ade17b47809057001a324c05680ff175207f47ed8d6a80bf012c6b980230336079c6494045809635cc011819b007a324a011cc9302ba01146bb804b1ae6008c6b7805f1ab608341df405f808a35dc0258d73004602441098d7b1ade21a40228d77009635cc0118091021a129c02f88471df2083404b405f809612346b94045809635cc2468c93041a012c6b984111ade01146bd86dd1afa13bc03b4045809635cc20982331ad5008e649803d192617fc20680451afa17dc6ab815300be132401183e480bf08e40354045882235dc2068d6b19261adc0228d5f041a046a022cee1032e0cec04640239aee35ac2d7802300be01146af40c182de113407580cf06d2095c06040bd8c86036c05e81ea818f094c46340c38062063205cc03101e9019e31b81ad0c7501162ed8045165a3a9c03340b589a207da043c0c901ee02b404340b182c602b4028c0fb0035013e1ca8280807f36bc2678d5680570c6c010803f005602e4028403f863602c2015c0dd00560534010831b01a21bcc0b281630022448c138831b017202d40b080c680570344015803f060605940b18021002209ea01fc02b017208f4010831b0dba042c0b281630186035c40d8130805702e40d885c10826008418d86dd03c200ac138804f03f605940b1844b014204e446380e701e204c401f831b026605840be8e4b1c2a334c0458ddc81e30084369832d1ab9037606e8411036103762f680b9208603c206bc02102d902e618d80b8819302b40e183c7010d02e60ec80b8818f008405c813720ae073205cc1b1091a02c60b2801102c5021e0ed811e80a7014c64e81e71b550006198800080cb036c0bb4013817e004c08440518dee1be46a081ef0121012e23b8092808322d435c88aa801f003c0ef8041001e09a2020c00f0082012c37081e71c91013e06b81ed0119012e020800f00ca079c607804f0096448c0f18027006e1bca025c041001e01cc0258149118e07d402886ed0dd60512028c1651119013e02081e7001e01cc0258149118e07d46ed804f03ce303c0328027006e3922027c4a71a72013c0bc8e44809f34e437586af1c260a5c0b288928097079c85d8fdb1bb600e40258e450dce3922025cd3904de05e2020c00f03be01043768ce4808332f485f800f03be09a452a806500820594013803719c9010600781df04d22954668806502fa231c05680dd024a009c44d8ce1095e31ea015c1b90191009e13f81b8801f009c00783ad010d009e007802700a207f466c4027804e00bc77f800d20ae02b42f69115001e0eb403284770082123437380b101fe069405c86ed0042070429a802b020a036c0c78d310962226a015ce77032a223c44f889522e62532013c1dd20ad003e007802b0096009c09e80c71ff637f4018806512de) (ReplayFast.packedGroup 5 0x1409c838301423afc2948527024e0d8c01080e5226a0e9c0f98246802302b44634009815a231c002805f03ea001402f80090106001402f8011025d00260028305000a00ac056812b001200dc054805e801306c4002400782d2152420f802709961f8a002c0ad000a08f445180050142233445f8c190026232c08c88bb013a2204741800901aa050400388c48027028446688bf000a30644408e830f3a0d3c026854b21923a44461861d0d1a003400989e5118a02ec016831d03f200dc047803b0071004e45f80a1119a001460c88811d0620b445b854b0f3a22ec18a8146801b30644408e831d221a34864861d105a0de41a78e7d14f6005a004c1370411001e05688c713ca232c04e813703e1001605685190a460014003800d00260004004805d025205c47dd83e50f6e13045f6859b0b421034374806701e50026003800d002600044468009033600dc01180a8801300040518008802700340038005111a02b413b80ad00261be437a80371a82028c11d8114802702cc25d80bf006e011a006c007000a223405685190a4617b482b840f07ca12f402e86eb0329001e003800d0026001444680ad003604bc09a8c0907ca3b9430186f480370c4c0034013800a2234056807501d204a41898194801b001c002888d015a003403a80e9055a04a40ca400d800e223405680db001a217c5b180a5025d003607c82ad0105001e446800d020e03e40038005015a04ac02e8f3705920f942d1859b0c061ad404e83090ded0036003888d0a32003428e8189025e03e400086e9026e0112006c007000a065c44680ad014210bc7008fbb07ca41b405785a30b361ad404e90e523323b24049809f04b2032a003c005111a02b4463800d000e10bc7dd83e520da3b941ef86030dea1bbc17580370442040c009801b0cce085a009c88d015a231c01e88230025001e44680f9000a02b4003400d800a2234056810701f2001e0958f3710460b22002c007015a231c002800d0126001405688c7000e0edc3708108801b00dc01f4007800a02b4095800d08ee001c01b818111190036014800d015a217c002888d0126010c02486af1f9a0072024c0ad118e148c0db823b179a07d2021c0ad0a32148c5b180d280530034056885f000a22340528029003b02b40958599061204b4021801d029e118c68a401d88c60072021cd2f029e365a014c0ad0256001401b888d06120602006c005001a010c056812b10be01242788037033600a482986ef05ae1be2024c005001a010c056885f111a146420a803703363a54022851d1f662d8c0c04045815a16fa021c0ad10be08fc7ed8052801b02b485a81210476)) (q (ReplayFast.packedGroup 4 0x29c35b86b90a221cf434686f50bfe0a04739826111723a8445e400d914600344654019800a01e2009c8cd001e005c00988e70046037c00c4023802e00a40164019916e00940b0802705e622ea009c88d00f608f2007c017004623340078013006200ac00c889b112630644408e83034a279444f4019802e0e3c037801900d2040430988df11b603340ea820711a500ae01880170056001400b817b0a0222dc45d88bd05da0b62018c017118a30644408e83117627940d588ca80570e3c44d80db111601c44494013919a00ac00b8e77183222043ce8e831146046400988ca8057001400b8031010a11dc015402d91760b6c45b402b8232232c8b988b6804f22ec1a5837a801f009c00740299cee057a013c099004700140bd80c6804305f460c8645110a1da40c3401d8062002a00dc1f902fa086c26c4017801222fa003c7eb000d004e189854b028d004645f8379119900260028009004206140c581e4801306840618005800a002401580a1002205842fc80bc802302b4002805f002600ac095800900220c6407e4013800a00240108011015a017c015830501ca16ec05e80fd036a04ba008c139000a004413881ae80230014010805f0022004c09b81f4802702b40508deb000a04e401087dd00263af40088057013601b402080728027) (q (ReplayFast.packedGroup 3 0xc46583510002230c542887b0eda2314055838f0016239c45d801105e6044c1cb88b7004a07a2001c0011186003c4fe87a310f62a143ce87ef03220d3c2fa815111be241c0ab8003126600cc5c8400f8002230c2a08013042222cc542886f10f63a043b6800f11560dd417880d901c20e5c454895904ce229c03e8592801f055c0074013849e233446580010366230a006c00d1171003e60c88b4801b000400188bc800300744668013002e0e3c00780190002036c0064001800a003c06288cd001e005c00c8c19110a214c3b488830ece2204741856f0c8a00bc0fc80011196058c0878087118e05f4010801b08de) (ReplayFast.packedGroup 2 0x9117e00140008035013a0232000c003111a000400a801f116d000645180011186232c542886f1d0210cc00088c311962a1443c8007034622e2003c089118e1bf400088c3033e190c2b580068007000446188cb150a21ec3b6800302ea06440a884e7000200340cc40039146)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32040 : (runProg 6 (evenMask 217) (s32040,get4 s32040 0) p32040).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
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
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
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
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h15 h39 h44 h56 h64 h68 h72 h79 h80 h84 h103 h108 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z3981 u8 8) u15 15) u72 72) u79 79)
  have u81 := (R (R (R (R Z3982 u8 8) u15 15) u72 72) u79 79)
  have u33 := (R (R (R (R Z3983 u8 8) u15 15) u72 72) u79 79)
  have u97 := (R (R (R (R Z3984 u8 8) u15 15) u72 72) u79 79)
  have good : Claims4 f s32040 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3641,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1088 93),Z5653,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u44 Z1833 44),(R Z6566 u64 64),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7625,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z256,Z3882,Z256,Z256⟩,⟨(R u93 Z1287 93),Z6064,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u56 (R u39 Z2036 39) 56),(R Z6766 u68 68),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,Z2916⟩,⟨⟨Z505,(R (R Z4840 u8 8) u72 72),Z505,Z505⟩,⟨(R u124 Z1443 124),Z6252,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u44 Z2253 44),(R Z7008 u64 64),(R u44 Z2253 44),(R u44 Z2253 44)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z695,Z5176,Z695,Z695⟩,⟨(R u93 Z1580 93),Z6426,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2469,(R Z7409 u80 80),Z2469,Z2469⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3726,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1134,(R Z5954 u68 68),Z1134,Z1134⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6606,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u56 Z2748 56),Z7735,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4750 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1330,Z6104,Z1330,Z1330⟩,⟨(R u109 Z2121 109),(R (R Z6789 u68 68) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2978⟩,⟨⟨Z546,(R (R Z4869 u8 8) u72 72),Z546,Z546⟩,⟨(R u29 Z1473 29),(R Z6290 u64 64),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2317 109),(R Z7136 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3208⟩,⟨⟨(R (R Z905 u17 17) u20 20),(R (R Z5238 u15 15) u79 79),(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨Z1650,Z6458,Z1650,Z1650⟩,⟨(R u113 Z2511 113),(R Z7445 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3767,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1165,(R Z5988 u68 68),Z1165,Z1165⟩,⟨Z1951,Z6666,Z1951,Z1951⟩,⟨(R Z2786 u120 120),Z7782,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z429,(R (R (R (R Z4774 u8 8) u15 15) u72 72) u79 79),Z429,Z429⟩,⟨Z1365,Z6156,Z1365,Z1365⟩,⟨(R Z2185 u108 108),(R Z6839 u68 68),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R Z3023 u60 60)⟩,⟨⟨Z573,(R (R Z4924 u15 15) u79 79),Z573,Z573⟩,⟨(R u93 Z1496 93),(R Z6340 u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2334 45),Z7285,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3293⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R (R Z5271 u15 15) u79 79),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1752,(R Z6490 u64 64),Z1752,Z1752⟩,⟨(R u113 Z2551 113),(R Z7481 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3527⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3854,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1201,(R Z6024 u68 68),Z1201,Z1201⟩,⟨(R u39 Z1983 39),Z6696,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u56 Z2841 56),Z7835,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z485,(R (R Z4812 u8 8) u72 72),Z485,Z485⟩,⟨Z1408,Z6204,Z1408,Z1408⟩,⟨Z2232,(R Z6875 u68 68),Z2232,Z2232⟩,(R u124 Z3083 124)⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R (R Z5063 u15 15) u79 79),(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u93 Z1528 93),Z6380,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2381,(R Z7342 u64 64),Z2381,Z2381⟩,Z3325⟩,⟨⟨(R u84 Z1028 84),Z5418,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z6530 u64 64),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u49 Z2588 49),Z7540,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3649,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1102,Z5697,Z1102,Z1102⟩,⟨Z1837,Z6578,Z1837,Z1837⟩,⟨(R u124 Z2668 124),Z7662,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z270 u8 8),Z3886,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1304 u81 81),Z6080,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2067,(R Z6771 u68 68),Z2067,Z2067⟩,(R u113 Z2933 113)⟩,⟨⟨Z509,(R (R Z4848 u8 8) u72 72),Z509,Z509⟩,⟨(R u124 (R u84 Z1448 84) 124),Z6260,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R (R u44 Z2266 44) u60 60),(R Z7030 u64 64),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z719 u80 80),(R (R Z5212 u15 15) u79 79),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1592 93),Z6434,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z7421 u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3735,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1142,(R Z5962 u68 68),Z1142,Z1142⟩,⟨(R (R Z1920 u97 97) u103 103),Z6614,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2768,Z7742,Z2768,Z2768⟩⟩,⟨⟨(R u39 Z316 39),(R (R Z4755 u8 8) u72 72),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1347,Z6120,Z1347,Z1347⟩,⟨(R u44 Z2147 44),(R Z6798 u68 68),(R u44 Z2147 44),(R u44 Z2147 44)⟩,(R u124 Z2985 124)⟩,⟨⟨(R Z560 u79 79),(R (R Z4884 u8 8) u72 72),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u93 Z1484 93),(R Z6302 u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2321 109),(R Z7187 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u84 Z920 84),(R (R Z5246 u15 15) u79 79),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1657 u80 80),Z6470,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2522,(R Z7453 u80 80),Z2522,Z2522⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3799,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1180,(R Z5996 u68 68),Z1180,Z1180⟩,⟨Z1961,Z6674,Z1961,Z1961⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z7790 u64 64),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R (R Z4779 u8 8) u15 15) u72 72) u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1374,Z6170,Z1374,Z1374⟩,⟨Z2189,(R Z6844 u68 68),Z2189,Z2189⟩,(R u124 Z3029 124)⟩,⟨⟨(R u44 Z578 44),(R (R Z4930 u15 15) u79 79),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1500,(R Z6344 u80 80),Z1500,Z1500⟩,⟨(R u45 Z2338 45),(R Z7296 u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3300⟩,⟨⟨(R u84 Z970 84),(R (R Z5279 u15 15) u79 79),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1759 u97 97),Z6498,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2555 113),(R Z7486 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3534⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3861,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u56 Z1216 56),(R (R Z6028 u64 64) u68 68),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u39 Z1989 39),(R Z6706 u64 64),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u56 Z2847 56),(R Z7842 u64 64),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z491,(R (R Z4817 u8 8) u72 72),Z491,Z491⟩,⟨Z1412,Z6218,Z1412,Z1412⟩,⟨(R Z2236 u108 108),(R (R Z6882 u64 64) u68 68),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u124 Z3091 124)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5071 u15 15) u79 79),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1532 93),Z6390,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2385 45),Z7357,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3335⟩,⟨⟨(R u84 (R Z1038 u68 68) 84),Z5434,(R u84 (R Z1038 u68 68) 84),(R u84 (R Z1038 u68 68) 84)⟩,⟨(R u44 Z1820 44),Z6538,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2602 113),Z7544,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3675,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1111,Z5723,Z1111,Z1111⟩,⟨Z1850,Z6586,Z1850,Z1850⟩,⟨(R u49 Z2682 49),(R Z7696 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z283,(R (R Z4737 u8 8) u72 72),Z283,Z283⟩,⟨Z1315,Z6088,Z1315,Z1315⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z6777 u68 68),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,Z2965⟩,⟨⟨Z522,(R (R Z4853 u8 8) u72 72),Z522,Z522⟩,⟨(R u84 Z1453 84),Z6274,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2299 45),(R Z7069 u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3181 u64 64)⟩,⟨⟨Z789,(R (R Z5220 u15 15) u79 79),Z789,Z789⟩,⟨Z1617,Z6442,Z1617,Z1617⟩,⟨(R u49 Z2490 49),(R Z7432 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3741,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1146,(R (R Z5972 u68 68) u80 80),Z1146,Z1146⟩,⟨Z1937,Z6624,Z1937,Z1937⟩,⟨Z2778,(R Z7758 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4761 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1354,Z6132,Z1354,Z1354⟩,⟨Z2156,(R Z6809 u68 68),Z2156,Z2156⟩,Z2990⟩,⟨⟨(R Z564 u79 79),(R (R Z4897 u8 8) u72 72),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1488 93),(R Z6310 u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2325 109),(R Z7197 u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3254⟩,⟨⟨(R u84 Z924 84),(R (R Z5257 u15 15) u79 79),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1729,Z6476,Z1729,Z1729⟩,⟨(R u49 Z2526 49),(R Z7463 u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3827,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1192,(R Z6008 u68 68),Z1192,Z1192⟩,⟨Z1967,Z6681,Z1967,Z1967⟩,⟨Z2828,(R Z7796 u64 64),Z2828,Z2828⟩⟩,⟨⟨Z465,(R (R Z4800 u8 8) u72 72),Z465,Z465⟩,⟨Z1386,Z6184,Z1386,Z1386⟩,⟨(R u44 Z2199 44),(R Z6851 u68 68),(R u44 Z2199 44),(R u44 Z2199 44)⟩,(R u124 Z3033 124)⟩,⟨⟨Z582,Z4981,Z582,Z582⟩,⟨(R u29 Z1504 29),Z6354,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2358 109),(R Z7302 u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u124 Z3309 124)⟩,⟨⟨(R Z988 u81 81),(R (R Z5293 u15 15) u79 79),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1763 u97 97),Z6512,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2574,Z7514,Z2574,Z2574⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3874,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1232 84),Z6038,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u39 Z2000 39),(R (R Z6730 u64 64) u68 68),(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u56 Z2856 56),(R Z7848 u64 64),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z497,(R (R Z4828 u8 8) u72 72),Z497,Z497⟩,⟨Z1419,Z6228,Z1419,Z1419⟩,⟨(R Z2240 u108 108),(R Z6931 u64 64),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u124 Z3100 124)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5116,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1536 93),Z6404,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2409 109),Z7375,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3352⟩,⟨⟨(R u29 Z1044 29),Z5466,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1825,Z6550,Z1825,Z1825⟩,⟨(R u113 Z2612 113),(R Z7587 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3686,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1117,Z5754,Z1117,Z1117⟩,⟨(R (R Z1868 u68 68) u108 108),Z6594,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u113 Z2719 113),(R Z7711 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z293,(R (R Z4742 u8 8) u72 72),Z293,Z293⟩,⟨Z1322,Z6096,Z1322,Z1322⟩,⟨(R u45 Z2095 45),(R (R Z6784 u68 68) u80 80),(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R Z2972 u60 60)⟩,⟨⟨Z536,(R (R Z4861 u8 8) u72 72),Z536,Z536⟩,⟨(R u124 (R u84 Z1457 84) 124),Z6282,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u109 Z2313 109),(R Z7078 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3198⟩,⟨⟨(R (R Z798 u8 8) u15 15),(R (R Z5229 u15 15) u79 79),(R (R Z798 u8 8) u15 15),(R (R Z798 u8 8) u15 15)⟩,⟨(R Z1629 u64 64),Z6450,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z7440 u80 80),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3762,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1154,(R Z5980 u68 68),Z1154,Z1154⟩,⟨Z1945,Z6658,Z1945,Z1945⟩,⟨(R Z2782 u120 120),(R Z7767 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z406,(R (R (R (R Z4770 u8 8) u15 15) u72 72) u79 79),Z406,Z406⟩,⟨Z1358,Z6148,Z1358,Z1358⟩,⟨Z2180,(R (R Z6828 u64 64) u68 68),Z2180,Z2180⟩,Z3018⟩,⟨⟨Z568,Z4909,Z568,Z568⟩,⟨(R u93 Z1492 93),(R Z6328 u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2330 45),Z7260,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3260⟩,⟨⟨(R Z934 u81 81),(R (R Z5262 u15 15) u79 79),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1737 u33 33),Z6482,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u49 Z2531 49),(R (R Z7467 u64 64) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3841,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1197,(R Z6016 u68 68),Z1197,Z1197⟩,⟨Z1973,(R Z6688 u64 64),Z1973,Z1973⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7811 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z475,(R (R Z4804 u8 8) u72 72),Z475,Z475⟩,⟨Z1400,Z6192,Z1400,Z1400⟩,⟨Z2215,(R Z6858 u68 68),Z2215,Z2215⟩,Z3051⟩,⟨⟨Z594,(R (R Z5058 u15 15) u79 79),Z594,Z594⟩,⟨(R u29 Z1508 29),Z6368,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2362 109),Z7312,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3319⟩,⟨⟨(R u84 Z1020 84),(R (R Z5302 u15 15) u79 79),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1799,Z6520,Z1799,Z1799⟩,⟨(R u49 Z2578 49),Z7531,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3878,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1255 29),Z6052,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z2031 39),(R Z6753 u68 68),(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R (R u56 Z2864 56) u64 64)⟩,⟨⟨Z501,(R (R Z4836 u8 8) u72 72),Z501,Z501⟩,⟨(R (R Z1438 u20 20) u60 60),Z6242,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u44 Z2246 44),(R Z6958 u64 64),(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u124 (R Z3104 u108 108) 124)⟩,⟨⟨Z685,Z5125,Z685,Z685⟩,⟨(R u29 Z1557 29),Z6414,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2435,Z7390,Z2435,Z2435⟩,Z3359⟩,⟨⟨(R u93 Z1076 93),Z5523,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z1829 44),Z6558,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2616 113),(R Z7604 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1095,Z5656,Z1095,Z1095⟩,⟨Z1834,(R Z6568 u64 64),Z1834,Z1834⟩,⟨(R u124 Z2662 124),(R Z7642 u64 64),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z267,Z3883,Z267,Z267⟩,⟨(R u93 Z1292 93),Z6066,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u56 (R u39 Z2038 39) 56),(R Z6767 u68 68),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,(R u113 Z2921 113)⟩,⟨⟨Z506,(R (R Z4842 u8 8) u72 72),Z506,Z506⟩,⟨Z1445,Z6254,Z1445,Z1445⟩,⟨(R u44 Z2255 44),(R Z7026 u64 64),(R u44 Z2255 44),(R u44 Z2255 44)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z696,(R (R Z5208 u15 15) u79 79),Z696,Z696⟩,⟨(R u93 Z1581 93),Z6428,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2475,(R Z7411 u80 80),Z2475,Z2475⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3729,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1137,(R Z5956 u68 68),Z1137,Z1137⟩,⟨(R u109 Z1905 109),Z6608,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2749 56),Z7736,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z298,(R (R (R (R Z4751 u8 8) u15 15) u72 72) u79 79),Z298,Z298⟩,⟨Z1332,Z6106,Z1332,Z1332⟩,⟨(R u109 Z2122 109),(R (R Z6791 u68 68) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2979⟩,⟨⟨Z547,(R (R Z4871 u8 8) u72 72),Z547,Z547⟩,⟨(R u29 Z1474 29),(R Z6292 u64 64),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2318 109),Z7165,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3209⟩,⟨⟨(R (R Z906 u17 17) u20 20),(R (R Z5240 u15 15) u79 79),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R Z1653 u80 80),Z6460,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2512 113),(R Z7447 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3793,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1167,(R Z5990 u68 68),Z1167,Z1167⟩,⟨Z1954,Z6668,Z1954,Z1954⟩,⟨Z2787,(R Z7786 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R (R Z4775 u8 8) u15 15) u72 72) u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1368,Z6162,Z1368,Z1368⟩,⟨(R Z2186 u108 108),(R Z6840 u68 68),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R Z3024 u60 60)⟩,⟨⟨(R u44 Z574 44),(R (R Z4926 u15 15) u79 79),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u93 Z1497 93),(R Z6341 u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2335 45),(R Z7286 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3294⟩,⟨⟨(R u84 Z967 84),(R (R Z5275 u15 15) u79 79),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1753,(R Z6492 u64 64),Z1753,Z1753⟩,⟨(R u113 Z2552 113),(R (R Z7482 u64 64) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3528⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3855,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1203,(R (R Z6025 u64 64) u68 68),Z1203,Z1203⟩,⟨(R u39 Z1984 39),(R Z6698 u64 64),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u56 Z2843 56),(R Z7836 u64 64),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z486,(R (R Z4814 u8 8) u72 72),Z486,Z486⟩,⟨Z1409,Z6210,Z1409,Z1409⟩,⟨Z2233,(R Z6876 u68 68),Z2233,Z2233⟩,(R u124 Z3085 124)⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),(R (R Z5064 u15 15) u79 79),(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1529 93),Z6382,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2382,Z7345,Z2382,Z2382⟩,Z3328⟩,⟨⟨(R u84 Z1030 84),Z5424,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1815 u97 97),(R Z6532 u64 64),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2589 49),Z7541,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3651,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1106,Z5710,Z1106,Z1106⟩,⟨(R u44 Z1838 44),Z6580,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z7663,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R Z273 u8 8),(R (R Z4733 u8 8) u72 72),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1307,Z6082,Z1307,Z1307⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6773 u68 68),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,Z2942⟩,⟨⟨Z510,(R (R Z4849 u8 8) u72 72),Z510,Z510⟩,⟨(R u124 Z1449 124),Z6262,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R (R u44 Z2267 44) u60 60),(R Z7035 u64 64),(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z720 u80 80),(R (R Z5213 u15 15) u79 79),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1594 93),Z6436,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2485 u80 80),(R (R Z7422 u64 64) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3737,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1143,(R Z5964 u68 68),Z1143,Z1143⟩,⟨Z1924,Z6616,Z1924,Z1924⟩,⟨Z2769,Z7743,Z2769,Z2769⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),(R (R Z4756 u8 8) u72 72),(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨Z1348,Z6122,Z1348,Z1348⟩,⟨(R u44 Z2150 44),(R Z6801 u68 68),(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u124 Z2986 124)⟩,⟨⟨(R Z561 u79 79),(R (R Z4887 u8 8) u72 72),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u93 Z1485 93),(R Z6304 u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2322 109),(R Z7191 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u84 Z921 84),(R (R Z5247 u15 15) u79 79),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1658 u80 80),Z6472,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2523 49),(R Z7455 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3800,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1181,(R Z5998 u68 68),Z1181,Z1181⟩,⟨Z1962,Z6676,Z1962,Z1962⟩,⟨(R u39 Z2803 39),Z7791,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z455,(R (R (R (R Z4782 u8 8) u15 15) u72 72) u79 79),Z455,Z455⟩,⟨Z1377,(R Z6176 u80 80),Z1377,Z1377⟩,⟨(R u44 Z2191 44),(R (R Z6847 u64 64) u68 68),(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u124 Z3030 124)⟩,⟨⟨Z579,(R (R Z4935 u15 15) u79 79),Z579,Z579⟩,⟨(R u29 Z1501 29),(R (R Z6346 u64 64) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2339 45),(R Z7298 u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u124 Z3302 124)⟩,⟨⟨(R u84 Z972 84),(R (R Z5283 u15 15) u79 79),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1760 u97 97),Z6500,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2556 113),(R (R Z7488 u64 64) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3540⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3866,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R (R Z1222 u8 8) u20 20),Z6030,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u39 Z1994 39),(R Z6708 u64 64),(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u56 Z2850 56),Z7844,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z492,(R (R Z4821 u8 8) u72 72),Z492,Z492⟩,⟨Z1413,Z6220,Z1413,Z1413⟩,⟨(R Z2237 u108 108),(R (R Z6883 u64 64) u68 68),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u124 Z3093 124)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5072 u15 15) u79 79),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1533 93),(R Z6398 u64 64),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z7361 u64 64),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3337⟩,⟨⟨(R u84 (R Z1039 u68 68) 84),Z5436,(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨Z1821,Z6540,Z1821,Z1821⟩,⟨(R u113 Z2603 113),(R Z7545 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3679,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1112,Z5736,Z1112,Z1112⟩,⟨Z1856,Z6588,Z1856,Z1856⟩,⟨(R u113 Z2708 113),Z7700,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z290,(R (R Z4738 u8 8) u72 72),Z290,Z290⟩,⟨Z1316,Z6090,Z1316,Z1316⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R Z6778 u64 64) u68 68),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,(R Z2969 u60 60)⟩,⟨⟨Z528,(R (R Z4857 u8 8) u72 72),Z528,Z528⟩,⟨(R u124 (R u84 Z1454 84) 124),Z6276,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u45 Z2303 45),(R Z7070 u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R Z3182 u64 64)⟩,⟨⟨Z790,(R (R Z5221 u15 15) u79 79),Z790,Z790⟩,⟨Z1620,Z6444,Z1620,Z1620⟩,⟨(R u49 Z2492 49),(R (R Z7433 u64 64) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1147,(R Z5974 u68 68),Z1147,Z1147⟩,⟨Z1939,(R Z6626 u64 64),Z1939,Z1939⟩,⟨Z2779,Z7760,Z2779,Z2779⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R Z4766 u8 8) u72 72),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1355,Z6134,Z1355,Z1355⟩,⟨Z2170,(R Z6812 u68 68),Z2170,Z2170⟩,Z2991⟩,⟨⟨Z565,(R (R Z4903 u8 8) u72 72),Z565,Z565⟩,⟨(R u93 Z1489 93),(R Z6312 u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2326 109),(R Z7200 u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3257⟩,⟨⟨(R u84 Z925 84),(R (R Z5258 u15 15) u79 79),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R Z1734 u33 33),Z6478,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u49 Z2528 49),(R Z7464 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3829,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1193,(R Z6010 u68 68),Z1193,Z1193⟩,⟨Z1969,Z6682,Z1969,Z1969⟩,⟨Z2831,Z7803,Z2831,Z2831⟩⟩,⟨⟨Z466,(R (R Z4801 u8 8) u72 72),Z466,Z466⟩,⟨Z1394,Z6186,Z1394,Z1394⟩,⟨Z2203,(R Z6852 u68 68),Z2203,Z2203⟩,(R u124 Z3034 124)⟩,⟨⟨(R u44 Z583 44),Z4984,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u29 Z1505 29),Z6358,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2359 109),(R Z7303 u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R Z3314 u120 120)⟩,⟨⟨(R u84 Z1016 84),(R (R Z5296 u15 15) u79 79),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1765,Z6514,Z1765,Z1765⟩,⟨Z2575,(R Z7521 u64 64),Z2575,Z2575⟩,Z3574⟩⟩,⟨⟨⟨Z218,Z3875,Z218,Z218⟩,⟨(R u84 Z1238 84),(R Z6042 u80 80),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u39 Z2001 39),(R (R Z6747 u64 64) u68 68),(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u56 Z2859 56)⟩,⟨⟨Z498,(R (R Z4829 u8 8) u72 72),Z498,Z498⟩,⟨Z1425,(R Z6230 u64 64),Z1425,Z1425⟩,⟨Z2241,(R Z6941 u80 80),Z2241,Z2241⟩,(R u124 (R Z3101 u108 108) 124)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5117,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1553,Z6408,Z1553,Z1553⟩,⟨(R u109 Z2411 109),(R Z7376 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3353⟩,⟨⟨(R u29 Z1056 29),Z5474,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u44 Z1826 44),Z6552,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2613 113),Z7592,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨Z35,Z3688,Z35,Z35⟩,⟨Z1119,(R Z5874 u68 68),Z1119,Z1119⟩,⟨(R (R Z1869 u68 68) u108 108),Z6596,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2731,Z7725,Z2731,Z2731⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4744 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1323,(R Z6098 u64 64),Z1323,Z1323⟩,⟨(R u109 Z2110 109),(R (R Z6785 u68 68) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u124 Z2973 124)⟩,⟨⟨(R Z537 u15 15),(R (R Z4862 u8 8) u72 72),(R Z537 u15 15),(R Z537 u15 15)⟩,⟨(R u124 Z1458 124),Z6284,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2314 109),(R Z7080 u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3205⟩,⟨⟨(R (R Z802 u8 8) u15 15),(R (R Z5230 u15 15) u79 79),(R (R Z802 u8 8) u15 15),(R (R Z802 u8 8) u15 15)⟩,⟨(R Z1630 u64 64),Z6452,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u113 Z2506 113),(R Z7442 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1155,(R Z5982 u68 68),Z1155,Z1155⟩,⟨Z1947,Z6660,Z1947,Z1947⟩,⟨(R Z2783 u120 120),Z7770,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R (R Z4771 u8 8) u15 15) u72 72) u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1359,Z6150,Z1359,Z1359⟩,⟨Z2182,(R Z6831 u68 68),Z2182,Z2182⟩,(R Z3020 u60 60)⟩,⟨⟨(R u44 Z569 44),Z4919,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 Z1493 93),(R Z6330 u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2331 45),(R Z7264 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3261⟩,⟨⟨Z936,(R (R Z5263 u15 15) u79 79),Z936,Z936⟩,⟨Z1749,Z6484,Z1749,Z1749⟩,⟨(R u49 Z2532 49),(R Z7477 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3843,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1198,(R Z6018 u68 68),Z1198,Z1198⟩,⟨Z1974,Z6690,Z1974,Z1974⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z7814 u64 64),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z478,(R (R Z4806 u8 8) u72 72),Z478,Z478⟩,⟨Z1403,Z6194,Z1403,Z1403⟩,⟨Z2229,(R (R Z6862 u64 64) u68 68),Z2229,Z2229⟩,(R u124 Z3079 124)⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R (R Z5059 u15 15) u79 79),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u29 Z1509 29),Z6370,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2363 109),(R Z7319 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3320⟩,⟨⟨(R u84 Z1022 84),(R (R Z5305 u15 15) u79 79),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1800,Z6524,Z1800,Z1800⟩,⟨(R u49 Z2579 49),Z7534,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3585⟩⟩,⟨⟨⟨Z244,Z3879,Z244,Z244⟩,⟨(R u29 Z1266 29),Z6054,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u39 Z2032 39),(R Z6759 u68 68),(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R (R u56 Z2865 56) u64 64)⟩,⟨⟨Z502,(R (R Z4837 u8 8) u72 72),Z502,Z502⟩,⟨(R (R Z1439 u20 20) u60 60),Z6244,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u44 Z2247 44),(R Z6970 u64 64),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3105⟩,⟨⟨Z686,Z5126,Z686,Z686⟩,⟨(R u29 Z1564 29),Z6416,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2450,(R Z7396 u64 64),Z2450,Z2450⟩,Z3366⟩,⟨⟨(R u93 Z1077 93),Z5526,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1830,Z6560,Z1830,Z1830⟩,⟨(R u113 Z2617 113),(R Z7611 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3645,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1096,Z5666,Z1096,Z1096⟩,⟨(R u44 Z1835 44),Z6570,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u124 (R u84 Z2663 84) 124),(R Z7651 u64 64),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R Z268 u8 8),Z3884,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u93 Z1293 93),Z6070,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u56 Z2044 56),(R Z6768 u68 68),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u113 Z2927 113)⟩,⟨⟨Z507,(R (R Z4844 u8 8) u72 72),Z507,Z507⟩,⟨(R u124 Z1446 124),Z6256,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u44 Z2257 44),Z7027,(R u44 Z2257 44),(R u44 Z2257 44)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z715,(R (R Z5210 u15 15) u79 79),Z715,Z715⟩,⟨(R u93 Z1583 93),Z6430,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2482 u108 108),(R Z7415 u80 80),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3732,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1139,(R Z5958 u68 68),Z1139,Z1139⟩,⟨(R u109 Z1906 109),Z6610,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2750 56),Z7737,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4753 u8 8) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1341,Z6114,Z1341,Z1341⟩,⟨(R Z2133 u97 97),(R (R (R Z6792 u64 64) u68 68) u80 80),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u124 Z2983 124)⟩,⟨⟨Z548,(R (R Z4874 u8 8) u72 72),Z548,Z548⟩,⟨(R u29 Z1477 29),(R Z6294 u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2319 109),(R Z7173 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3211⟩,⟨⟨(R (R Z907 u17 17) u20 20),(R (R Z5241 u15 15) u79 79),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R Z1655 u80 80),Z6462,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2515 113),(R Z7448 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3794,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1172,(R Z5992 u68 68),Z1172,Z1172⟩,⟨Z1956,(R Z6670 u64 64),Z1956,Z1956⟩,⟨(R u56 (R u39 Z2795 39) 56),Z7788,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R (R Z4777 u8 8) u15 15) u72 72) u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1369,(R Z6166 u64 64),Z1369,Z1369⟩,⟨Z2187,(R Z6842 u68 68),Z2187,Z2187⟩,(R u124 Z3026 124)⟩,⟨⟨(R u44 Z575 44),(R (R Z4927 u15 15) u79 79),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u93 Z1498 93),(R Z6342 u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2336 45),(R Z7291 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u124 Z3296 124)⟩,⟨⟨(R u84 Z968 84),(R (R Z5276 u15 15) u79 79),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1755,Z6494,Z1755,Z1755⟩,⟨(R u113 Z2553 113),(R Z7484 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3530⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3856,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u56 Z1205 56),(R (R Z6026 u64 64) u68 68),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u39 Z1986 39),(R Z6700 u64 64),(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨(R u56 Z2844 56),(R Z7839 u64 64),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z488,(R (R Z4815 u8 8) u72 72),Z488,Z488⟩,⟨Z1410,Z6212,Z1410,Z1410⟩,⟨Z2234,(R (R Z6877 u64 64) u68 68),Z2234,Z2234⟩,(R u124 Z3087 124)⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),(R (R Z5066 u15 15) u79 79),(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1530 93),Z6384,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2383 45),Z7349,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3331⟩,⟨⟨(R u84 Z1033 84),Z5425,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6534,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u49 Z2590 49),Z7542,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3672,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1107,Z5715,Z1107,Z1107⟩,⟨Z1845,Z6582,Z1845,Z1845⟩,⟨(R u124 (R u84 Z2674 84) 124),Z7680,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z281,(R (R (R (R Z4734 u8 8) u15 15) u72 72) u79 79),Z281,Z281⟩,⟨Z1309,Z6084,Z1309,Z1309⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z6774 u68 68),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,Z2946⟩,⟨⟨Z511,(R (R Z4850 u8 8) u72 72),Z511,Z511⟩,⟨Z1451,Z6270,Z1451,Z1451⟩,⟨(R (R u44 Z2268 44) u60 60),(R Z7038 u80 80),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,Z3158⟩,⟨⟨(R Z721 u80 80),(R (R Z5215 u15 15) u79 79),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1604 u79 79),Z6438,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z7426 u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3405⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3738,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1144,(R Z5966 u68 68),Z1144,Z1144⟩,⟨Z1928,Z6618,Z1928,Z1928⟩,⟨Z2770,(R Z7747 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z4757 u8 8) u72 72),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1349,Z6126,Z1349,Z1349⟩,⟨(R u44 Z2151 44),(R Z6803 u68 68),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u124 Z2987 124)⟩,⟨⟨Z562,(R (R Z4888 u8 8) u72 72),Z562,Z562⟩,⟨(R u93 Z1486 93),(R Z6306 u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2323 109),(R Z7193 u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3242⟩,⟨⟨(R u84 Z922 84),(R (R Z5251 u15 15) u79 79),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1712,Z6473,Z1712,Z1712⟩,⟨(R u49 Z2524 49),(R Z7459 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3823,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1183,(R Z6000 u68 68),Z1183,Z1183⟩,⟨Z1963,Z6678,Z1963,Z1963⟩,⟨(R u39 Z2804 39),(R Z7793 u64 64),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z459,(R (R (R (R Z4783 u8 8) u15 15) u72 72) u79 79),Z459,Z459⟩,⟨Z1380,Z6178,Z1380,Z1380⟩,⟨(R u44 Z2197 44),(R Z6848 u68 68),(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R u124 Z3031 124)⟩,⟨⟨(R u44 Z580 44),(R (R Z4936 u15 15) u79 79),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u29 Z1502 29),(R (R Z6348 u64 64) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2356 109),(R Z7299 u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u124 Z3303 124)⟩,⟨⟨Z979,(R (R Z5284 u15 15) u79 79),Z979,Z979⟩,⟨(R Z1761 u97 97),Z6502,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2557 113),Z7493,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3547⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z3868,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R u84 Z1228 84),Z6034,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u39 Z1996 39),(R Z6710 u64 64),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u56 Z2852 56),(R Z7845 u64 64),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z495,(R (R Z4824 u8 8) u72 72),Z495,Z495⟩,⟨Z1414,Z6222,Z1414,Z1414⟩,⟨(R Z2238 u108 108),Z6912,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u124 Z3096 124)⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5089,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1534 93),(R Z6400 u64 64),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2394 45),Z7362,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3339⟩,⟨⟨(R u84 (R Z1040 u68 68) 84),Z5441,(R u84 (R Z1040 u68 68) 84),(R u84 (R Z1040 u68 68) 84)⟩,⟨Z1822,Z6546,Z1822,Z1822⟩,⟨(R u113 Z2604 113),(R Z7556 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3680,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1114,Z5745,Z1114,Z1114⟩,⟨(R (R Z1866 u68 68) u108 108),Z6590,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u113 Z2713 113),Z7701,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z291,(R (R Z4740 u8 8) u72 72),Z291,Z291⟩,⟨Z1318,Z6092,Z1318,Z1318⟩,⟨(R u45 Z2084 45),(R (R Z6782 u68 68) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z2970 u60 60)⟩,⟨⟨(R Z534 u15 15),(R (R Z4858 u8 8) u72 72),(R Z534 u15 15),(R Z534 u15 15)⟩,⟨(R u124 Z1455 124),Z6278,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2306 45),(R Z7071 u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3183⟩,⟨⟨Z793,(R (R Z5223 u15 15) u79 79),Z793,Z793⟩,⟨Z1623,(R Z6446 u64 64),Z1623,Z1623⟩,⟨(R u49 Z2496 49),(R Z7435 u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3758,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1148,(R Z5976 u68 68),Z1148,Z1148⟩,⟨Z1940,Z6654,Z1940,Z1940⟩,⟨Z2780,Z7761,Z2780,Z2780⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R (R Z4767 u8 8) u72 72),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1356,Z6138,Z1356,Z1356⟩,⟨Z2171,(R Z6813 u68 68),Z2171,Z2171⟩,Z2997⟩,⟨⟨Z566,(R (R Z4904 u15 15) u79 79),Z566,Z566⟩,⟨(R u93 Z1490 93),(R Z6316 u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2328 109),Z7207,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3258⟩,⟨⟨Z926,(R (R Z5259 u15 15) u79 79),Z926,Z926⟩,⟨(R Z1735 u33 33),Z6480,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2529 49),(R Z7465 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3830,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1195,(R Z6012 u68 68),Z1195,Z1195⟩,⟨Z1971,Z6683,Z1971,Z1971⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7807 u64 64),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z471,(R (R Z4802 u8 8) u72 72),Z471,Z471⟩,⟨Z1395,Z6188,Z1395,Z1395⟩,⟨Z2204,(R (R Z6855 u64 64) u68 68),Z2204,Z2204⟩,(R u124 Z3035 124)⟩,⟨⟨(R u44 Z584 44),Z5015,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u29 Z1506 29),Z6362,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2360 109),(R Z7305 u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3317⟩,⟨⟨(R u84 Z1017 84),(R (R Z5297 u15 15) u79 79),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u39 Z1770 39),Z6516,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2576 49),Z7523,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3876,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1251 u72 72) u120 120),Z6046,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u39 Z2002 39),(R Z6748 u68 68),(R u39 Z2002 39),(R u39 Z2002 39)⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨Z499,(R (R Z4831 u8 8) u72 72),Z499,Z499⟩,⟨(R Z1434 u20 20),(R Z6232 u64 64),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u44 Z2243 44),(R Z6944 u80 80),(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨Z671,Z5118,Z671,Z671⟩,⟨(R u29 Z1554 29),Z6410,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2420 109),Z7383,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3355⟩,⟨⟨(R Z1065 u17 17),Z5479,(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨(R u44 Z1827 44),Z6554,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2614 113),(R Z7596 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3719,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1128,Z5935,Z1128,Z1128⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z6598 u64 64),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨Z2734,(R Z7726 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4745 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1325,(R Z6100 u64 64),Z1325,Z1325⟩,⟨(R u109 Z2115 109),(R (R Z6787 u68 68) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u124 Z2975 124)⟩,⟨⟨Z541,(R (R Z4866 u8 8) u72 72),Z541,Z541⟩,⟨(R u124 (R u84 Z1459 84) 124),Z6286,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u109 Z2315 109),Z7087,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3206⟩,⟨⟨Z883,(R (R Z5234 u15 15) u79 79),Z883,Z883⟩,⟨(R Z1631 u64 64),Z6454,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u113 Z2507 113),(R (R Z7443 u64 64) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3452⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3764,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1158,(R Z5984 u68 68),Z1158,Z1158⟩,⟨Z1948,Z6662,Z1948,Z1948⟩,⟨(R Z2784 u120 120),Z7774,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R (R Z4772 u8 8) u15 15) u72 72) u79 79),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1360,Z6152,Z1360,Z1360⟩,⟨(R Z2183 u108 108),(R Z6834 u68 68),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R Z3021 u60 60)⟩,⟨⟨Z570,(R (R Z4922 u15 15) u79 79),Z570,Z570⟩,⟨(R u93 Z1494 93),(R Z6332 u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2332 45),(R Z7271 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3263⟩,⟨⟨(R (R Z957 u17 17) u20 20),(R (R Z5266 u15 15) u79 79),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1750,Z6486,Z1750,Z1750⟩,⟨(R u113 Z2549 113),(R (R Z7478 u64 64) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3847,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1199,(R Z6020 u68 68),Z1199,Z1199⟩,⟨Z1975,Z6692,Z1975,Z1975⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z7816 u64 64),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z482,(R (R Z4808 u8 8) u72 72),Z482,Z482⟩,⟨Z1406,Z6198,Z1406,Z1406⟩,⟨Z2230,(R Z6869 u68 68),Z2230,Z2230⟩,(R u124 Z3080 124)⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),(R (R Z5060 u15 15) u79 79),(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨(R u29 Z1510 29),Z6372,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2364 109),Z7323,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3321⟩,⟨⟨(R u84 Z1024 84),(R (R Z5306 u15 15) u79 79),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6526,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u49 Z2586 49),Z7535,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3586⟩⟩,⟨⟨⟨Z247,Z3880,Z247,Z247⟩,⟨(R u93 Z1281 93),Z6058,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u56 (R u39 Z2033 39) 56),(R (R Z6763 u64 64) u68 68),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,(R (R u56 Z2866 56) u64 64)⟩,⟨⟨Z503,(R (R Z4838 u8 8) u72 72),Z503,Z503⟩,⟨(R u84 Z1441 84),Z6246,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u44 Z2249 44),Z6987,(R u44 Z2249 44),(R u44 Z2249 44)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z688,Z5148,Z688,Z688⟩,⟨(R u29 Z1566 29),Z6418,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u44 Z2453 44),(R Z7397 u64 64),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3368⟩,⟨⟨(R u93 Z1082 93),Z5550,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1831,Z6562,Z1831,Z1831⟩,⟨Z2626,Z7618,Z2626,Z2626⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3647,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1101,Z5679,Z1101,Z1101⟩,⟨(R u44 Z1836 44),Z6572,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u84 Z2664 84),(R Z7659 u64 64),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R Z269 u8 8),Z3885,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u93 Z1299 93),Z6078,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u56 Z2047 56),(R Z6770 u68 68),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u113 Z2928 113)⟩,⟨⟨Z508,(R (R Z4847 u8 8) u72 72),Z508,Z508⟩,⟨(R u84 Z1447 84),Z6258,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u44 Z2260 44),Z7029,(R u44 Z2260 44),(R u44 Z2260 44)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R Z718 u80 80),(R (R Z5211 u15 15) u79 79),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1590 93),Z6432,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z7419 u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3733,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1140,(R Z5960 u68 68),Z1140,Z1140⟩,⟨(R u109 Z1917 109),Z6612,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2754,(R Z7740 u64 64),Z2754,Z2754⟩⟩,⟨⟨Z300,(R (R Z4754 u8 8) u72 72),Z300,Z300⟩,⟨Z1343,Z6118,Z1343,Z1343⟩,⟨Z2136,(R Z6795 u68 68),Z2136,Z2136⟩,(R u124 Z2984 124)⟩,⟨⟨(R Z559 u79 79),(R (R Z4875 u8 8) u72 72),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u29 Z1483 29),(R Z6296 u80 80),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2320 109),Z7177,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z908 u17 17),(R (R Z5245 u15 15) u79 79),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R Z1656 u80 80),Z6464,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7451 u80 80),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3797,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1178,(R Z5994 u68 68),Z1178,Z1178⟩,⟨Z1960,(R Z6672 u64 64),Z1960,Z1960⟩,⟨(R u56 Z2796 56),Z7789,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R (R Z4778 u8 8) u15 15) u72 72) u79 79),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1370,(R Z6168 u64 64),Z1370,Z1370⟩,⟨(R Z2188 u108 108),(R Z6843 u68 68),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u124 Z3028 124)⟩,⟨⟨Z576,(R (R Z4928 u15 15) u79 79),Z576,Z576⟩,⟨(R u93 Z1499 93),(R Z6343 u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2337 45),(R Z7295 u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u124 Z3297 124)⟩,⟨⟨(R u84 Z969 84),(R (R Z5278 u15 15) u79 79),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1756,Z6496,Z1756,Z1756⟩,⟨(R u113 Z2554 113),(R (R Z7485 u64 64) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3531⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3857,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u56 Z1210 56),(R (R Z6027 u64 64) u68 68),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u39 Z1987 39),Z6702,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u56 Z2846 56),(R Z7841 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z489,(R (R Z4816 u8 8) u72 72),Z489,Z489⟩,⟨Z1411,Z6214,Z1411,Z1411⟩,⟨Z2235,(R (R Z6880 u64 64) u68 68),Z2235,Z2235⟩,(R u124 Z3089 124)⟩,⟨⟨Z618,(R (R Z5067 u15 15) u79 79),Z618,Z618⟩,⟨(R u93 Z1531 93),Z6386,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z7352 u64 64),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3333⟩,⟨⟨(R u84 (R Z1036 u68 68) 84),Z5433,(R u84 (R Z1036 u68 68) 84),(R u84 (R Z1036 u68 68) 84)⟩,⟨Z1818,Z6536,Z1818,Z1818⟩,⟨(R u49 Z2591 49),Z7543,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3674,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1108,Z5718,Z1108,Z1108⟩,⟨Z1847,Z6584,Z1847,Z1847⟩,⟨Z2681,(R Z7684 u64 64),Z2681,Z2681⟩⟩,⟨⟨Z282,(R (R Z4736 u8 8) u72 72),Z282,Z282⟩,⟨Z1311,Z6086,Z1311,Z1311⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z6775 u68 68),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,Z2952⟩,⟨⟨Z512,(R (R Z4852 u8 8) u72 72),Z512,Z512⟩,⟨(R u124 Z1452 124),Z6272,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2297 45),Z7042,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R Z3180 u64 64)⟩,⟨⟨Z722,(R (R Z5216 u15 15) u79 79),Z722,Z722⟩,⟨Z1606,Z6440,Z1606,Z1606⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z7430 u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3410⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3739,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1145,(R Z5968 u68 68),Z1145,Z1145⟩,⟨Z1936,Z6620,Z1936,Z1936⟩,⟨Z2777,Z7754,Z2777,Z2777⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R Z4758 u8 8) u72 72),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1353,Z6130,Z1353,Z1353⟩,⟨(R u44 Z2152 44),(R (R Z6805 u64 64) u68 68),(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u124 Z2988 124)⟩,⟨⟨(R Z563 u79 79),(R (R Z4896 u8 8) u72 72),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u93 Z1487 93),(R Z6308 u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2324 109),(R Z7194 u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3245⟩,⟨⟨(R u84 Z923 84),(R (R Z5252 u15 15) u79 79),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1723,Z6474,Z1723,Z1723⟩,⟨(R u49 Z2525 49),(R (R Z7460 u64 64) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3826,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1184,(R Z6006 u68 68),Z1184,Z1184⟩,⟨Z1966,Z6680,Z1966,Z1966⟩,⟨(R u39 Z2807 39),(R Z7795 u64 64),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z460,(R (R Z4799 u8 8) u72 72),Z460,Z460⟩,⟨Z1383,Z6182,Z1383,Z1383⟩,⟨(R u44 Z2198 44),(R Z6850 u68 68),(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u124 Z3032 124)⟩,⟨⟨(R u44 Z581 44),Z4957,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u29 Z1503 29),Z6350,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2357 109),(R Z7301 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3306⟩,⟨⟨Z980,(R (R Z5292 u15 15) u79 79),Z980,Z980⟩,⟨(R Z1762 u97 97),Z6510,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2558 113),Z7504,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3564⟩⟩,⟨⟨⟨Z194,Z3873,Z194,Z194⟩,⟨Z1229,Z6036,Z1229,Z1229⟩,⟨(R u39 Z1998 39),(R Z6712 u64 64),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u56 Z2853 56),Z7846,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z496,(R (R Z4827 u8 8) u72 72),Z496,Z496⟩,⟨Z1416,Z6226,Z1416,Z1416⟩,⟨(R Z2239 u108 108),Z6927,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5093,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1535 93),Z6402,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z7369 u64 64),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3351⟩,⟨⟨(R u84 (R Z1041 u68 68) 84),Z5464,(R u84 (R Z1041 u68 68) 84),(R u84 (R Z1041 u68 68) 84)⟩,⟨(R u44 Z1823 44),Z6548,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2605 113),Z7559,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3684,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1116,Z5752,Z1116,Z1116⟩,⟨(R Z1867 u68 68),Z6592,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u113 Z2714 113),(R Z7704 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z292,(R (R Z4741 u8 8) u72 72),Z292,Z292⟩,⟨Z1321,Z6094,Z1321,Z1321⟩,⟨(R u45 Z2090 45),(R (R Z6783 u68 68) u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,Z2971⟩,⟨⟨(R Z535 u15 15),(R (R Z4859 u8 8) u72 72),(R Z535 u15 15),(R Z535 u15 15)⟩,⟨(R u84 Z1456 84),Z6280,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2312 45),(R Z7074 u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3195⟩,⟨⟨Z796,(R (R Z5228 u15 15) u79 79),Z796,Z796⟩,⟨(R Z1628 u64 64),(R Z6448 u64 64),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2499 49),(R Z7436 u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1149,(R Z5978 u68 68),Z1149,Z1149⟩,⟨Z1943,Z6656,Z1943,Z1943⟩,⟨(R Z2781 u120 120),(R Z7762 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R (R (R Z4769 u8 8) u15 15) u72 72) u79 79),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1357,Z6146,Z1357,Z1357⟩,⟨Z2179,(R (R Z6817 u64 64) u68 68),Z2179,Z2179⟩,Z2999⟩,⟨⟨Z567,Z4908,Z567,Z567⟩,⟨(R u93 Z1491 93),(R Z6326 u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2329,(R Z7247 u64 64),Z2329,Z2329⟩,Z3259⟩,⟨⟨Z927,(R (R Z5261 u15 15) u79 79),Z927,Z927⟩,⟨(R Z1736 u33 33),Z6481,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u49 Z2530 49),(R Z7466 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3837,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1196,(R Z6014 u68 68),Z1196,Z1196⟩,⟨Z1972,Z6684,Z1972,Z1972⟩,⟨(R Z2835 u120 120),Z7810,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z472,(R (R Z4803 u8 8) u72 72),Z472,Z472⟩,⟨Z1396,Z6190,Z1396,Z1396⟩,⟨Z2209,(R Z6857 u68 68),Z2209,Z2209⟩,Z3044⟩,⟨⟨(R u44 Z585 44),Z5046,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u29 Z1507 29),Z6366,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2361 109),(R (R Z7306 u64 64) u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3318⟩,⟨⟨(R u84 Z1019 84),(R (R Z5301 u15 15) u79 79),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1789 u33 33),Z6518,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2577 49),(R Z7530 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3877,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1254,Z6050,Z1254,Z1254⟩,⟨Z2030,(R (R Z6749 u68 68) u80 80),Z2030,Z2030⟩,(R (R u56 Z2862 56) u64 64)⟩,⟨⟨Z500,(R (R Z4833 u8 8) u72 72),Z500,Z500⟩,⟨(R (R Z1437 u20 20) u60 60),Z6238,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u44 Z2244 44),Z6951,(R u44 Z2244 44),(R u44 Z2244 44)⟩,(R u124 (R Z3103 u108 108) 124)⟩,⟨⟨Z682,Z5121,Z682,Z682⟩,⟨(R u29 Z1555 29),Z6412,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2433 u79 79) u103 103),(R Z7387 u64 64),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,Z3357⟩,⟨⟨(R u93 Z1070 93),Z5514,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1828,Z6556,Z1828,Z1828⟩,⟨(R u113 Z2615 113),Z7599,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3725,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1133,Z5939,Z1133,Z1133⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6600 u64 64),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2744,(R Z7731 u64 64),Z2744,Z2744⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4749 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1327,Z6102,Z1327,Z1327⟩,⟨(R u109 Z2116 109),(R (R Z6788 u68 68) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u124 Z2976 124)⟩,⟨⟨Z542,(R (R Z4867 u8 8) u72 72),Z542,Z542⟩,⟨(R u29 Z1468 29),Z6288,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2316 109),(R Z7127 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3207⟩,⟨⟨(R (R Z904 u17 17) u20 20),(R (R Z5237 u15 15) u79 79),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R Z1632 u64 64),Z6456,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u113 Z2508 113),(R Z7444 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3455⟩⟩,⟨⟨⟨Z88,Z3765,Z88,Z88⟩,⟨Z1160,(R Z5986 u68 68),Z1160,Z1160⟩,⟨Z1950,Z6664,Z1950,Z1950⟩,⟨Z2785,(R Z7775 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R (R Z4773 u8 8) u15 15) u72 72) u79 79),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1362,Z6154,Z1362,Z1362⟩,⟨(R Z2184 u108 108),(R (R Z6838 u64 64) u68 68),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R Z3022 u60 60)⟩,⟨⟨(R u44 Z572 44),(R (R Z4923 u15 15) u79 79),(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u93 Z1495 93),(R Z6334 u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2333 45),Z7278,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u124 Z3291 124)⟩,⟨⟨(R (R Z959 u17 17) u20 20),(R (R Z5267 u15 15) u79 79),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1751,Z6488,Z1751,Z1751⟩,⟨(R u113 Z2550 113),(R Z7480 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3850,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1200,(R Z6022 u68 68),Z1200,Z1200⟩,⟨Z1976,Z6694,Z1976,Z1976⟩,⟨(R Z2839 u103 103),Z7834,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z483,(R (R Z4811 u8 8) u72 72),Z483,Z483⟩,⟨Z1407,Z6202,Z1407,Z1407⟩,⟨Z2231,(R (R Z6873 u64 64) u68 68),Z2231,Z2231⟩,(R u124 Z3082 124)⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z5062 u15 15) u79 79),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1527 93),Z6378,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2365 109),(R Z7331 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3324⟩,⟨⟨(R u84 Z1026 84),(R (R Z5312 u15 15) u79 79),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6528,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u49 Z2587 49),(R Z7538 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3589⟩⟩,⟨⟨⟨Z255,Z3881,Z255,Z255⟩,⟨(R u93 Z1286 93),Z6062,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z2035 39),(R (R Z6764 u68 68) u80 80),(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R u49 Z2895 49)⟩,⟨⟨Z504,(R (R Z4839 u8 8) u72 72),Z504,Z504⟩,⟨Z1442,Z6248,Z1442,Z1442⟩,⟨(R u44 Z2251 44),(R Z6991 u64 64),(R u44 Z2251 44),(R u44 Z2251 44)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z694,Z5150,Z694,Z694⟩,⟨(R u29 Z1568 29),Z6420,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2459 u64 64),(R Z7403 u80 80),(R Z2459 u64 64),(R Z2459 u64 64)⟩,Z3370⟩,⟨⟨(R u93 Z1083 93),Z5599,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z1832 44),Z6564,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2628,(R Z7622 u64 64),Z2628,Z2628⟩,Z3639⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32040 ok32040)
