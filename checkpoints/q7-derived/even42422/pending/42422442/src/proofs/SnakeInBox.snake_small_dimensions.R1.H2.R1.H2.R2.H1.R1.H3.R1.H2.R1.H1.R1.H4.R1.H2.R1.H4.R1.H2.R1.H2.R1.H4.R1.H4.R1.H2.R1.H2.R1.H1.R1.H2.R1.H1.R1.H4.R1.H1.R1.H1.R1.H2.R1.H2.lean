import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s23546 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 711647910458277904) (lf 57349) (lf 57349)) (node (lf 10551960982613777399822) (lf 7526983236581629083676) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12027736550504384708614) (lf 9298122895628379537484) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 9224444023324234301610)) (node (node (lf 9740205143286557491204) (lf 89620801781790) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 59926403915789) (lf 7527082316872943042590) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724033677) (lf 78074452492296) (lf 114912724033677) (lf 114912724033677)) (lf 1135041812513980596)) (node (node (lf 711647915559436422) (lf 688163) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 103915996881045) (lf 123156845821996) (lf 103915996881045) (lf 103915996881045)) (node (lf 696345) (lf 90169483231246) (lf 696345) (lf 696345)) (lf 3178761)) (node (node (lf 84023517546404981246148614) (lf 138548129792016) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1466523) (lf 8265105214304626065460) (lf 1466523) (lf 1466523)) (node (lf 1990885) (lf 127556637229126) (lf 1990885) (lf 1990885)) (lf 3522881))) (node (node (node (lf 1597587) (lf 783715955561054232) (lf 1597587) (lf 1597587)) (node (lf 10773132750418740527108) (lf 98966515908636) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4899528713) (lf 1135030259721961556) (lf 4899528713) (lf 4899528713)) (lf 139104127590573)) (node (node (lf 1006739467) (lf 11678277678) (lf 1006739467) (lf 1006739467)) (node (lf 61026049810471) (lf 1134993975837982750) (lf 61026049810471) (lf 61026049810471)) (node (lf 62127843418129) (lf 8707610875103090622472) (lf 62127843418129) (lf 62127843418129)) (lf 7986913385)) (node (node (lf 14026940559) (lf 16913031292) (lf 14026940559) (lf 14026940559)) (node (lf 65424633258023) (lf 9297969756748374245422) (lf 65424633258023) (lf 65424633258023)) (node (lf 2056415) (lf 127553281785876) (lf 2056415) (lf 2056415)) (lf 3211543)) (node (node (lf 118209782210711) (lf 6715389545532692463640) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685058205) (lf 9298077847537477845046) (lf 12685058205) (lf 12685058205)) (node (lf 7047258149) (lf 134156257230956) (lf 7047258149) (lf 7047258149)) (lf 3473755))) (node (node (node (lf 10000375941) (lf 783712101566103580) (lf 10000375941) (lf 10000375941)) (node (lf 15503646887) (lf 8265060165114212745244) (lf 15503646887) (lf 15503646887)) (node (lf 114912455614601) (lf 16845668388) (lf 114912455614601) (lf 114912455614601)) (lf 16040902830)) (node (node (lf 81000833945388945089052676) (lf 918834390481076278) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1417361) (lf 1134993975838146590) (lf 1417361) (lf 1417361)) (node (lf 7852433477) (lf 8707908112678497615880) (lf 7852433477) (lf 7852433477)) (lf 1711436585662906428)) (node (node (lf 46731190509587) (lf 7526956208386795044880) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076653869361651826838) (lf 123156980039726) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369885) (lf 101166076067876) (lf 8389369885) (lf 8389369885)) (lf 3227941)) (node (node (lf 3825410069) (lf 98966247473176) (lf 3825410069) (lf 3825410069)) (node (lf 12819292335) (lf 688192) (lf 12819292335) (lf 12819292335)) (node (lf 1892455) (lf 8781587028970692018232) (lf 1892455) (lf 1892455)) (lf 3342697))) (node (node (node (lf 9597689991) (lf 89620667564060) (lf 9597689991) (lf 9597689991)) (node (lf 1044936279761125512) (lf 1134992876326748188) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 59928820162629) (lf 2097307) (lf 59928820162629) (lf 59928820162629)) (lf 16577880243)) (node (node (lf 7527046286980976582794) (lf 123158389325888) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 64324987412517) (lf 8264961094718503436332) (lf 64324987412517) (lf 64324987412517)) (node (lf 999917328870719638) (lf 114358605185036) (lf 999917328870719638) (lf 999917328870719638)) (lf 2105568)) (node (node (lf 6641530511650192507012) (lf 8264925050528321617936) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416622745) (lf 1135006070465888308) (lf 12416622745) (lf 12416622745)) (node (lf 14967038111) (lf 114361557975096) (lf 14967038111) (lf 14967038111)) (lf 3408175)) (node (node (lf 1269907) (lf 1134990677303099416) (lf 1269907) (lf 1269907)) (node (lf 1663171) (lf 117661166649416) (lf 1663171) (lf 1663171)) (node (lf 16577781959) (lf 1153035867104346182) (lf 16577781959) (lf 16577781959)) (lf 3375485)))) (node (node (node (node (lf 1138821) (lf 89619862028304) (lf 1138821) (lf 1138821)) (node (lf 999903581552459918) (lf 8264852999531353325596) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 963880284776317062) (lf 15033172052) (lf 963880284776317062) (lf 963880284776317062)) (lf 59930564993069)) (node (node (lf 10268778631) (lf 810742501865848876) (lf 10268778631) (lf 10268778631)) (node (lf 11068532865973856059404) (lf 810734801861902366) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 130305886822541) (lf 8707538817509052563464) (lf 130305886822541) (lf 130305886822541)) (lf 974951)) (node (node (lf 783713206178758790) (lf 14362001443) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857885867424759972) (lf 1008900880974118956) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 778333) (lf 114358739402766) (lf 778333) (lf 778333)) (lf 3326217)) (node (node (lf 118207768879251) (lf 6420169582758764707864) (lf 118207768879251) (lf 118207768879251)) (node (lf 1548349) (lf 1135006070466281524) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 17181491270) (lf 1990887) (lf 1990887)) (lf 3342661))) (node (node (node (lf 2483101701) (lf 10201096216) (lf 2483101701) (lf 2483101701)) (node (lf 11611185285) (lf 819740899725983772) (lf 11611185285) (lf 11611185285)) (node (lf 44535120437257) (lf 1135024762163953750) (lf 44535120437257) (lf 44535120437257)) (lf 1067481769849749676)) (node (node (lf 13624254603) (lf 819754099167117364) (lf 13624254603) (lf 13624254603)) (node (lf 11142328850567594852366) (lf 918821191039942686) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12396716473473078755400) (lf 7674728314962298044424) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 7986815033)) (node (node (lf 14026940553) (lf 123158389325908) (lf 14026940553) (lf 14026940553)) (node (lf 101717107957927) (lf 8264961095818015064110) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728667) (lf 8707908119275567382548) (lf 1728667) (lf 1728667)) (lf 3440925)) (node (node (lf 7896026205551489900690) (lf 7895981166252251250712) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 16980091037) (lf 12214730806) (lf 16980091037) (lf 16980091037)) (node (lf 7852564549) (lf 135255903092846) (lf 7852564549) (lf 7852564549)) (lf 3408225))) (node (node (node (lf 13221666949) (lf 918823944650850332) (lf 13221666949) (lf 13221666949)) (node (lf 1515687) (lf 117658213859356) (lf 1515687) (lf 1515687)) (node (lf 128107132035209) (lf 16845930564) (lf 128107132035209) (lf 128107132035209)) (lf 62129722695761)) (node (node (lf 95118293049483) (lf 963870386754863158) (lf 95118293049483) (lf 95118293049483)) (node (lf 3557187603) (lf 8264925065921484406828) (lf 3557187603) (lf 3557187603)) (node (lf 1761367) (lf 9003074032256896827400) (lf 1761367) (lf 1761367)) (lf 141304224719037)) (node (node (lf 29139004465157) (lf 85771570872336) (lf 29139004465157) (lf 29139004465157)) (node (lf 31339772813337) (lf 1008901980485746734) (lf 31339772813337) (lf 31339772813337)) (node (lf 16980353229) (lf 135250937036836) (lf 16980353229) (lf 16980353229)) (lf 3162407)) (node (node (lf 101715094462601) (lf 819738699360550936) (lf 101715094462601) (lf 101715094462601)) (node (lf 1441187619047702584) (lf 16912449600) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7986864231) (lf 1153056756886061112) (lf 7986864231) (lf 7986864231)) (lf 3408241))) (node (node (node (lf 11208351879) (lf 783715955963707422) (lf 11208351879) (lf 11208351879)) (node (lf 11611234443) (lf 7527046288075924013086) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947140) (lf 891820488761327684) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 68727329415221)) (node (node (lf 17043571204107) (lf 13422362691) (lf 17043571204107) (lf 17043571204107)) (node (lf 64324987297813) (lf 1008900880973955116) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510272597) (lf 134149814779916) (lf 6510272597) (lf 6510272597)) (lf 3195139)) (node (node (lf 810733704834072708) (lf 100065222246416) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 499755) (lf 918833285667848244) (lf 499755) (lf 499755)) (node (lf 141302345490641) (lf 134152767569976) (lf 141302345490641) (lf 141302345490641)) (lf 3359031)) (node (node (lf 10478164980977407000588) (lf 7896125281440327368728) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 55531042086981) (lf 963880278936961096) (lf 55531042086981) (lf 55531042086981)) (node (lf 1908841) (lf 1153056757825585222) (lf 1908841) (lf 1908841)) (lf 3473789)))) (node (node (node (node (lf 1138823) (lf 1008913528579162128) (lf 1138823) (lf 1138823)) (node (lf 319523) (lf 94568469331996) (lf 319523) (lf 319523)) (node (lf 1646665) (lf 14362214486) (lf 1646665) (lf 1646665)) (lf 68727060930605)) (node (node (lf 10268778629) (lf 94568939421740) (lf 10268778629) (lf 10268778629)) (node (lf 130303739125901) (lf 819741999237611550) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898132620) (lf 108860778528776) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7986667575)) (node (node (lf 44531361898505) (lf 15033720928) (lf 44531361898505) (lf 44531361898505)) (node (lf 9002857885867424645268) (lf 963864885774172204) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 778267) (lf 134149948997646) (lf 778267) (lf 778267)) (lf 3375377)) (node (node (lf 100615582834823) (lf 6346391613663047041048) (lf 100615582834823) (lf 100615582834823)) (node (lf 8389140541) (lf 963870381587300406) (lf 8389140541) (lf 8389140541)) (node (lf 1925315) (lf 135253889826896) (lf 1925315) (lf 1925315)) (lf 3293511))) (node (node (node (lf 4630618117) (lf 1008913529116033048) (lf 4630618117) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 10469507100) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047094345) (lf 1044920334828765192) (lf 7047094345) (lf 7047094345)) (lf 7584211051)) (node (node (lf 24740957888523) (lf 12080144436) (lf 24740957888523) (lf 24740957888523)) (node (lf 16040452263) (lf 10603888670) (lf 16040452263) (lf 16040452263)) (node (lf 123709085524113) (lf 1153029265873731592) (lf 123709085524113) (lf 123709085524113)) (lf 958521)) (node (node (lf 3422724115) (lf 1135024764781297750) (lf 3422724115) (lf 3422724115)) (node (lf 135801968418983) (lf 1008901980485582894) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510321741) (lf 108861718052886) (lf 6510321741) (lf 6510321741)) (lf 3359007)) (node (node (lf 1253401) (lf 6715398552731947221016) (lf 1253401) (lf 1253401)) (node (lf 4362592287) (lf 8265105215404137693238) (lf 4362592287) (lf 4362592287)) (node (lf 16443580645) (lf 17181884534) (lf 16443580645) (lf 16443580645)) (lf 3162467))) (node (node (node (lf 1543577607) (lf 89620667334684) (lf 1543577607) (lf 1543577607)) (node (lf 1515685) (lf 963856087936303132) (lf 1515685) (lf 1515685)) (node (lf 1044949476249747592) (lf 16846225512) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 1657386792527921232)) (node (node (lf 95118293082253) (lf 109962102112320) (lf 95118293082253) (lf 95118293082253)) (node (lf 12148170899) (lf 98967589650476) (lf 12148170899) (lf 12148170899)) (node (lf 65426780905495) (lf 78074720927756) (lf 65426780905495) (lf 65426780905495)) (lf 210014640652382)) (node (node (lf 83418980840614172431630340) (lf 86871082516496) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825655833) (lf 9298167915131978907694) (lf 3825655833) (lf 3825655833)) (node (lf 6510338135) (lf 114360350015526) (lf 6510338135) (lf 6510338135)) (lf 3309863)) (node (node (lf 101165338640532) (lf 7896026202248525037592) (lf 101165338640532) (lf 101165338640532)) (node (lf 175926223028280) (lf 138546787287104) (lf 175926223028280) (lf 175926223028280)) (node (lf 7986798631) (lf 8781541999571487998020) (lf 7986798631) (lf 7986798631)) (lf 3391859))) (node (node (node (lf 13356032135) (lf 918823944785068062) (lf 13356032135) (lf 13356032135)) (node (lf 15771984011) (lf 8264916051025648255006) (lf 15771984011) (lf 15771984011)) (node (lf 100344827939109294114897932) (lf 1130533261996294212) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 68727329169461)) (node (node (lf 25840603750407) (lf 13691805772) (lf 25840603750407) (lf 25840603750407)) (node (lf 101716973740181) (lf 7896107278036934131756) (lf 101716973740181) (lf 101716973740181)) (node (lf 794711) (lf 7305793435686459179020) (lf 794711) (lf 794711)) (lf 3293443)) (node (node (lf 17044108140551) (lf 1008885487811166224) (lf 17044108140551) (lf 17044108140551)) (node (lf 11584834534455200006170) (lf 9298077846437966217268) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 140752589668572) (lf 114362363281476) (lf 140752589668572) (lf 140752589668572)) (lf 3391803)) (node (node (lf 846763051944411276) (lf 123155503644696) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 112713432342661) (lf 123158993305676) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638257865) (lf 8781713156148537688168) (lf 15638257865) (lf 15638257865)) (lf 3383707)))) (node (node (node (node (lf 1204363) (lf 734172511369134104) (lf 1204363) (lf 1204363)) (node (lf 1368227) (lf 9297933718055750565916) (lf 1368227) (lf 1368227)) (node (lf 5436416071) (lf 16912449648) (lf 5436416071) (lf 5436416071)) (lf 68726792233005)) (node (node (lf 110511187435657) (lf 1135001675037114412) (lf 110511187435657) (lf 110511187435657)) (node (lf 15906218125) (lf 10603724830) (lf 15906218125) (lf 15906218125)) (node (lf 53331750395977) (lf 130851011411976) (lf 53331750395977) (lf 53331750395977)) (lf 135805928259766)) (node (node (lf 79724190736521) (lf 917571) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339772698647) (lf 6715425586424339398702) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810643) (lf 8781695092272004923406) (lf 1810643) (lf 1810643)) (lf 3522833)) (node (node (lf 118208171532435) (lf 86871619387416) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094009373) (lf 112162400469046) (lf 4094009373) (lf 4094009373)) (node (lf 8929278100447367282850) (lf 134155988795496) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490125))) (node (node (node (lf 9463472261) (lf 734173611149213724) (lf 9463472261) (lf 9463472261)) (node (lf 10847144907794593103878) (lf 109961632350236) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912455614661) (lf 16845471756) (lf 114912455614661) (lf 114912455614661)) (lf 16040935654)) (node (node (lf 42334217707533) (lf 1008913530995081268) (lf 42334217707533) (lf 42334217707533)) (node (lf 8781505959233624260750) (lf 138549069316126) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839167571) (lf 1153030365385375752) (lf 5839167571) (lf 5839167571)) (lf 2056435)) (node (node (lf 14161207443) (lf 6420151563962208682000) (lf 14161207443) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 918829987132964910) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389369941) (lf 135249997512726) (lf 8389369941) (lf 8389369941)) (lf 3490079)) (node (node (lf 1677910025) (lf 95667712540696) (lf 1677910025) (lf 1677910025)) (node (lf 516151) (lf 13422362688) (lf 516151) (lf 516151)) (node (lf 15906676901) (lf 8560172046994641551398) (lf 15906676901) (lf 15906676901)) (lf 3342691))) (node (node (node (lf 2617368583) (lf 963859940924637212) (lf 2617368583) (lf 2617368583)) (node (lf 1515657) (lf 8265105201110486532124) (lf 1515657) (lf 1515657)) (node (lf 13758980235) (lf 16375832692) (lf 13758980235) (lf 13758980235)) (lf 16577896691)) (node (node (lf 112711552966797) (lf 548928) (lf 112711552966797) (lf 112711552966797)) (node (lf 8929043885775664726162) (lf 7527091331768779194412) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804653068487) (lf 91268860657676) (lf 135804653068487) (lf 135804653068487)) (lf 17249042656)) (node (node (lf 86321931657349) (lf 774698306382430224) (lf 86321931657349) (lf 86321931657349)) (node (lf 4362543129) (lf 8264961099116549947444) (lf 4362543129) (lf 4362543129)) (node (lf 6376054815) (lf 135251071254566) (lf 6376054815) (lf 6376054815)) (lf 3440941)) (node (node (lf 237595) (lf 918817891968090136) (lf 237595) (lf 237595)) (node (lf 614467) (lf 1135030259721961536) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 8707908145663846449220) (lf 15638257863) (lf 15638257863)) (lf 3424633))) (node (node (node (lf 40133852274697) (lf 89620801552414) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926403964965) (lf 7527055295275178770462) (lf 59926403964965) (lf 59926403964965)) (node (lf 112713566560397) (lf 1130533264412213352) (lf 112713566560397) (lf 112713566560397)) (lf 138554908754148)) (node (node (lf 96217938927759) (lf 1008918473160097859) (lf 96217938927759) (lf 96217938927759)) (node (lf 103916265447573) (lf 7896125292435443646508) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510256201) (lf 8560226075896518934540) (lf 6510256201) (lf 6510256201)) (lf 3482023)) (node (node (lf 30238650327059) (lf 9664364560) (lf 30238650327059) (lf 30238650327059)) (node (lf 1564851) (lf 12080513076) (lf 1564851) (lf 1564851)) (node (lf 843877) (lf 134153572876356) (lf 843877) (lf 843877)) (lf 3408193)) (node (node (lf 8117414155484147122316) (lf 1134990677303263256) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1026930679425286276) (lf 1008918473160163404) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040960235) (lf 1153056760107286632) (lf 16040960235) (lf 16040960235)) (lf 3506559))))) (node (node (node (node (node (lf 155655) (lf 10939924496) (lf 155655) (lf 155655)) (node (lf 855771350710796430) (lf 86871887822876) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 127008023060679) (lf 1008918474234003532) (lf 127008023060679) (lf 127008023060679)) (lf 1941613)) (node (node (lf 9740205143287027277830) (lf 1134996726899245086) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11068316684945203691532) (lf 98966650126366) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 130306155323533) (lf 81372987424776) (lf 130306155323533) (lf 130306155323533)) (lf 138554908639412)) (node (node (lf 783705509597364358) (lf 1335380) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 134702859460757) (lf 11543642156) (lf 134702859460757) (lf 134702859460757)) (node (lf 794697) (lf 91268994875406) (lf 794697) (lf 794697)) (lf 3211529)) (node (node (lf 84023517546408279848181766) (lf 1008885487811330064) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1400987) (lf 963869283820683316) (lf 1400987) (lf 1400987)) (node (lf 1876163) (lf 129755660517446) (lf 1876163) (lf 1876163)) (lf 3547567))) (node (node (node (lf 7158066364012550996100) (lf 810737553325326360) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773348923200854310916) (lf 7896017197248293535772) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259986953) (lf 138546787516500) (lf 57729259986953) (lf 57729259986953)) (lf 139104127393965)) (node (node (lf 2885787659) (lf 11677491246) (lf 2885787659) (lf 2885787659)) (node (lf 34637770711055) (lf 7527172388865490616350) (lf 34637770711055) (lf 34637770711055)) (node (lf 53331750363153) (lf 1153012773199069192) (lf 53331750363153) (lf 53331750363153)) (lf 974965)) (node (node (lf 9731940489) (lf 117658683621460) (lf 9731940489) (lf 9731940489)) (node (lf 65424633159703) (lf 819750793988456494) (lf 65424633159703) (lf 65424633159703)) (node (lf 1826971) (lf 134150351650836) (lf 1826971) (lf 1826971)) (lf 3277079)) (node (node (lf 118209782145159) (lf 774702703086764056) (lf 118209782145159) (lf 118209782145159)) (node (lf 16980091061) (lf 12214501430) (lf 16980091061) (lf 16980091061)) (node (lf 7852630117) (lf 135255768875116) (lf 7852630117) (lf 7852630117)) (lf 3539291))) (node (node (node (lf 11074117765) (lf 810737553593761820) (lf 11074117765) (lf 11074117765)) (node (lf 100617059360903) (lf 918820093407363100) (lf 100617059360903) (lf 100617059360903)) (node (lf 128106595147913) (lf 12348489755) (lf 128106595147913) (lf 128106595147913)) (lf 62129856946281)) (node (node (lf 81000834017446539126980612) (lf 12215148598) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11678351504) (lf 1008893185466564638) (lf 11678351504) (lf 11678351504)) (node (lf 5704818709) (lf 8781695088973470040072) (lf 5704818709) (lf 5704818709)) (lf 1711436585126035516)) (node (node (lf 29139004497941) (lf 83572547584016) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653868811560468630) (lf 11677859886) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305037) (lf 127554355527716) (lf 15101305037) (lf 15101305037)) (lf 3260709)) (node (node (lf 3825410057) (lf 810731501447970840) (lf 3825410057) (lf 3825410057)) (node (lf 12819292319) (lf 14362001472) (lf 12819292319) (lf 12819292319)) (node (lf 7449944167) (lf 9003056044246666379320) (lf 7449944167) (lf 7449944167)) (lf 3244399))) (node (node (node (lf 10134560903) (lf 1134992876326379548) (lf 10134560903) (lf 10134560903)) (node (lf 1400875) (lf 6715389548831227346974) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 2097403) (lf 44535388872717) (lf 44535388872717)) (lf 9224480056519836713138)) (node (node (lf 7527046286980775231620) (lf 10939662400) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 33538930286629) (lf 9297978762848117375020) (lf 33538930286629) (lf 33538930286629)) (node (lf 1108007568553951382) (lf 127552744914956) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 17249042656)) (node (node (lf 702645114753925252) (lf 7379508356586416799760) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 101717040857240) (lf 109963242962996) (lf 101717040857240) (lf 101717040857240)) (node (lf 1843297) (lf 127555697705016) (lf 1843297) (lf 1843297)) (lf 3457327)) (node (node (lf 1269899) (lf 109961363914776) (lf 1269899) (lf 1269899)) (node (lf 1728707) (lf 123158724870216) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 8707908146763358076998) (lf 16577781927) (lf 16577781927)) (lf 3391869)))) (node (node (node (node (lf 1204357) (lf 79170474893328) (lf 1204357) (lf 1204357)) (node (lf 8191210140077751713934) (lf 711654510547943452) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1035937878814244998) (lf 917588) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 62129722662989)) (node (node (lf 110511187370119) (lf 94568939257900) (lf 110511187370119) (lf 110511187370119)) (node (lf 11068532865973856010252) (lf 9297969747952281223198) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8707854109071898132676) (lf 90169080578056) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 974935)) (node (node (lf 1187857) (lf 14362632278) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424759956) (lf 94565516869676) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 761931) (lf 127552879132686) (lf 761931) (lf 761931)) (lf 3244301)) (node (node (lf 87421443301511) (lf 7526974227183351070744) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362575925) (lf 900819985864589366) (lf 4362575925) (lf 4362575925)) (node (lf 1892547) (lf 127557308317776) (lf 1892547) (lf 1892547)) (lf 3162439))) (node (node (node (lf 4630585349) (lf 13087473688) (lf 4630585349) (lf 4630585349)) (node (lf 12148056197) (lf 7896026204447548293148) (lf 12148056197) (lf 12148056197)) (node (lf 7047028805) (lf 1135030259722092640) (lf 7047028805) (lf 7047028805)) (lf 1135037413930401964)) (node (node (lf 11476787339) (lf 98966985769012) (lf 11476787339) (lf 11476787339)) (node (lf 11745452175) (lf 7896125284738862252062) (lf 11745452175) (lf 11745452175)) (node (lf 123709085556937) (lf 8560172030501967134728) (lf 123709085556937) (lf 123709085556937)) (lf 974905)) (node (node (lf 936828446616682632) (lf 13087146068) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 135802102669491) (lf 900815587818078254) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956932425629850) (lf 9076870022348193775636) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3473693)) (node (node (lf 7896026202252887867526) (lf 8264916047727113371672) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564735) (lf 138550679928886) (lf 1564735) (lf 1564735)) (node (lf 7852564517) (lf 17181818990) (lf 7852564517) (lf 7852564517)) (lf 3490145))) (node (node (node (lf 13221798021) (lf 10940022812) (lf 13221798021) (lf 13221798021)) (node (lf 1368201) (lf 123155772080156) (lf 1368201) (lf 1368201)) (node (lf 1044949476249747652) (lf 13288824902) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 1657386792662171752)) (node (node (lf 112710479093899) (lf 963870381587324982) (lf 112710479093899) (lf 112710479093899)) (node (lf 7717953587) (lf 810742495222071340) (lf 7717953587) (lf 7717953587)) (node (lf 7986667591) (lf 1153051256106614792) (lf 7986667591) (lf 7986667591)) (lf 9445872513900345000124)) (node (node (lf 46731190509573) (lf 6641539514444890226704) (lf 46731190509573) (lf 46731190509573)) (node (lf 3825655861) (lf 8265105211006091182126) (lf 3825655861) (lf 3825655861)) (node (lf 14832738461) (lf 17181212708) (lf 14832738461) (lf 14832738461)) (lf 3211559)) (node (node (lf 101715094446217) (lf 7379517368183718068248) (lf 101715094446217) (lf 101715094446217)) (node (lf 1441187619047702584) (lf 117653516222528) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7449927751) (lf 7674737355146901635140) (lf 7449927751) (lf 7449927751)) (lf 3457393))) (node (node (node (lf 13355835527) (lf 810737553727979550) (lf 13355835527) (lf 13355835527)) (node (lf 15772000427) (lf 94568603549726) (lf 15772000427) (lf 15772000427)) (node (lf 100344237589254090412032012) (lf 1130512371275055172) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 8389566549)) (node (node (lf 17043571204103) (lf 13423370312) (lf 17043571204103) (lf 17043571204103)) (node (lf 93091568025198314593337380) (lf 94565516705836) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839167561) (lf 135249326424076) (lf 5839167561) (lf 5839167561)) (lf 3219847)) (node (node (lf 810733705035423876) (lf 819734302656217104) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 516147) (lf 7896125296833490157620) (lf 516147) (lf 516147)) (node (lf 141302345474257) (lf 135252279214136) (lf 141302345474257) (lf 141302345474257)) (lf 3408183)) (node (node (lf 10478164998020038606868) (lf 8265060162915189489688) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 46734412128261) (lf 9298167929425630068808) (lf 46734412128261) (lf 46734412128261)) (node (lf 7584161893) (lf 8707908152260916215888) (lf 7584161893) (lf 7584161893)) (lf 3506557)))) (node (node (node (node (lf 1204359) (lf 89619862257680) (lf 1204359) (lf 1204359)) (node (lf 352291) (lf 7895981168451274506268) (lf 352291) (lf 352291)) (node (lf 4899528773) (lf 138552827412566) (lf 4899528773) (lf 4899528773)) (lf 62129722466349)) (node (node (lf 110511187370117) (lf 1008900885470511148) (lf 110511187370117) (lf 110511187370117)) (node (lf 11611185293) (lf 8264961087021922041886) (lf 11611185293) (lf 11611185293)) (node (lf 8707854107422429315212) (lf 114358336749576) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 135805995245751)) (node (node (lf 44531361882121) (lf 15033172035) (lf 44531361882121) (lf 44531361882121)) (node (lf 1499191) (lf 9298122878036193493036) (lf 1499191) (lf 1499191)) (node (lf 680011) (lf 135249460641806) (lf 680011) (lf 680011)) (lf 3408145)) (node (node (lf 118207768879239) (lf 6420178589958019465240) (lf 118207768879239) (lf 118207768879239)) (node (lf 4094074925) (lf 1008906378532094006) (lf 4094074925) (lf 4094074925)) (node (lf 1925283) (lf 17181573200) (lf 1925283) (lf 1925283)) (lf 3342663))) (node (node (node (lf 2483200005) (lf 89620399128600) (lf 2483200005) (lf 2483200005)) (node (lf 1368103) (lf 1008892084880932892) (lf 1368103) (lf 1368103)) (node (lf 5436416009) (lf 1130533257969762312) (lf 5436416009) (lf 5436416009)) (lf 7584211047)) (node (node (lf 42332338626565) (lf 98966985932852) (lf 42332338626565) (lf 42332338626565)) (node (lf 12819226767) (lf 117658348077086) (lf 12819226767) (lf 12819226767)) (node (lf 114912656949392) (lf 7674737322161552801800) (lf 114912656949392) (lf 114912656949392)) (lf 860217)) (node (node (lf 10134659219) (lf 123152819290147) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322663) (lf 7527172397661583638574) (lf 135802505322663) (lf 135802505322663)) (node (lf 8389402717) (lf 127553416003606) (lf 8389402717) (lf 8389402717)) (lf 3408159)) (node (node (lf 13745439023113) (lf 783709902341521432) (lf 13745439023113) (lf 13745439023113)) (node (lf 532543) (lf 963870383332311094) (lf 532543) (lf 532543)) (node (lf 15638241477) (lf 8781695104366632828964) (lf 15638241477) (lf 15638241477)) (lf 3195235))) (node (node (node (lf 2617319431) (lf 85767544659996) (lf 2617319431) (lf 2617319431)) (node (lf 1351817) (lf 1008892084881096732) (lf 1351817) (lf 1351817)) (node (lf 1044949476249731208) (lf 15838961772) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 7986913395)) (node (node (lf 112710479126669) (lf 112161125400640) (lf 112710479126669) (lf 112710479126669)) (node (lf 16308936883) (lf 8264952087519248678956) (lf 16308936883) (lf 16308936883)) (node (lf 135804116164807) (lf 81373255860236) (lf 135804116164807) (lf 135804116164807)) (lf 210014640652350)) (node (node (lf 86321931657363) (lf 711647911599128592) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737953542169) (lf 100067638165556) (lf 35737953542169) (lf 35737953542169)) (node (lf 794719) (lf 127554489745446) (lf 794719) (lf 794719)) (lf 3326247)) (node (node (lf 828746454143238280) (lf 8264961083723387158552) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 175926223011896) (lf 1008923970718318656) (lf 175926223011896) (lf 175926223011896)) (node (lf 6912794663) (lf 1153030369411907652) (lf 6912794663) (lf 6912794663)) (lf 3539315))) (node (node (node (lf 7305658333200028598407) (lf 10940039198) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8633859947400709554314) (lf 774706004842872862) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724082885) (lf 1044943975603830854) (lf 114912724082885) (lf 114912724082885)) (lf 112434676543674628493180980)) (node (node (lf 9961448974183116652550) (lf 112161125466188) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 134702591025331) (lf 9298059827641410191404) (lf 134702591025331) (lf 134702591025331)) (node (lf 712777) (lf 7674728317161321299980) (lf 712777) (lf 712777)) (lf 3350935)) (node (node (lf 30238650343447) (lf 109960827043856) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564861) (lf 12080283700) (lf 1564861) (lf 1564861)) (node (lf 1153045214564942032) (lf 127556503011396) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3522875)) (node (node (lf 990878240020267148) (lf 10201464856) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1026932878649893058) (lf 13691125836) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15638241481) (lf 9003074085033454960744) (lf 15638241481) (lf 15638241481)) (lf 3408255)))) (node (node (node (node (lf 1335435) (lf 702645109250031640) (lf 1335435) (lf 1335435)) (node (lf 1400995) (lf 95667980976156) (lf 1400995) (lf 1400995)) (node (lf 57729796874311) (lf 117655261069396) (lf 57729796874311) (lf 57729796874311)) (lf 139104127639757)) (node (node (lf 13490069641) (lf 810743601377476654) (lf 13490069641) (lf 13490069641)) (node (lf 8707709974640019669132) (lf 86867056263198) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843418185) (lf 134149546344456) (lf 62127843418185) (lf 62127843418185)) (lf 135805928128694)) (node (node (lf 9731956877) (lf 1597552) (lf 9731956877) (lf 9731956877)) (node (lf 65424767508519) (lf 98967723868206) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810635) (lf 82473304375316) (lf 1810635) (lf 1810635)) (lf 3178773)) (node (node (lf 118209782145171) (lf 711652309645639704) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389107757) (lf 918834385179476022) (lf 8389107757) (lf 8389107757)) (node (lf 1876069) (lf 135255500439656) (lf 1876069) (lf 1876069)) (lf 3539277))) (node (node (node (lf 10000343173) (lf 711654507528044572) (lf 10000343173) (lf 10000343173)) (node (lf 10847144912192639614982) (lf 112160655638556) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128106595147973) (lf 10403037198) (lf 128106595147973) (lf 128106595147973)) (lf 131407344877742)) (node (node (lf 24740957888517) (lf 98966986162228) (lf 24740957888517) (lf 24740957888517)) (node (lf 1433773) (lf 963857187447930910) (lf 1433773) (lf 1433773)) (node (lf 16309215443) (lf 8560226073697495678984) (lf 16309215443) (lf 16309215443)) (lf 2056427)) (node (node (lf 7748434236364146507923) (lf 6641512492847125954576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 8265060175009817395246) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241820701) (lf 17181098006) (lf 6241820701) (lf 6241820701)) (lf 3522847)) (node (node (lf 3825410071) (lf 783709903683698712) (lf 3825410071) (lf 3825410071)) (node (lf 4228243487) (lf 13690830912) (lf 4228243487) (lf 4228243487)) (node (lf 16443547845) (lf 8707908129171172032550) (lf 16443547845) (lf 16443547845)) (lf 3178857))) (node (node (node (lf 2617434119) (lf 963856087936163868) (lf 2617434119) (lf 2617434119)) (node (lf 1908921) (lf 963856089681149980) (lf 1908921) (lf 1908921)) (node (lf 15772246155) (lf 16846323828) (lf 15772246155) (lf 15772246155)) (lf 16443662547)) (node (node (lf 6346382602072256233604) (lf 10939433024) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1482805) (lf 100067101294636) (lf 1482805) (lf 1482805)) (node (lf 122609976533143) (lf 101164465455116) (lf 122609976533143) (lf 122609976533143)) (lf 2105596)) (node (node (lf 99516339658901) (lf 7379481334988652527632) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416639157) (lf 12080119860) (lf 12416639157) (lf 12416639157)) (node (lf 778271) (lf 17181229094) (lf 778271) (lf 778271)) (lf 3457325)) (node (node (lf 253979) (lf 10201071640) (lf 253979) (lf 253979)) (node (lf 680003) (lf 138546787516480) (lf 680003) (lf 680003)) (node (lf 15638257831) (lf 8781695121958818873412) (lf 15638257831) (lf 15638257831)) (lf 3449251))) (node (node (node (lf 9739988966106397196292) (lf 86867056287774) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 59926403964941) (lf 95668115193886) (lf 59926403964941) (lf 59926403964941)) (node (lf 130305886871693) (lf 140753058881640) (lf 130305886871693) (lf 130305886871693)) (lf 1135041812513980596)) (node (node (lf 96217938911371) (lf 112161125695564) (lf 96217938911371) (lf 96217938911371)) (node (lf 101716973625493) (lf 8265060173910305767468) (lf 101716973625493) (lf 101716973625493)) (node (lf 794709) (lf 8781695091172493295628) (lf 794709) (lf 794709)) (lf 3514795)) (node (node (lf 47832447049751) (lf 117657408552976) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564843) (lf 138550545711156) (lf 1564843) (lf 1564843)) (node (lf 106994141370981130044981282) (lf 135253084520516) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440961)) (node (node (lf 1302559) (lf 8265105198911463276568) (lf 1302559) (lf 1302559)) (node (lf 1026932878448541828) (lf 1135019264605585484) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906726091) (lf 9076897093423981297774) (lf 15906726091) (lf 15906726091)) (lf 3539327))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9664225296) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 999886538786652302) (lf 711654508668895260) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 118210990497927) (lf 9298167931624653324364) (lf 118210990497927) (lf 118210990497927)) (lf 68726792478797)) (node (node (lf 9740205143287027277828) (lf 1134993975838007326) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 11068532865973856059428) (lf 810734799982854174) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 130306960629957) (lf 8707529810309797806088) (lf 130306960629957) (lf 130306960629957)) (lf 2023543)) (node (node (lf 783713206245908618) (lf 688195) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 134702322458773) (lf 138550008840236) (lf 134702322458773) (lf 134702322458773)) (node (lf 794649) (lf 101164599672846) (lf 794649) (lf 794649)) (lf 3260681)) (node (node (lf 87421443301523) (lf 9298167898639304491024) (lf 87421443301523) (lf 87421443301523)) (node (lf 2056363) (lf 1008905280094470196) (lf 2056363) (lf 2056363)) (node (lf 1876131) (lf 130855172161606) (lf 1876131) (lf 1876131)) (lf 3178821))) (node (node (node (lf 872488965) (lf 819744752580083736) (lf 872488965) (lf 872488965)) (node (lf 10773348927598900822020) (lf 8264952078723155656732) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5436416069) (lf 1008923971792142422) (lf 5436416069) (lf 5436416069)) (lf 1135037413930598604)) (node (node (lf 9597722763) (lf 1008901984982138926) (lf 9597722763) (lf 9597722763)) (node (lf 61026049777679) (lf 109961766567966) (lf 61026049777679) (lf 61026049777679)) (node (lf 62127843385361) (lf 8781478916191355863048) (lf 62127843385361) (lf 62127843385361)) (lf 7986913337)) (node (node (lf 114908697043081) (lf 117653516222531) (lf 114908697043081) (lf 114908697043081)) (node (lf 93696104730989123407855654) (lf 100067235512366) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728715) (lf 135249863294996) (lf 1728715) (lf 1728715)) (lf 3375389)) (node (node (lf 6715326495144419672198) (lf 7527046284777389129752) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12684992669) (lf 117659958689846) (lf 12684992669) (lf 12684992669)) (node (lf 7315693637) (lf 17181802604) (lf 7315693637) (lf 7315693637)) (lf 3318163))) (node (node (node (lf 13221601413) (lf 819740898585133084) (lf 13221601413) (lf 13221601413)) (node (lf 127005875364007) (lf 9298077833243826683932) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107132035269) (lf 16845832248) (lf 128107132035269) (lf 128107132035269)) (lf 62129856946257)) (node (node (lf 86321394720907) (lf 12214362166) (lf 86321394720907) (lf 86321394720907)) (node (lf 1466419) (lf 1134993975838375966) (lf 1466419) (lf 1466419)) (node (lf 7852433429) (lf 1153049057083326472) (lf 7852433429) (lf 7852433429)) (lf 14020088509751603462204)) (node (node (lf 46731190542357) (lf 684626313834856464) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515577) (lf 138550143057966) (lf 1515577) (lf 1515577)) (node (lf 16980386013) (lf 130852890460196) (lf 16980386013) (lf 16980386013)) (lf 3309861)) (node (node (lf 84122774184073) (lf 8264952076524132401176) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819226783) (lf 15033172032) (lf 12819226783) (lf 12819226783)) (node (lf 7047274567) (lf 9076843020541638803512) (lf 7047274567) (lf 7047274567)) (lf 3285391))) (node (node (node (lf 13355786375) (lf 1135014318951071772) (lf 13355786375) (lf 13355786375)) (node (lf 3154485291) (lf 774706001621647390) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162573) (lf 1071947981182058534) (lf 59928820162573) (lf 59928820162573)) (lf 2007157)) (node (node (lf 7527046286980976582788) (lf 138549404860480) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 31339638464533) (lf 918828887084367916) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108003719927611542) (lf 129751768203276) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3162371)) (node (node (lf 810733705035423890) (lf 98965710602256) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 516157) (lf 900818887158333492) (lf 516157) (lf 516157)) (node (lf 6510321745) (lf 129754720993336) (lf 6510321745) (lf 6510321745)) (lf 3391797)) (node (node (lf 1286173) (lf 112160387203096) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 13422690376) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 1153049061244076102) (lf 15503777959) (lf 15503777959)) (lf 3416479)))) (node (node (node (node (lf 1335429) (lf 107212048072720) (lf 1335429) (lf 1335429)) (node (lf 1335331) (lf 6641602571436743295004) (lf 1335331) (lf 1335331)) (node (lf 8486466154191170060422) (lf 16912449620) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 62129722662957)) (node (node (lf 13490004103) (lf 918828892922937388) (lf 13490004103) (lf 13490004103)) (node (lf 11611234445) (lf 7527091324072197799966) (lf 11611234445) (lf 11611234445)) (node (lf 8117504253868195217548) (lf 101164197019656) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 974903)) (node (node (lf 9346855575561) (lf 14362001475) (lf 9346855575561) (lf 9346855575561)) (node (lf 9002839869819446395028) (lf 1135001672419541036) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 761883) (lf 129751902421006) (lf 761883) (lf 761883)) (lf 3162383)) (node (node (lf 100615985504407) (lf 85772107743256) (lf 100615985504407) (lf 100615985504407)) (node (lf 4362575917) (lf 12214337590) (lf 4362575917) (lf 4362575917)) (node (lf 1892515) (lf 130855843250256) (lf 1892515) (lf 1892515)) (lf 3211591))) (node (node (node (lf 1409392645) (lf 89620398899224) (lf 1409392645) (lf 1409392645)) (node (lf 15369412773) (lf 8264961085922410414108) (lf 15369412773) (lf 15369412773)) (node (lf 4899512329) (lf 10402988040) (lf 4899512329) (lf 4899512329)) (lf 1135037413527748780)) (node (node (lf 7453250302387237781643) (lf 918833290969448500) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040452267) (lf 918821192918990878) (lf 16040452267) (lf 16040452267)) (node (lf 114912724066449) (lf 8707745983091911983112) (lf 114912724066449) (lf 114912724066449)) (lf 958569)) (node (node (lf 1204243) (lf 138549404860500) (lf 1204243) (lf 1204243)) (node (lf 135802505339063) (lf 11677466670) (lf 135802505339063) (lf 135802505339063)) (node (lf 1810525) (lf 91269531746326) (lf 1810525) (lf 1810525)) (lf 3490077)) (node (node (lf 7896026205551489900678) (lf 9297933715856727310360) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4362592311) (lf 963870381587464246) (lf 4362592311) (lf 4362592311)) (node (lf 6778560549) (lf 135256305746036) (lf 6778560549) (lf 6778560549)) (lf 3514795))) (node (node (node (lf 1105927) (lf 10469531676) (lf 1105927) (lf 1105927)) (node (lf 1908903) (lf 10469900316) (lf 1908903) (lf 1908903)) (node (lf 936859236700815496) (lf 16845946950) (lf 936859236700815496) (lf 936859236700815496)) (lf 1657386792662171728)) (node (node (lf 86321394720901) (lf 1135007172595253302) (lf 86321394720901) (lf 86321394720901)) (node (lf 7717937171) (lf 7379508371979579588652) (lf 7717937171) (lf 7717937171)) (node (lf 5839052823) (lf 9076870015751124008968) (lf 5839052823) (lf 5839052823)) (lf 9445872513899808129212)) (node (node (lf 46732801187861) (lf 711647910256951312) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953558553) (lf 9298122879135705120814) (lf 35737953558553) (lf 35737953558553)) (node (lf 16980353181) (lf 101166210285606) (lf 16980353181) (lf 16980353181)) (lf 3227943)) (node (node (lf 828746454143238280) (lf 7527091320773662916632) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1441187619047702584) (lf 123151745450048) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7449927719) (lf 8560181070686570725444) (lf 7449927719) (lf 7449927719)) (lf 3482023))) (node (node (node (lf 11208417415) (lf 819744752982736926) (lf 11208417415) (lf 11208417415)) (node (lf 11745452171) (lf 774706002963824670) (lf 11745452171) (lf 11745452171)) (node (lf 100344827885064449117683724) (lf 1044942876092203076) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 8389566517)) (node (node (lf 25840603766799) (lf 109956800512067) (lf 25840603766799) (lf 25840603766799)) (node (lf 93091568025198314593337364) (lf 109962706092076) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 712789) (lf 17181016076) (lf 712789) (lf 712789)) (lf 3227907)) (node (node (lf 1237015) (lf 9664200720) (lf 1237015) (lf 1237015)) (node (lf 516139) (lf 8265060178308352278580) (lf 516139) (lf 516139)) (node (lf 1153045214564942032) (lf 17181376568) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3424567)) (node (node (lf 10478164998020038606860) (lf 10201235480) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 97926681079912863791333380) (lf 13690896460) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7584161865) (lf 1153049061915164752) (lf 7584161865) (lf 7584161865)) (lf 3539325)))) (node (node (node (node (lf 1335431) (lf 1134996725959720976) (lf 1335431) (lf 1335431)) (node (lf 417827) (lf 8264916049926136627228) (lf 417827) (lf 417827)) (node (lf 57729259987013) (lf 15033303136) (lf 57729259987013) (lf 57729259987013)) (lf 68726792429645)) (node (node (lf 13490004101) (lf 1008913530458210348) (lf 13490004101) (lf 13490004101)) (node (lf 12684992653) (lf 819742001116659742) (lf 12684992653) (lf 12684992653)) (node (lf 8707854109071898083468) (lf 127552476479496) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 135805189939383)) (node (node (lf 1225023080250851340) (lf 15033983072) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 31339772796967) (lf 1008900882047959084) (lf 31339772796967) (lf 31339772796967)) (node (lf 12765570287955020955674) (lf 17181032462) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3457297)) (node (node (lf 118209782161559) (lf 7379409281792660979736) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094074909) (lf 7527172402059630149686) (lf 4094074909) (lf 4094074909)) (node (lf 1990851) (lf 129757942218856) (lf 1990851) (lf 1990851)) (lf 3391821))) (node (node (node (lf 4630683653) (lf 1134996726496591896) (lf 4630683653) (lf 4630683653)) (node (lf 10846928735012479320070) (lf 85769423683612) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729796874249) (lf 140747891343368) (lf 57729796874249) (lf 57729796874249)) (lf 7584210991)) (node (node (lf 24740957921293) (lf 963869287243235380) (lf 24740957921293) (lf 24740957921293)) (node (lf 16040583343) (lf 123155906297886) (lf 16040583343) (lf 16040583343)) (node (lf 123159329734800) (lf 8560181037701221892104) (lf 123159329734800) (lf 123159329734800)) (lf 1693418338862825528)) (node (node (lf 12013707411) (lf 123152819290179) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322647) (lf 109962840309806) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510321693) (lf 130851950936086) (lf 6510321693) (lf 6510321693)) (lf 3440927)) (node (node (lf 31337759301653) (lf 7379481339386699038744) (lf 31337759301653) (lf 31337759301653)) (node (lf 4228309039) (lf 9298122883533751631926) (lf 4228309039) (lf 4228309039)) (node (lf 16443613413) (lf 1153049058962374692) (lf 16443613413) (lf 16443613413)) (lf 3228003))) (node (node (node (lf 4764803079) (lf 107212853379100) (lf 4764803079) (lf 4764803079)) (node (lf 1908901) (lf 85769423847452) (lf 1908901) (lf 1908901)) (node (lf 7181279307) (lf 16846258284) (lf 7181279307) (lf 7181279307)) (lf 7852679219)) (node (node (lf 95118293049477) (lf 524323) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282388627) (lf 810742498443296812) (lf 12282388627) (lf 12282388627)) (node (lf 118211661586583) (lf 82472767504396) (lf 118211661586583) (lf 118211661586583)) (lf 210014640521278)) (node (node (lf 99516071190675) (lf 7379472327789397770256) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362543157) (lf 819754093865517108) (lf 4362543157) (lf 4362543157)) (node (lf 6510338079) (lf 130853024677926) (lf 6510338079) (lf 6510338079)) (lf 3375405)) (node (node (lf 101165338640520) (lf 9297978751853001097240) (lf 101165338640520) (lf 101165338640520)) (node (lf 565315) (lf 117655261069376) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 8560226106682844512324) (lf 16040927463) (lf 16040927463)) (lf 3277173))) (node (node (node (lf 1122313) (lf 10603749406) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 9297933719155262193694) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 1130531063107223622) (lf 114912724082829) (lf 114912724082829)) (lf 139104664576181)) (node (node (lf 87420906365067) (lf 112155823800387) (lf 87420906365067) (lf 87420906365067)) (node (lf 99517816152213) (lf 112161729380396) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839069209) (lf 8560172032700990390284) (lf 5839069209) (lf 5839069209)) (lf 3416479)) (node (node (lf 47830836387863) (lf 8265042144118633463824) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548467) (lf 117659824472116) (lf 1548467) (lf 1548467)) (node (lf 140752589668560) (lf 129755526299716) (lf 140752589668560) (lf 140752589668560)) (lf 3350935)) (node (node (lf 990895282651873428) (lf 138548666662936) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 918844288368394372) (lf 138552156323916) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108541542600) (lf 9076870068527682142312) (lf 128108541542600) (lf 128108541542600)) (lf 3441023)))) (node (node (node (node (lf 1597579) (lf 734173610880778264) (lf 1597579) (lf 1597579)) (node (lf 1466531) (lf 7895990175650529263644) (lf 1466531) (lf 1466531)) (node (lf 44535120453641) (lf 1135024762163740756) (lf 44535120453641) (lf 44535120453641)) (lf 139104127639725)) (node (node (lf 13490135177) (lf 95668450885678) (lf 13490135177) (lf 13490135177)) (node (lf 1433647) (lf 1008893184392560670) (lf 1433647) (lf 1433647)) (node (lf 62128917192781) (lf 135249057988616) (lf 62128917192781) (lf 62128917192781)) (lf 1112522164304265398)) (node (node (lf 114908697059469) (lf 16912769148) (lf 114908697059469) (lf 114908697059469)) (node (lf 65424767508503) (lf 7896017207143898185774) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827027) (lf 101165002326036) (lf 1827027) (lf 1827027)) (lf 3195157)) (node (node (lf 100615985488007) (lf 8264852997332330070040) (lf 100615985488007) (lf 100615985488007)) (node (lf 8389107741) (lf 7896125297933001785398) (lf 8389107741) (lf 8389107741)) (node (lf 7315726437) (lf 17181769832) (lf 7315726437) (lf 7315726437)) (lf 3244369))) (node (node (node (lf 11074084997) (lf 774708756574732316) (lf 11074084997) (lf 11074084997)) (node (lf 12282355879) (lf 918820091528314908) (lf 12282355879) (lf 12282355879)) (node (lf 110514274869385) (lf 10403102742) (lf 110514274869385) (lf 110514274869385)) (lf 131407344877742)) (node (node (lf 42333143932933) (lf 1135006073083625524) (lf 42333143932933) (lf 42333143932933)) (node (lf 11745468561) (lf 1008893184392724510) (lf 11745468561) (lf 11745468561)) (node (lf 14430134419) (lf 8707800026287440527368) (lf 14430134419) (lf 14430134419)) (lf 2072701)) (node (node (lf 1220629) (lf 6715299469142098378768) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 11677630510) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369933) (lf 1153030366324899862) (lf 8389369933) (lf 8389369933)) (lf 3178789)) (node (node (lf 31337759285257) (lf 8264925054926368129048) (lf 31337759285257) (lf 31337759285257)) (node (lf 516143) (lf 112155823800384) (lf 516143) (lf 516143)) (node (lf 16443547813) (lf 1153049059096592422) (lf 16443547813) (lf 16443547813)) (lf 3211625))) (node (node (node (lf 4764917767) (lf 1008895937198424092) (lf 4764917767) (lf 4764917767)) (node (lf 1908873) (lf 1008892085954936860) (lf 1908873) (lf 1908873)) (node (lf 1053954476615417994) (lf 16509747227) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 16443662515)) (node (node (lf 7526974222789667537028) (lf 5637693504) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 31339638579237) (lf 819749695819005996) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116066455) (lf 107761535320076) (lf 135804116066455) (lf 135804116066455)) (lf 17249042656)) (node (node (lf 99516071190661) (lf 95667175669776) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717107974297) (lf 98961684168756) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101321431) (lf 107764488110136) (lf 15101321431) (lf 15101321431)) (lf 3522861)) (node (node (lf 1286299) (lf 83568521379864) (lf 1286299) (lf 1286299)) (node (lf 1614019) (lf 112163608428616) (lf 1614019) (lf 1614019)) (node (lf 16577847527) (lf 1153049061109858372) (lf 16577847527) (lf 16577847527)) (lf 3187075))) (node (node (node (lf 79791760533807327459983364) (lf 963857187447791646) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 33538124849165) (lf 783713202218582046) (lf 33538124849165) (lf 33538124849165)) (node (lf 121510062301381) (lf 1108016360619688046) (lf 121510062301381) (lf 121510062301381)) (lf 138554908754100)) (node (node (lf 96217938911367) (lf 1135019267223158860) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702591025317) (lf 11543412780) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510256153) (lf 1153049057351761932) (lf 6510256153) (lf 6510256153)) (lf 3547567)) (node (node (lf 84023517438318590189256710) (lf 123154966773776) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 2056383) (lf 963869282075836468) (lf 2056383) (lf 2056383)) (node (lf 1892581) (lf 17181474884) (lf 1892581) (lf 1892581)) (lf 3473729)) (node (node (lf 10551960965571011592206) (lf 1008889886931681304) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12027736542807803314182) (lf 8265105227498765598796) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906726059) (lf 1153056760509939822) (lf 15906726059) (lf 15906726059)) (lf 98966985793588))))) (node (node (node (node (node (lf 1106053) (lf 13087408144) (lf 1106053) (lf 1106053)) (node (lf 999903581552459926) (lf 7895918118056491204636) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1035945575462789314) (lf 14362001492) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 68726792478765)) (node (node (lf 84122371432583) (lf 783720904101576748) (lf 84122371432583) (lf 84122371432583)) (node (lf 11068532857727317475340) (lf 8264952079822667284510) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 121509793800333) (lf 82472499068936) (lf 121509793800333) (lf 121509793800333)) (lf 974963)) (node (node (lf 783713206245908614) (lf 1597524) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 6936804533563976614036) (lf 963864884029325356) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 598041) (lf 108861181181966) (lf 598041) (lf 598041)) (lf 3293449)) (node (node (lf 100615582834835) (lf 5829873772398985314328) (lf 100615582834835) (lf 100615582834835)) (node (lf 9224227824150015983770) (lf 9298167918430513791028) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925351) (lf 135253218738246) (lf 1925351) (lf 1925351)) (lf 3195205))) (node (node (node (lf 1409359877) (lf 918823944382414872) (lf 1409359877) (lf 1409359877)) (node (lf 12148121765) (lf 100066027552796) (lf 12148121765) (lf 12148121765)) (node (lf 57729796874309) (lf 9298167937122211463254) (lf 57729796874309) (lf 57729796874309)) (lf 1135037413930598572)) (node (node (lf 11476770955) (lf 95668451278894) (lf 11476770955) (lf 11476770955)) (node (lf 11142328850567594852390) (lf 112160789856286) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 62128917192721) (lf 7305793433487435923464) (lf 62128917192721) (lf 62128917192721)) (lf 974953)) (node (node (lf 14026940557) (lf 123151745450051) (lf 14026940557) (lf 14026940557)) (node (lf 93696104730989123407855638) (lf 7896026214343152943150) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056403) (lf 17181081620) (lf 2056403) (lf 2056403)) (lf 3391773)) (node (node (lf 7895918115861830975622) (lf 94568200896536) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16980091053) (lf 123157516910646) (lf 16980091053) (lf 16980091053)) (node (lf 7315693605) (lf 134156391448686) (lf 7315693605) (lf 7315693605)) (lf 3375457))) (node (node (node (lf 11074183301) (lf 89620667170844) (lf 11074183301) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 10469670940) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595131529) (lf 13154607172) (lf 128106595131529) (lf 128106595131529)) (lf 62129856913489)) (node (node (lf 112709673787531) (lf 100066497560630) (lf 112709673787531) (lf 112709673787531)) (node (lf 3691421747) (lf 95669054717996) (lf 3691421747) (lf 3691421747)) (node (lf 64327135043605) (lf 8781713103371979554824) (lf 64327135043605) (lf 64327135043605)) (lf 141304224719085)) (node (node (lf 46732801155093) (lf 684626315713904656) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953558581) (lf 963865983540953134) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101304989) (lf 134151425392676) (lf 15101304989) (lf 15101304989)) (lf 3326245)) (node (node (lf 101715094462613) (lf 9297969744653746339864) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015575691422) (lf 917568) (lf 105015575691422) (lf 105015575691422)) (node (lf 7047274535) (lf 9076897063737167347768) (lf 7047274535) (lf 7047274535)) (lf 3375473))) (node (node (node (lf 10134610055) (lf 774708756708950046) (lf 10134610055) (lf 10134610055)) (node (lf 11745468587) (lf 7379472335485979164702) (lf 11745468587) (lf 11745468587)) (node (lf 59928551661581) (lf 140749836845083) (lf 59928551661581) (lf 59928551661581)) (lf 8389566579)) (node (node (lf 1171471) (lf 13422362659) (lf 1171471) (lf 1171471)) (node (lf 64325255864357) (lf 11543248940) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108007568553853078) (lf 130851279847436) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3187075)) (node (node (lf 810731505810817156) (lf 8264952072126085890064) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 499763) (lf 112162266251316) (lf 499763) (lf 499763)) (node (lf 1585320401457348688) (lf 130854232637496) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3424565)) (node (node (lf 10478020865789331144716) (lf 918817892505059352) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 46734412161093) (lf 138551887888456) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870068535266164902) (lf 9076870049835984470086) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3441021)))) (node (node (node (node (lf 1597573) (lf 1008895936393117712) (lf 1597573) (lf 1597573)) (node (lf 303139) (lf 7527046286976412385308) (lf 303139) (lf 303139)) (node (lf 1035945575395639430) (lf 123159664394326) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 68727060930637)) (node (node (lf 84122371432581) (lf 11544059948) (lf 84122371432581) (lf 84122371432581)) (node (lf 15906218155) (lf 100066161770526) (lf 15906218155) (lf 15906218155)) (node (lf 8707800064226900869260) (lf 107761266884616) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7986667575)) (node (node (lf 44531361898509) (lf 14362894422) (lf 44531361898509) (lf 44531361898509)) (node (lf 9002857884217955877012) (lf 8265105209906579554348) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778315) (lf 130851414065166) (lf 778315) (lf 778315)) (lf 3244303)) (node (node (lf 118208171548823) (lf 8264843990133075312664) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362575901) (lf 100061195796534) (lf 4362575901) (lf 4362575901)) (node (lf 1990891) (lf 134154378182736) (lf 1990891) (lf 1990891)) (lf 3227975))) (node (node (node (lf 2483134469) (lf 963853888912908312) (lf 2483134469) (lf 2483134469)) (node (lf 99517413499013) (lf 918820090991345692) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259970569) (lf 936833943771676680) (lf 57729259970569) (lf 57729259970569)) (lf 1957999)) (node (node (lf 1155085) (lf 918841538447507508) (lf 1155085) (lf 1155085)) (node (lf 11745419407) (lf 9298077834343338311710) (lf 11745419407) (lf 11745419407)) (node (lf 123709085556881) (lf 8781532959386884407304) (lf 123709085556881) (lf 123709085556881)) (lf 7852597305)) (node (node (lf 1543675923) (lf 117658683834454) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669463) (lf 95663149285422) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510321749) (lf 101165136543766) (lf 6510321749) (lf 6510321749)) (lf 3522845)) (node (node (lf 7896026205551422750854) (lf 6641611576436974796824) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362592303) (lf 1008906378532257846) (lf 4362592303) (lf 4362592303)) (node (lf 15906709733) (lf 17181868148) (lf 15906709733) (lf 15906709733)) (lf 3539297))) (node (node (node (lf 1006706695) (lf 13087506460) (lf 1006706695) (lf 1006706695)) (node (lf 15637880999) (lf 138548935098396) (lf 15637880999) (lf 15637880999)) (node (lf 1044945627757707400) (lf 15570526312) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1657386792662138960)) (node (node (lf 112709673787525) (lf 1135007169977540662) (lf 112709673787525) (lf 112709673787525)) (node (lf 12282405043) (lf 7527082324569524437036) (lf 12282405043) (lf 12282405043)) (node (lf 7986667543) (lf 1153056753664835592) (lf 7986667543) (lf 7986667543)) (lf 9335178535360133824700)) (node (node (lf 83417800140907063963435012) (lf 7379409277394614468624) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4362543159) (lf 1008901981559586862) (lf 4362543159) (lf 4362543159)) (node (lf 1826911) (lf 108862791794726) (lf 1826911) (lf 1826911)) (lf 3260711)) (node (node (lf 84122707067016) (lf 100065759117336) (lf 84122707067016) (lf 84122707067016)) (node (lf 175926223028284) (lf 7516880960) (lf 175926223028284) (lf 175926223028284)) (node (lf 7986798663) (lf 8707755023276515573828) (lf 7986798663) (lf 7986798663)) (lf 3539313))) (node (node (node (lf 13355901063) (lf 89620801388574) (lf 13355901063) (lf 13355901063)) (node (lf 15772016811) (lf 7895981169550786134046) (lf 15772016811) (lf 15772016811)) (node (lf 100344827939109294114947084) (lf 1130531062973005892) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7852433461)) (node (node (lf 25840603750411) (lf 13690830915) (lf 25840603750411) (lf 25840603750411)) (node (lf 93091568025198314593222676) (lf 900814489111822380) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5839167513) (lf 8781478918390379118604) (lf 5839167513) (lf 5839167513)) (lf 3260675)) (node (node (lf 17044108140563) (lf 79170474868752) (lf 17044108140563) (lf 17044108140563)) (node (lf 417835) (lf 918833287546896436) (lf 417835) (lf 417835)) (node (lf 123709958095056) (lf 108864805060676) (lf 123709958095056) (lf 123709958095056)) (lf 3359035)) (node (node (lf 103914386137229) (lf 117657945423896) (lf 103914386137229) (lf 103914386137229)) (node (lf 97926681115941660810297348) (lf 117661435084876) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282160193960349040712) (lf 9076870055333542608976) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3359103)))) (node (node (node (node (lf 1597575) (lf 1134986279256612880) (lf 1597575) (lf 1597575)) (node (lf 1351843) (lf 774704905331245084) (lf 1351843) (lf 1351843)) (node (lf 40136939708425) (lf 138553498501216) (lf 40136939708425) (lf 40136939708425)) (lf 68726792429613)) (node (node (lf 10268844169) (lf 94568939651116) (lf 10268844169) (lf 10268844169)) (node (lf 15906349229) (lf 918821190502973470) (lf 15906349229) (lf 15906349229)) (node (lf 1712209) (lf 129751499767816) (lf 1712209) (lf 1712209)) (lf 135805928259798)) (node (node (lf 1225023080250834952) (lf 1335408) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 34638441930791) (lf 9298167914032467279916) (lf 34638441930791) (lf 34638441930791)) (node (lf 1827037) (lf 8560172033800502018062) (lf 1827037) (lf 1827037)) (lf 3490065)) (node (node (lf 100615985488019) (lf 7526983234382605828120) (lf 100615985488019) (lf 100615985488019)) (node (lf 8389107765) (lf 109963377180726) (lf 8389107765) (lf 8389107765)) (node (lf 1990819) (lf 130857453863016) (lf 1990819) (lf 1990819)) (lf 3457357))) (node (node (node (lf 4630814725) (lf 1134990677303123992) (lf 4630814725) (lf 4630814725)) (node (lf 10847144912193109418018) (lf 1134992876326354972) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 7047028745) (lf 10403020812) (lf 7047028745) (lf 7047028745)) (lf 13503521126143666995246)) (node (node (lf 42333143965709) (lf 1008905283517022260) (lf 42333143965709) (lf 42333143965709)) (node (lf 16040452239) (lf 10604118046) (lf 16040452239) (lf 16040452239)) (node (lf 123159329702032) (lf 8707754990291166740488) (lf 123159329702032) (lf 123159329702032)) (lf 2072827)) (node (node (lf 14161191059) (lf 5829855753602429288464) (lf 14161191059) (lf 14161191059)) (node (lf 135801968320663) (lf 112161863598126) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241820749) (lf 134150485868566) (lf 6241820749) (lf 6241820749)) (lf 3473695)) (node (node (lf 1677910037) (lf 7527055291976643887128) (lf 1677910037) (lf 1677910037)) (node (lf 4228309023) (lf 1008906379606097974) (lf 4228309023) (lf 4228309023)) (node (lf 15906676933) (lf 9076870031144286797860) (lf 15906676933) (lf 15906676933)) (lf 3309923))) (node (node (node (lf 1543626759) (lf 963856087935901724) (lf 1543626759) (lf 1543626759)) (node (lf 15637717129) (lf 1134992876326518812) (lf 15637717129) (lf 15637717129)) (node (lf 15772262603) (lf 15972810779) (lf 15772262603) (lf 15772262603)) (lf 13651122103080490516530)) (node (node (lf 112710479093893) (lf 1335360) (lf 112710479093893) (lf 112710479093893)) (node (lf 16308953267) (lf 9297969755648862617644) (lf 16308953267) (lf 16308953267)) (node (lf 135804116164759) (lf 90169349013516) (lf 135804116164759) (lf 135804116164759)) (lf 210014103650366)) (node (node (lf 99516339626131) (lf 94567664025616) (lf 99516339626131) (lf 99516339626131)) (node (lf 3825639449) (lf 7896026217641687826484) (lf 3825639449) (lf 3825639449)) (node (lf 778327) (lf 134151559610406) (lf 778327) (lf 778327)) (lf 3391789)) (node (node (lf 101165338624136) (lf 900803493190172696) (lf 101165338624136) (lf 101165338624136)) (node (lf 581699) (lf 123152819290176) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 1153035866970128452) (lf 16577798375) (lf 16577798375)) (lf 3252619))) (node (node (node (lf 13745036271621) (lf 13087522846) (lf 13745036271621) (lf 13745036271621)) (node (lf 24741897609229) (lf 783713200876404766) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871749) (lf 1044949473161969744) (lf 130305886871749) (lf 130305886871749)) (lf 139104664461493)) (node (node (lf 87420906365063) (lf 112163272949836) (lf 87420906365063) (lf 87420906365063)) (node (lf 134702322573461) (lf 918828887621337132) (lf 134702322573461) (lf 134702322573461)) (node (lf 712729) (lf 7674737324360576057356) (lf 712729) (lf 712729)) (lf 3449251)) (node (node (lf 47832447000599) (lf 112159850332176) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548459) (lf 123157382692916) (lf 1548459) (lf 1548459)) (node (lf 140752589652176) (lf 130855037943876) (lf 140752589652176) (lf 140752589652176)) (lf 3375425)) (node (node (lf 990895282651873420) (lf 963853888913047576) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8412634141899923931268) (lf 963882476215369804) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449976939) (lf 9076897090125446414440) (lf 7449976939) (lf 7449976939)) (lf 3473791)))) (node (node (node (node (lf 1335443) (lf 774708756306296856) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 8264925057125391384604) (lf 1351717) (lf 1351717)) (node (lf 7047028807) (lf 123152819290196) (lf 7047028807) (lf 7047028807)) (lf 139104127590605)) (node (node (lf 7379382255801213173892) (lf 918829992434565166) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 25841409253391) (lf 86868935311390) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750395921) (lf 17180983304) (lf 53331750395921) (lf 53331750395921)) (lf 135805122822326)) (node (node (lf 9731956873) (lf 16912449603) (lf 9731956873) (lf 9731956873)) (node (lf 30239992635415) (lf 8264952088618760306734) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827019) (lf 107762072190996) (lf 1827019) (lf 1827019)) (lf 3277077)) (node (node (lf 118208171532423) (lf 6420241640352802766872) (lf 118208171532423) (lf 118208171532423)) (node (lf 12685058221) (lf 8265060179407863906358) (lf 12685058221) (lf 12685058221)) (node (lf 7047258181) (lf 130857722298476) (lf 7047258181) (lf 7047258181)) (lf 3391835))) (node (node (node (lf 13221568645) (lf 783715955829489692) (lf 13221568645) (lf 13221568645)) (node (lf 12282290311) (lf 7896125283639350624284) (lf 12282290311) (lf 12282290311)) (node (lf 128107132035271) (lf 11007123492) (lf 128107132035271) (lf 128107132035271)) (lf 16040935598)) (node (node (lf 42334217805837) (lf 100066497396790) (lf 42334217805837) (lf 42334217805837)) (node (lf 1433745) (lf 86868935475230) (lf 1433745) (lf 1433745)) (node (lf 1089988771729391762) (lf 1153035862943596552) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 1711436585663037500)) (node (node (lf 29139004465171) (lf 7379382255796850196496) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076626847213796245654) (lf 117659421818926) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241755165) (lf 8707908120375079010326) (lf 6241755165) (lf 6241755165)) (lf 3195173)) (node (node (lf 1677893641) (lf 9297942723055982067736) (lf 1677893641) (lf 1677893641)) (node (lf 516127) (lf 1008918473160097856) (lf 516127) (lf 516127)) (node (lf 15369543845) (lf 8781541992974418231352) (lf 15369543845) (lf 15369543845)) (lf 3309929))) (node (node (node (lf 4765048839) (lf 1008913529384468508) (lf 4765048839) (lf 4765048839)) (node (lf 15637880969) (lf 9298167905236374257692) (lf 15637880969) (lf 15637880969)) (node (lf 1679437) (lf 2097179) (lf 1679437) (lf 1679437)) (lf 16577880275)) (node (node (lf 7527046280383705464964) (lf 123156241842240) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 29140480991253) (lf 7896026213243641315372) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108007568553951430) (lf 108861046964236) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 17249042656)) (node (node (lf 99516339626117) (lf 783705505637187600) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416639129) (lf 1008905279020466228) (lf 12416639129) (lf 12416639129)) (node (lf 15101321375) (lf 108863999754296) (lf 15101321375) (lf 15101321375)) (lf 3359023)) (node (node (lf 1302683) (lf 1008889885857677336) (lf 1302683) (lf 1302683)) (node (lf 1630403) (lf 13422461000) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 8560226107782356140102) (lf 16040911047) (lf 16040911047)) (lf 3219847))) (node (node (node (lf 9740205138888510980100) (lf 1008895937332641822) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 59927477723173) (lf 810734798640676894) (lf 59927477723173) (lf 59927477723173)) (node (lf 130306155323589) (lf 76974940848136) (lf 130306155323589) (lf 130306155323589)) (lf 134706416615604)) (node (node (lf 6420178585566483398790) (lf 1135019264605519939) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 134702591025301) (lf 117659287601196) (lf 134702591025301) (lf 134702591025301)) (node (lf 696393) (lf 82472901722126) (lf 696393) (lf 696393)) (lf 3383707)) (node (node (lf 84023517546408279848181778) (lf 9664593936) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 1466539) (lf 1008905279020630068) (lf 1466539) (lf 1466539)) (node (lf 1925349) (lf 114362497499206) (lf 1925349) (lf 1925349)) (lf 3506497)) (node (node (lf 10551960982613777399830) (lf 6346391615862070296604) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 98531217821732469624815622) (lf 963882477960216652) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15772246187) (lf 1153056760912593012) (lf 15772246187) (lf 15772246187)) (lf 10939662403))))))
set_option maxRecDepth 524288 in
private def p23546 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15fc3154ef58a7a02e46a7861905121fa63f4875b8f9a1d6a779c66d0cde2f42778c6db0ae91d763c1875c9ddf16fc1184eed8cb219ea196c5450db50cae196832b070d3bae1e083389dd304cc0d34ee7894e12845f847c18eea1f02111c20f005e0a041114ee58266059a771c0a502051a7e05280de8d371a6c2c4869e9cbb077c72e852a9dc315840d54577820609a4052829a8aeb15dc28b85748ee70dc43c187729dbf0c9c3fa876d8fb61db276ec3dd0b760fea76dc58d0c750cde34c8697066e138276cc32f09c107de0ee81f69daf157c2b74ed583c6077406e4ed3843609a40114ec180aa3b02768c31b04753b3e2e983fd87ae0ff2766c2b50c75371e35686b31b8d3b2e1eb805f07fd1f563e287d49d930b3c1c34ec78e921c02762c7df0e053b0e3a487ba9d830f5c1fe807f0f171e2c3ee87009d7f004c00c810097170d441ac8b8a8fb30ebc1e546f78dee1f621f6c3d507d93af63ee878a9d77083c1114eb98baa17d2758c6b91d613ade36386da9d6b0f542cf842707d93ace38587409d63196c2954eaf85ca168401982249d5704cc0b140e5840e0f1431f40e181c200240724e3f878638fa753c1db076e05cc0ff4d51875e3aaa368c68b0da1353e1cd86190d85142e2b383cf08e31eac3d6877e840f077c103446d88da142c23847c98a7a183c3e446cd8a921b320b5c6b70d961b3432c85b50b3105960b2800b02d51bae02483f48dd3001437586e888eb02a423a80de881f01bc2074d2d8ace1b5c67fce110f4d103e1ef84dd0bc2103a123c5b307e5041e028805300aa013c02681071a0e34c46a782af049a360412385e31b0e1aa41248d5e848f09346c082190492091c6af83370d52361a61ec5a10445041e085805100a6013c02683df1aa230f467f8d2d055e1794083840f1d1a15841e182069aa3044c0298ea71aa209341248d8b0d663582753c10b00a6013c0268ea704923ac4757824d1d66342a758c249055e3ac4759c6b31a093ac6157824d1a153abe74685e507be041c0d0840e9d5b0b5c1c34eab87220f3a754c27505853a9e0268e9f1aa60f7c754840f0bc23a9a754c04d1d3e354c26e8ea78d4e3562752c43b0e8d3a8e23f84b28e3b1f7c38e4ea18b7e012c1fb473f8fbe1cfa74fc43f0e8f176474e46f38de61d1a056c1e3015910261ef84089d3b0f7c2054e9987be3a6237ec73b0ace1bf43d74e9b8bf218e274cc5e508153a5e10c82469d2b12ac2b74e098a8e3822749c3df081d3a4671785669d1f0f7c2f2840e9d1b08642f282468e171f5c385471f8f8a1c7a745c6590cf13a262a283a31d0f1adc3664e378fbe1e1a71ace610f511d5e3f287569c5f1f8c3d44b2b83ba2caa705c54b1c151ca63b387db0e512cae2a68e868413077c0f18100834712bc25585691c6a068c5f285430db62cac71781df041138be717897284132ee447586b7040e082403381030032116429582c31cd238dc32d81a1097d3a1e1d481f696570ecc1de8b2a9d0b19b41cb86c09d07384436a4e818f96193273fc5d70be939f62be86989cf71ab43588d629cf335a43598d989cef16242c786389ceb15f42bf86388fdf0f443f547cb8fde1fc43e346f98df21f2a72ac3991ca939ce36a8e679c221f82719c7f30dff1f8c37ac3951ccd068e36d8e35095e12ac2b485430dea2ee40d181dd1471068e35b84971cb228e470583a903ee07d47368e6b015e11d406584830a561b3c32d8137097e008c4b981a301ce019c03081150e2a1be43be8365068a0d640ea89e2834708241d98aed154a0e34719855b079e090c0d187770dfe1fbc36a86d70d0a18bc738c3431cdf0dfc15c4e6d81ae07da735c21b043a0e1a37ac4ab0dea2ee2393ce6b07991bd625584af092e0aec576838f03b225cc05a83b3079e1ddc3bc877d0dfe1bd437c87ef0e4e1c540f381ed022e04f42848075037e1b544f1868d03ae0d7c5cb4e6b9c1a1b5a734c6b7074e188c3674e678a8219b43604e658df21c5408a4e638ef239863f287268e2f392c1e546fb8efe045437d871695e70e441c68af29cbf03f41044e5d8272081a72dc7790ecb1f943b24e5987c20f8c2954e5787220ec43088e4c9cab1504729c6110d853946133839f070d393e0ec854103d539361aa866d07961afc725c7e30ef139261d08e4782b607d2722c1f703e60e840b34e4386be0752720c5410d8138fe0ef818d040d38f62d885f49c7716ec1fc4e398e7a1d263ee87489c6b12bc255897307562ee471a83c3078a2f9471bcb35172e18d4346834f1c621b4a71ac3ab17ca38bc1e08aa51c672e5c2ad868d069e1b54718ce0d06c938be082863f154a2cd4320c0ed0c6a343a31fc63f0b0e1902082c1050022041a716c7fb1c570f2c3c0c6fd0f011ec631a868d0da51b9e37387b10af538a61e282c29c4f0d7c0448e2583220752711c6d71c430aa43fb87638f9a1d8a70fc6351c3b156c36b475f8fe21d7a70dc133004538660ef82088f93193436187c90fc71f943f14e1783b60ec41e782011c2b1ddc398c7f10e61384e3fc87398f5a1ce2708c7f10fdd383e1e78e0d8fde1fc43bb4e0b83ba0364704c3a503ed1cb61d783d3871e07641e780b50efe07b41e8c6fb0e5907d60ee81f486cb0f4c1b283d09c0f076429a838f03d538160ed8555076207fa701c09d03ad38061a683ad07a1) (q (ReplayFast.packedGroup 6 0x44c32387c100fd3e0e239852a9ec73d8c11242af855e3ca2786c5c31e191eb62d984450f593a960248e3a8f5b01143d647718f2e1dc2038c0711d493df61738f7c9f0301bc3a34f7f8b5a0fb27b9c5d91ee53df62d582249c8b16b47224f7b88ae18027bcc2cf06793d8e7b181509eef173411c4f758b9a014c08882a500fe3b1c11c4f73887e0c4208cc061023202947894f71806a0b94112431980b60c6411d4f6f859e0f0419e4f6d8a2e138a7b5c18902753da628e856e9ecf130c1f74f1f89aa3c7a7b2c73f06960892221c06508853d8e38f87429ec30d140e84f5f82b60e842a581f49ebb0adc7944f4f806e3d3c1124f5b8b8e08e23b5c7030e021cfc3a482251d7608e411d839305be09941da83710ed60c9a24ac0531e7d123e247851b09293c4e2e9805f0e923c4c11c4f3d80ba3cf2148c387052217f41394f59859e0c1a7aac26f0b3109ce05382729d6b118475a4f4d86ee07da17cc05b05f13c361fe86471e193c5e2a1848a82ef05dc1ff46ed8dda03ca784c2d102753bd64b2835512d91c3e2a581f28ddb1c3c3764e7b9e2e0ffa73cc51f0add1cee39d85149ce3157c10246e981421ba2736c0650811116622c80ac9cbf0f047384e4588c60fb261ec73103fd1fc62cf85ee8f233a843c885ce8f271e4c75047e58d66350a3eec0c500451f6e73b8f4a8faf157c70c47d38a8e07ca3c9c7931e9a08e23e8c71f000910362ec840c8273396409c43378bc60cda3e6c1dd1c89100602f8400890f141c24347b787363bd23dace7b1cf11eb61ee8f548f570f7478447a5841e30f2368c5570da107ae0ec81ea8403076c10047a38a9639b2110c20f04410896107822483db07640f641e783b2079a0f4c1d903d107fe0ed81fe83fb076c0fe4235842208d21ffc3d707fd08e61088238846f084411b4783878a397a39dc7830e751cbe3c1872e8e331e0c38c47998f5a1eaa3bac7ad0f311c263ba87088de31e9437847978f9a1e5a38ac7cd0e291d9e3ed87668f431f943d046ef8fca1bba1b8c7e506e11e563f287948ed31fc43b4479d8fae1e72372c7dd0dc9195e3e986568f431f4432b457b8f6e15ea3cfc7b50af514563d185148ee31e8428a46ef8f3e14521b8c77106e1001637780048ddb1bb400246e58dca0012378c6f100093c2e36385b51e153d5e2ef84069ddf151c76b45cf80be173a188c3df06213b3e10b8eee8447169c1114ea180be3b3a366c6b70d991bae1ee86ea848f0f741234e0983ba382209dc1e10275198e35c866284e7086c139445d87c211720f8c1dd03e107ce0ee81f283f307740fc4231842e08c21fac3dd07e90fee1ee83fa8c031aec30046cb8d6e1b2a206c3df08190b6610e82d8897f0f8c25f420583be0812105c1df0415080e0ef82028d9f1adc3674e41873a39021fbc3dd07ed0fce1ee83f28f8b17843e240ab843602aa746c0711d1939a61ee8ea08ea71524734440187ae174c2e787530eea1e4c76784f308013d5624083f69ea706140114f3185ee0e1a78ac1331e293c0e0328e929e03016c1088f311e023c0a783c42b1e0d3d460b0801901b50bc62db82f09e9f0b6c0b34f4d8eea1d4a194c329070d3d2e2ee86969d873b0c2f74d2d8aa634b2786cf0d0bdd18b62a5862c9e0f0f542cf8f069e93398c1e44f3d87ae3cf209cceb10a5604e425f4e8f80e23a3a7a3c1370a553d1610882a504710fbe1ea83ee8477084411d42f98422171c17c40ab8bfa02aa7a1c3a3070d3d06086807e9e4316d47904f3f804e06fc0404f3d899a0ffa79dc06b1d253ce603381aa9e6f178c34b47c18e121f042f74f358f821c22799c78701013cc609781b703010a3e26c828e8f731d4c2bd87750f711f161ef806f09ba1032205c3df00ca102a386c7dd0e191f0e3eb87c28edf006408447238fe21dbc1b847058e461f1438247df8bb21f7a797c39f061d3cb62d780829e57196434c444387be1764221840a810b017c04243f987ba0fe2243c5d300be0f5c1a884f70b9e1e441ff42f9863208ea178c3dd008a121a14ac2f905e20e1a042c2950f2208440424f27825e0602789c29d02051e467898790890f12241fb4479890e11e429547df8b663c9a147c4d30a5502ae155828f015609ca199c19503a90cc61988333070d1ece3ef87b30af53ca6052811b02053b461088053010b174476840838bf218a2000c08300020212793c43b0be93c961ea802b07dd3c8e2e98ec08b5316a43124f218cb21b1c33c4f1f89b614aa762c26f070d1e1e76287869e3b07bc0b44f1b84221744191823a9e33196434b45cf8422174c11d429587ae173c26583fe851b0a5414683869e2f38dc3c64f1585fe059a789c7a50ea13c4628f848a9e1f0a6424480de9e1b3af43dd4f0b8c4e16a62c7867889cf0f542d484c107dd1396272851d09cd3a660388e989e1319642dd85989e0f130c1f74e3b87ba38ea383c08106831e94383433f867e0de41a04eaf841e3aba3a6c74d0e1f1f5c3874f05800e069a781c5c700b608ea203c3df080d3c063a78eff8f8a1c8a188c06b08150c36188837506193bf62ae856e9df7063c2b084e29df311142d985f495973bdc5b0839b15953bde1c8838b071a2b5a0d6c1c3037e34720d4c1ad002606a2341c6831a3a06ec68d4683838206dc697467d8d06160433e462d8032032c722462b8c5a) (ReplayFast.packedGroup 6 0x177e1ce908a855f01a41574037806e3dfa02fc05f1f1d136e2ef84da9dd3018c77446c587361b12726c3a51f2d371e1c88e4c8f471a9c6e3478383ba1e8a17bc1df0f0504d617b8134a11316ec84450418a9a4102767c04b1d9d42b635b81dd07521b3c30f861b0a5612ec2cc50ab877e1cc4708855b214207fc342816d09c542a6298849d0acd418629f9060a14f14fc1e68e6320c142960fb905f01bd428e3c08d50a1430efc36a4fc9873a150473087e303d63f24720509f847a3baa7d1c5571f4542762ab83b30d1640b484b504987e6152c824509b8a76411218ec55b0e6238440ff831d0da9121629f84849fbb0e947ee509981a2408284bc35906c9425670886d70da6144419087228fa3028401687d0a12715640ba81fea12333fc36a4fc387663f0a847c18d07860ce2846c3911f5d422e2a081ec9cf7152c0fb45c58c461b32242c0b703d911de23b84850a550ffe015859f0b8a39ec04087030e0238dc75e83ef09da0ffa73dc5c50056167c28084f71cf60fba09ac1350cb93d6e0298f5aa11301241fd5087806e16b41f745a98b6a16a2842cc37021a30ea786c05f1e19420e0038e9c9d873b0c11c508180ce0422625cc470826312a83fc41301091e4e02f8792a0d300dc2d68eba9ee3111483441bd9ee206f4383c7070e891e4e2e98792a0fb120c2594f718b5a3dc283dc147044941e62cf83ec9d233a4436150778dc21b2a505ca0b155907460ca81d09e7f1e1c79f4f638b560ba47b150759c723aea1fec41707f90ade15b8104a0e73e3403f50718ab608022cec59d0bdd41be2a0839d0d853f9670a83cc8b8710d42d085c29f671d6c3be4e9b8a823f92639c55b1fce384c75347d18fa205423c5c1b9099a1e2a636cc6d085631ca636cc69083e31b2639c41318e517562ea8e9a9d6716bc7d9862881873acc06145bd808e16f2836c5b720d917762ee8e9aa0db11fc04143ff80aa0ffa835c30502d141a62db847f07ed419e0e18080a0cb088c3a28341020d3be62ea8ef89e4f0fb43c3807e836701440d98f26a0c70ec41e65061817e07b282fcb2b008240c20cfc199033e008a82ec55303b214d437745bd860a16f282dc3dd07c2122a82cc6750cee166282bc3c30ac2068410345898b1215f433f505588a611342ec8e92a0a714d4822505187860634101504f8ac2063c102504d8ac2063c103504b878606741014e358a6a411471a85668e33045438c87aea09316ec75283f9208f035c0fc428b8a4a147c271428785160da41435045873202d40f644278852109c66250439bae32c421a8ddca0830ea43654d4f8a9a353a818c54d206140fe0ad830ca07b0e3480a45bd8b7a08c281ac54d206940861d090209ff715647fd503b847a0cfa81cc19303a914563c08514a06f151c724503582b640c2819c0d3165540c61d481f4a05f0ea459584830d9940b670686d4a057034c0f950298db615c2813c5331d09409613287b6a04712f409d4e1d877e387270fc3bb1c3d40860ad81f0a03f12747404fc9827a3f227b3c5b51ece18a280ec53d0d85406e09e81f0a03318d436950178b7a16e4367501584ca0a22362c6190a7a1b126a7c3a91d0d1d9e29e8d4e8eb30e34808877907960db41b5828905da1d9c3ac50118eae1d948085013812e0d840eb501185120dbc176500f8b6a020a806c2431dd5402e1d983caa0130ecc7eac5571fa9401e345900587661b52801c7ed1f5540067088fff8aa63e827fec5591c223fee1df8fd49ce715641df868b1ce63eaa7fcc06f03a93fde25785430add3fd611383069fe718d436b4ff1891a3fbe2db83f89fdb1a140b6833e9fd70e4438b86c09fd319c43f34fe78ab63e827f2c3cb1fc7392c3614fe19c5a3e827efc52509211dd62a286ca88d31dd42344fdd8a8e38240fa80410192054c01147e7872e1f9a39ac76d0e693f6e2a381f49fa70e947e94fd9895e15ba7ebc7171f7d3f5634586d49fa7151c7cb47e785da1d9c3f386c09fa32cac2a682991d0d3f3e11383089f9b1be43274fcb81a22caa7e4c66506153f1e06881f09f8b39e42484fc38c6a3a027e0c4b30ae93efe29c8e849d033a0436b4fbd8abe38fa7cec3c51f393eee1df86d51f73384c1004fb78bc2101a758ceb10cfd3ed60a181ea9f67161c2fa4fb18fe61f8c7424faf8a7219ac3604fad8a1e11ba7d5c66b1c813ea630c8a609f4f399c3604fa5983218645814fa38d221b527d0c3b90d1a1b527cfc55d0ae11e5e3cb846a9f3b03e43eb47978f2e1caa7cdc5e108151dd63ba87ea9f3311742954f9781a207da7cac16d067b1a1419e4a0b94e602fc5054f938a8e07da7c8c06f08110ca61e0832905711e2e02984210ba602043c583fe9dd3071477441398a3204e270dc0671c353e3e2e982389e8719fc33c82cf1e850b6609a82d88edf019c3b781ae9f1b168401487030e021cfc3a487a5044a3d6c1c982651e65041e040810700013cce2e380531eb608ec16383b50ec30dc43b082a889cf00ac0e18f3309cd3c1e0138f3f0f0e3c1a78ec0411e3a05a473587dc9ecf163c33f47c1804e10b47b345bf8b7e1f027a7c5ad1e9d197632e82d89e3b010478e4f8b808a0fd226dc4db1d253e262df804b07f53e1e3bc83cc9f0b00ac040457f8b1e15fc33f4f41804a013c7a042fb82660bec0b347c180960fe22e1c0250b86))) (q (ReplayFast.packedGroup 6 0xe1a87ac68d1b6142ce1dd8fc2a14338443d841ab801606aa55ecabd182d3f0e31a8bf9183f384c70e4bafa1661fb257dc5571fa12af61c88893876644241e743438d0a05b41a1485d8ab63a9a383c53d08ca1b0a366c3ad069a0f3233bc9fd0bda020219ed05713f50b161b283cf071e263c1a68a2c850f0e4436042418dba35b206cc24102b640c406c424186c209041d982c50d5206c416d83cf0ef21df43ab879515f6307c38a86f91482285430984a10172194408a811708da0a1c2d0804f005210bc38342c59496090435483b301b20f3c3bc8e610eee384419e83a30d6e446416282cf07820c2c33a86770dc21b34630861b070e098c87e88931faa091458781951dd50b1612086a907660f3c3bc8e610eee384416280b516010cf635483b3079e2af43bb8779059e1cc4708875f1cc2307c19e8a1f142a2fe431a826514120a9c119908e867b0b3c8898bf90c6a2174369818d07860cf255ec6a907660f3c3bb87790ebe307c55e8a1f142a28b431a826521292af61d983cf0ef239843bb8e11222618d47e886d30a121cb43468ae090bf1a147c7485d94e2426c55e46a9871e0e3450a424186c20902162c1ed0a1214ec36a868d175d090615d80d907461b842e282c5027a0ecc85082cf1f4635b488886030c3a1aa41c7885f10ba287c52e8a4120b212841208fc3211e156c50446a987660f3c35487770ef214247088e610dae43d452986350a762972888c6e10b8a3a1c29686a9071e287c87bca5d21c718d431f8daa8d530ecc1e787770ef21df47088e610df207ac87a8a5d148218d425086d30d52193a850d0e31f910b1606c83a3058a0b3c7fa42c585760b12633d11714b90b1606c86e107660e8c11383070b8a3f2416290a118cd3f265948a2d173e0e3c24290f71cc61f62633c34f07660d9463387770ef238447308fc922460e3c3d88a5ca1430e8c113830706fe0b1405790a12222180c3119125145a02dc5cf5125869e0d9463387791cc2449450f838f21e944961b2877d0df21ddc1d99123071e297452084a10c6a1932891c7691c221c8c34682a185421b4a7e4c3b3143e1a341c78fc903d943f605a81d90eee1de43918e610eae0b1488c90fd050542861cf90a1060d44861ae81d081b3036460b4c3b841230ea81ec60305111c1e38382249f673ecc81e511fa1da121288ec6e11ad9446e115830695f7398457d5119827a07ac0f3853b016a2c2260fce61183e297288bc38f176e300c1d68f490909445625084b51ac144461cf9110983f2c5484d8c1ea2272b2484d8b48a1ef0d3c87690f6a2230a6c363830ca21f05741834afb871e294c242909b15f544361c78484a21714ec0f640d981b20d141c883b3079a44263bc87e3211a3022883cc631cd544160308067039d3f2628486d481b33f2406c839107660f3c3bc87e316021d9c7af8bf0a203129430885ed0ca143ce1368386a1bf064c20284e4a1ab3e3c81fce1303fd3e567c78f9503fd3f2606c8fc88927146429284929f930ecc1c883cf0ef239848804e65843a1e0a06cc2bb01b1391e36187ef0bbd036608582c307220e7c1d983cf0ef21f8c7238b4f203a2cec73280d9143d39963f18e611c9e390409e866521bd391e1c883b3079e1de43f1839f1cca408472382930a5a43cc81f4e659f920e441d983cf0eee38443bc87e321aa39845258e651c9d435633286c11c8214247d08a2c81b3056c06c4fc9875e0e7c1678391079e1de47e48a4a97f3156c5fc5095a12a0a9a7a9c18b1ea518b61c890d5079d036606c862c9ccb04f486f47379cca1cda881ca71215e2822880cb01215e292a192ce1503fd0a861b782a1064943fe1dd8200a1f33d7c5df4e5183c20b4472850db8a820e7487c81ea81fb03f486d504782be411a87ec21f060d43ee07683bb217543e63f78e408eb71d6c39550f7945a12145cf50f5943e121459d50f38cca1b02862ce19014a4312878c15702be008a877c359069e274a876ce63079d43ae70a83cea1d30ec41ac8fe52125439e1e790e59c2a0802871c34f1ad943861ac89bca1bf089c18650dd9b5636743218da4a1b703ec011489582aa008a331c66b1b5d0b4e16986629127224c44a8598a1b32b841a689aaa1af184457d478385a2008a316c54b03f10bde2a583a10f0607d417b862d02ae008a868c1f521a207da7aace6b1eaa0e1a865c3af219543563bc87e32119434e035844ea1a3010406f50cf83ee07d4020869ea19b398c1b250cb875a2ca25fcc0ed0401294e529848517f14326850830ea18f0e1c735826b0b3143161038e1900ce040a861c04507f5430600c81aaa17f152c6c9848303ed38e671c82248cbf197c2cc4f0388a63c0c2254e538a72394a85ec3591ad9422e30c908aa177156410050b98762080285bc779216b398424247b787221d9c3db87ed06da42ce3c083cea1630d641e6501d8c1e4072857c5412089395672a85410fde4112850c37f0535422e05c8288a0cf056c1d081f89e1b0e840fa41398a4a04e21ffc41507fd106e20d8f0c8b3b171c2ce506580a6419a824c02f20c93c1e2158f068c5b00243164ff38b7641227e8c3bd1fe50ff602a83fc9f77156c7dd4fcf874e3f427dac3951f69041e01281069f470e7c7e74495886e1252722c02f1c893c3e0228f0e9f2f0e648304f8f8ab642827bfc3b91f45) (q (ReplayFast.packedGroup 6 0x292c0f38676a08b104425b4677978a0e643b487770ef2384473090450a1240143468ba683cf03645bb810b03ce08f405a829d01b233b46ad867720e235b24efc35506ae277a86cc3b30ab6385c1e780e70eee1cc470881ff1f1e38740b686850c5e397a762c62f05712a761aa8a9c8cef0964128825b06be327c6a58d9d1d8a00a40298f5b1a4e1d440a183410ced41c61aa8bc48f431a1c3d090618fe63e3a80ac5d90b313fa62848fd083cf2c040f38a4a9527457c80241e796822a4c1de8bc504ca079c3bc83991dbd3f261a78b5883cf02d40f34f9581ce2ca61e18fc885bf40543ad906085070ef41dc8b2883cf0e640ec8e610eae0dc40f382df05053d4611e8e5e85d709e41754a538a1228cc1d98fa11faa294c5164ee187661bfe37f87791dbf0d541e64ec580823d42587c2d5213d1a461dc86911dbe3dfa55ec731043d2a4e06c8b7691c3399c7ea419d833a1bd246fc3950a7605340f548318a8205347f44735a2621fbc80e47298a823ec47f3431d8d0a4012179c17b0ab20c9c39a81fe858b018408142ab8e520bb20cec7eb07a23ed20cbc01b001a037206cc19701b206741a28f94833b0b140cb83a301b2455c0ce83c1059e1adc0ee838704da3b14735909f047a0cec370903102ae417c81a854d074641042de82ab11c220c46b642ab82d6008c2eb806304c103660ce835b01b108ae28f848c81b31b840cb83a322ae0674167810b058a1adc1e082ab19da0b1486c80d9223a0d644f840d982160b148ab81970d6e0e8c0ce82cf07820aac84f822b01b206440c388e111be43640118c3721e50aae88d8a92833b065c0ce903520e106761559157053a0b1416d819d04822c3c18e419d8556455c0ce83c5058a413406c8bd30d362e4c86c8abc855744d4120819702160b14070854922ae06741e281df07461adc37086cb223a0bcc1c3826d0556036c70c82030016001c77050ef8d1a44aa18eccdb04a2092412d825919ae3364671831d18fd436657480b51465067689a8197033a41c61208f958dc245646b64e83a2961dda0cec2c516022e9c0ce87251c223f9c55a41ab984a06ac06f4e53871a0a2271cc00702c53096008800701bd06760ce8a4b0a763022587d15b16012a4e8b080db03c60e1a115c22b221d1a762ad83bf03fd087e1df9070833b411452541979526305c16291570d3a0b3c10f819d20ae0f140ef86df18c608f484f833b032e1a145808bc5161e0e848a98e6b070e09b448a8022961f2c3c71c83b30aae3a0a34ec6df1ada44d4120cba7178a0d344f8421f982e2a4c120915707820b1411e8e5307221b7c6318c61059e44cc612876914e22b0c1d087790c223b143ab8da50d3a087a729d133153930966128a71153a440c1cd9148984b30947ca8e3987361c943bb90af0ed228ca612cae907220ec41e78f950eed09061208a93a2ae0a7416d86df0492096c12c82511ab6367464f8d4b063b3d6c2d080291c710906612831d15262a744ce834d04810c7661286df1ada0c748778b92863b0b1486c83b707360c743bb87e10ed22f347298bd69cab0f3470a885c984b0b146128f5f01b22ba45c98a9d177e0edc36e8d6d225e1d9a612c2c522cd2c3e52c8c251caa2c3a4d5cae9135642745874c038c32300a8b6c26d019611628b5c3ad0791459e58091671495403612b830c833b0674806469d8b6a189a2f1c5e30d393ee670e83bf0ab63ee28b4cc7315c13b1635d8ec4a2cf395460a51658b0e189a8b1c19d032e008a8b0c37f04da036c88dc0412235457e3468a2ca2bb001c081515b816a292a8acc9eb2081455e16286c49f673ecc87c50478a960e848235155897a14aa8a9c3a102be446a86cd0d915d143e61c683ce9f2b156c1df87311c223e52362c10b05850a1636290f8843f0c241c3821f04c60a127d7c39b1f5d45460768fbaa29f00ec0b1514d8ff21ce4849514b9c223e3a84ac3bd0ebe42528a4ce610ef21da61d983ce85430ed4708876905421c8a8a3d09d181d45167319096a22b0f3c7319136a1c3392c7204e218c6a0ef47108fd0a143118401b508b877a18d415447e9828a400a362c39b0d8a1fa48454fc98ac206841054c67a166297255ec69119d50b1655e82c514831b847e7483186b220c24f5c2ff20610b1655e839f05760b144c7c6e10b890b1689a9145131e0d141ad90cb18ce3f248a382c5143e42843bb498fa28a042c89a914913d6263c5208359222927ae89a838f13d639843bc8365079e0ebc8705149969e27f452e83af06b2451e1c78f4913d5451689a89df0a022f328a1c39f20620bfc89d51418dc23a1a89bc53b226d442e1c7910aa27f42745048a53a0ae29624f5c38f13d614ec529513d8a9a40c417f86ce8d6b131435a49eb871e294c0f58485028a27aa89dc54d16560a6436751398a760e3c89bc14503d544d606c8bc4a10b064480647b1876a1ec2616d085185944ce2ad83bf059e0cec89490d58d0a05b486a41e9816e07a2898c39d090944be18e87e0a25b1a2c7dd4e4f873a393a81fc3bf0ab640fc70e4abd957a2f12895c68b176144a616783389c8f0e742a08e46a24f081c0338e18a24b0e7c0af80d503e1448e33c8308a2331a347dd51178072027a889ce110da5400e1ce8e4f0e5e400a888c7390ff23e3a884c559077e3dfc0bd903ea1fb0ef47ea42f585ea) (ReplayFast.packedGroup 6 0xee61dc8b2290cb0e3c432513d873207b289ac011000e038a502c4fb140921967a481ec85a30554168485590aa19ac43251338fde1d9a849c3b1212543fe07690fea263004400380da9c5b1224716512f84e21802361c6c30fc644ae1d98f86a2470e8c3675091a122159a88fc553200944762a983b30a15446e00c800b01bd443e2a686cea2070e7c149830503e143de05790f1871e07b286cc3910ed10b4625e82d0a1af065489450d59cd20fcc37585bb061942962a68b2b014a4292863c5b307f1430e1d1913ca183385487c50b78d1a28aa853c4f109f62aea84fc399214d403e1d190590d9d3dae2a4848a9ccb0e84732830b0612085c87849ff816e27fa067c0cf00450b461688f6a9fd30ec41e74fc9873e431a770c5330a6a14bc52b489580822252762d089061139ee6a082811ac9399e2db83f29c5b16dc8614a19871e0e341c88a1899a334146b0810f19b532066408cd11c5a33824fbc50513ed38b60868c9299a3043c0888c7e9903342466881131901280605c80b51401328e1d890e493ef13c427d89f6985713c4610c4fb1795305e0c784e097f303b444e4783874207747358783070d2ebe725836496db085c10e8b6c9337141427d899a970f13ec5604b8587222ebc1434b7f81a639ea5b6c5970b0a448a38bd08d07221c5a4eec50513b92d467f28200969314cc298852f17f52cee27d8aa8961f146409d49dd89f62772569c01121812a76009800702d127f67cb8e6321f127161d98e2d1fa90b7e05f861305bd26ae820900f1a9d0aae33782aa926b3f44733901c92670644121833e91273b1c24a42eb85d62db45c342eb8cda0baa0dec02b0379069e03381a68f7316e411847b39d9e08c42dc848a8eb303540ac81f08d7f0cbc1b1465f801245721dbce590cbe14aa179c3b705e51a4681881530f664142334c54b02b21ee2331c187161d185e7168f7e8c0f392c3ec417b82f61a42286c3bd17f10bae3358b7e82ff184435f4079978a01e428682bb178a01e40bf850d1f9e036417580d921c619f45a4866316a1143606c89c515260d14362823d0c0e30840c68e3f20ae0dd416b833f0a2e143434b85890d95181e06c8a930c0e2b4c1c68ec48c0f0364549838b21b22a72286c0d91dee224c60b42eb86aa2e1203cc07905d63f3c0bf42ed87160bb2175cbc506ca1ddc708873100f20ecc06c810b05860bac2868a870ab6087c70e8f8f03fe039c31786850d1a05b47a88b588a1b0d943bc876502fe353c30190410cca0e2c3ac838b02fe353c30183650ef24104332823d21b229c45959031015e04f480842eb81b22ddc5e2817f00f2353c30183650ef21d94820866507161d645e2838b06ca1de40bf80791a9e180c8208665165640c488e9057015e04f41af9011135501e65e2817f00f203645bb8c15182e0e2c1b287771c221de43f182bb203a382c59d8fe91d0901e606c8b77178a01e41d98c1716020b2e3088dc680f3042c161829d06ca1de43f187650eee384406c8ef707662e14499893518562c546e38e850c2e181c284850d1f4240141658bb70d1235b411e866905d60d7c12c825b0f7a36f465189fd00f217ba3accb2b206202bc09e82ed0eb20b1c57047b981ae07ca3d9d05f01f919a630b860705961eca175c2110f7208da165c2cb0cd20bac3914edf87160f3a288c3910d850a8670882a10a223e8272ac67d1b5d1afe33686be980b0efc8a68fd4980740c482f8166962f0f0411e83bf0ab6427c86a833a93bf277c6028b170c2630aa4efc9df0c1e435a4efcc03162917161d385c4938b277c1ac89c498cf0e9c1c34c21847a0d7c84746ff872a1bfa5e9c14d1a452f362dd867e85570e5415588de977f14240f540ff8036005407f4b938032004c0814b6d8cde308239ac39d0e692a4e5498fc916bd2a4e1aa834b1725297e1df8e5494670b5c19d472787661c9a512c441013d28262c685930c71079e00c80dc82ff05fc15d81e6830719c429c81470fcd05fe0bf8183143e319c504428387163b7a0c1cb4101b20ef40c18bf90e621ddc1418b5f131f0e3c1e74283872a2fe43988777079e2f120c1cab502ff079c0bf818301b2263c5bb828316820e2c1e787771c2228945168a9306aa14441504a25871607641aa8ba705430b1c150498f874e03645198b3116be2e4c0ec8395058e0d2c1508725090a263c5df418381b22ddc5e6817f05060e2c1e787770ef238443f1818314be2a4c2848e84830705fc1419103179905fe3708a248007060c001817e944b079c06c8a25074e17145b68a1f163e2cc459d8395216e3b7a5b6c1e7144a43dc1de83a70b8a03645e98b5f16da2ff61c7911e97a70ef41d385c5072a2f4c1e787770ef23844730848521fa415c5fe4bd3872a0e9c2e28bbf090a1c9470890fd20ae2f4a512c0d9144a287c58f8b3116a2294e1c78ee0944b03645e6910f144a297c1cb8d510cda1ddc3bc8e110fc6294c360510f979a0ef406c838f079e1ddc708910f21fa415c5c0510f979a0ef4881c38f079e1de43f186f5182d2f3606c8a3316be2f647df8bcca1e7398446f4fbf91be1fbc7df4fb586a63d247da42ab829a0aaa150c68d054106762a0819c83cf079c5804abd957a1dda76fc3b31dbd41c63bb8e111fa93b1606c90d9150d1bee3988e11043e38740738ec48cef1bec1b241e78dc2)))) (q (q (ReplayFast.packedGroup 6 0x3b5614c917e9d53014c7c68e868db31b6403c4e4582223b023e0cf3f0f812e261fe870096e300fc1fa4051805201440404b6f9f361382567cb7116de2b3c3078ad496df18643088b6e96e32dc456b86131711297e1a68a5e8f0f39143c3917c9d0f014c8b84e5d80a600a47ad91710f4a0a740858ea89cb346046314e4b967e18d46084e33a0d62cd2715c5d70d2d3796092911680c700ec03181c5013d04de09b8e5d06e607d26e9c3b1071e14d46e6d0ed03d934c66a88e150a193376253850a819f003c06380ce8fbb003c06687dc98eb38b45e686ce98df002c782491582b63fd2007c00f231a2452635c35d1edd31a609e8f6098a30ecc87c447186aa11c2626c38f22e9312e1e1818d06ba3de2624c6e12081311e07c9050985b0e2c1a983cc982f15842ca492b871e402a494c3590766427a490c5531fa1246e25383bd22f5243e6ac8da9054a344a00bc553002d241e0938b2a91ef339c6a282811b3d23c61d9835910c9165607c859491d70ec487c4427884e410a16fc39905bd22be1d8898e909f0e4480e482ba1263854831481186a6026a403c535071e45e2238c47107991b361d38e868b2307ac730912a8b170d5433683911d0a1f9c3f6836b1c550f9e1f38d708b07392c83144c3875207e21f1c54b20550f8620b8c9487bf1b8403c43dd8d1638cc7c7409b872e3f5a010c561182d00761c886cc802f127c2b3400f801e0f8c2c5858307be0f7404d85f4801f201c2c883e3098611240108591098612ac00786b7002e2cac42788f1016e33b2007c6b7002e003c00e80df1f9e037200bc017001e0f8476a8209841230b22c8c3df07ba130c226825d07c70f8c010891b10220f741ef844b095616442c5863911e2201c35b800f115e0f840ee8ed5105630da457c8f10b22160c86e862905323f3c676882b816e213a408c3df07ba0f8c258844a8043008449043e387c623aa3f7c2c7106105ee163817a8c4b157427043e3920e0f8c3f788ae87c723dc1ee83df0fde31b448383e3083e31bc1f0882b20890f8e1f186250252104447b890707ba0f7c6348c6b10220f8a483c4250856104c47b862508220f7c1ee825d18da31d46ef83e1025212da47bc62507ba097447b8413083e377247bc3df07ba374c2158de49173157c2a38570915f0f7c1ee88af1b9a10c46e548af883e10646ea4877878a413242ac51703e920ae094862490230f8425b462587ba0f7c31287ef101b108421b842d1b9918962c1858b08220f7c40684130c4920362c1858b08220f741ef8ca7083e17d46554625885617d465a4595878a3862010c6bd1de20084261c4c311d5008625588f10d7a00842ca84ab0b22160c312880d0c1e246a406cda518aa0f822cac1dd0b06165442a867918b1130e1ef83dd09862044625880c90230f7c62684150fde3142406c80d07c20f8e1ef87ef230d0f861f083e30ad215ac295480d89860f7c2098d888987130c1ef83dd083235ba010c02107be0f743f7880d1ade107c6b9480d8042104c01087ef07be10ac6c047ef8822162c2c185f48aa31fbc72744c1a2663e5a12bc213042a0dc2010c021122a23ac12b83df07ba026e258809b0899095e26088eb04ae154447b44c1898220422a8c80d0e6a24aa010c0210a82154440887a92312241a2a8c5670a9e15542a883df07c621dc487850510551e5e05b87969057305c41548118042130c69886bd0db1130e2618d3107ba15a42b58c49188e3962261c3dd1ae1095e25584c2804323ac8c6849707ba0f7c225844d013a097c04d8257004220447df89288043125c0f286bd0b22160c010800f0b2a00740b18679061a130c31280dd117223dc7df88ae8987150c26148b9a3163372408c81101b222e266ec3dd19ba11946ba4cdd87ba33728c6c4fb120d1c1e1ce8e610fc61c1c2ef518b88c6118472347ef8fde41ba8c4ce610fc6393c2638e40a0b7199409e90da89870f841ee905b091a180c0578e468983130426190da9a630f746be45878afa161c314407b821a01ea03fc04f022210d403f41778e923af40bb823a8b4b16842f740318b4a00c2265c4cb1a62133c6c344cb899a132c69c4d1fa312347c2608d22a31313142618d78a30f461c6c5841f1afd461e21884191b011eae2f087aaa30b068c2b84e9b873a3a6a8c1c43d1cd9460635b86da9d87014c7614467853a3d6a018c03108cd45ce3c283fd9d7a0ff2835c63517c9405635b86789e6f1ae479b4b8b84a22e2a17dc04705f53c962cf842f1e492e2e835825518a1275e029810d22e5272e5c589cb069e275a35dc6bb0d720f7c80a517f82361a7a835c6b31889012e025906aa2fb0094089807e88cf119c1f64f85885e3e122dfc5bf09563e22591c49d0c1e2c8a761c5c71d8545ee31a8d2ca2f30ec42aa850aa2ef0e6c3088b22a2eb0d3c8b5517381420a940795171805201fa765c5d31d95172e2e586e6a2df43b4703502d8766155c81690d899ff15542b38cff1f1d42462a990909c73004c71c51678a8e07e2864c39f044e432255ecabd06c945861c886111fc643e28afc347079545762ec8406a2b70e2c1aa89c49ef7186c7bd51578ac6454e37085c4a29b0e540f5513b8f020d92856c3a7227507a629f81e887ff01541ff466386be198a26dc06f09b51dae019876aa02315348564e9187264042591c5331d21) (q (ReplayFast.packedGroup 6 0x231c38b88cc90a30e2c1c688889087099431a9094905b14cc5c248199086206441648439086214445944c38a9a130a497c68d1199208e36b86450acd2066411814d103121460a1885091cb38343ec48bb8abe005400d8e71040e0f1408148ad8a863f1242ccd4b1ada0b9442c489b8216086410d80150036282408082b90782230a409c81301da229a408c3b31021216617390da908705140a38842906b12ac2b64197801a006c06d85c5032d209e0b6869c86e30dc47c34783872a3ed231cc4ab0ae905860ee86b7075239aa088c4ab1ddd037e06f811102c2199412e87b482c3037c10c821d02c23bac3624161842e086406f81110c720c4c0b08cd719b2336c63f85ab05ce00a4112873d0e8a1d241a085cf1da2337c67587c5046b104483241618216037c08886650b26161400680150036036c73281610c4e22b411a88bb117a18443588d64846b003400d80db02c20b0c33681dd0b1a16142cb821d042e0f044728355188a35047aa82e903de34720b0c1dd187d044642c86390216003400d811102c2036c61b821b0b2e161461c8f4282c3086406f821d067616142cb901503ba1614006821b002a087400d8783070e0ea477641118216003400d863919d2036c62d8c591876006c00680df002a042c31c8ce901b639946b4811102c20f0407f8d11046a0d545fc886e846b21ac076889a82c3044400d800d002a399462d82171a8e35a462c82190436087419c838702da07bc69182e5111222ac45e886b076243e45c287770a1230f2088c01b001a00547328c5b042e351c6b48c590432086c10e83c3211e0e1c0f78d2305ca22ac1ac882281bf18e408585850432003410d8597043a006c189835b06be058406d81dd125e310433d8c5b1aae037c1e1838703de348c12d82591b32209c64d40df8b0a165c1ad8c410cf624bc085801b062618e41af8161002a1b141e08101042e351c085800d0036036c10d8c5b03ba08741c381ef1a4600cc14e82191aae037c2c985851a22016412d8259046a366464d86270e9616842e38da11c6e1cfc822883520f604446c7825b090236647928d789883042c006801b062618e41ad835f02c2036c0ee86b707522164735492f8216003400d83130c720d6c1af816101b607744978c3f8d6e30ee1d49194925f0d6c449c893231e22f2449c66d1a0105860b08b2b112522b6444866d1131224e2c285970cf633a412d88498d5a338a0b0c21919b2003400f816119a6096c12c8ce318fe209e2e38053112608ea31cc6390d891c3e37d87768c730f0408585930b1a086410d801500361c3c080863905711c3e1e0888f0e1e077c82b881f0b26161410b8c410c4e28247358e7b0712096c36d88d7138a4374497481f816a02bc595884a8fcb328c1b2470f868a042c10c821d0e1e464419d470f8e1e0d143f2858d0b2e1a5c3428219043a423c43381951dd6454444347e58e1e207c1ac888a8e1f1c3c42c87e5104d20d641986111069209e10d8c41043a085c4248827070d212661f828118a5209e05a80b9015e209c425800d003e152c3e648279092209c1d088ad06a6234a3f2c70f10b21f9405a810b0b26161400a8c410c4e462c61d8e6a8fcb02d4086918d0b26161410d821d18820e1c8c58627042e31541408c8b04ba1f928c5c3a30752210c8c58353108d315664b825d0d663652620c5930b0a085c35b8c410c4e0a0462a518d83ba212a42cc10b23211c3e05a834504320874847870f10722164775833f107e1a148a84859816a086410e908f107205b40ca88590ab246328cace6b23230f04161518d816a211c1d890c103fd1c3e05790211656463438788bd1a0319bc496470f815e40841a28219043a423c05c810b002a085c00d9191232a1c3c645810d020234028cac8ad0ce223ca387c219043a152c38781f7038a464e1b98338a3230b9c8c7c66b1165463605790210b0a165c59586810b26085c6a382810c4e36828c5c819016a207a8c4c9f3093a27928c3c4a7156d45f67f281fea1db004400390ec86170b3c1ae830aa2e314fc05b88649ac735ac3538d62a2c70ebc4fe50eb876243ac87f5137878a1f5a7bdc3b1071e383a137c26f1ef544ce298849f22f144ae1e280f90405445e70582c2a22b14c41d886191fc5003e1e2800ea1db157c7a980f704093a2e2d88e8aa1430ecc1ac90939faa38344954fe387223f8c1e74591871e164283ac13d1cc2393a835c7311c09003e2af87d7001e081a82cc38f22293d267a49136a08b00a4029907504753c9e2eb86610b31024e049808b004510a6015842900a63c9a815c0a50082003a808ce19201f0dcc0fb500b8a8a157c1d481f51f26417c3eb8207014a003a7fac04f004a01ea7eecd911a26044464e47d19c9e1f442ef4fd7830e0644067411d823a1a7a70dc0451c5a0fec2dd86ce8bf717ec054845c801f003c70d4e65801e39927e4c00f1f913e36007900e8f07003c3c14895801e22527bcc00f22c53d4e0078f528d23003c34842f7801e0bda07ec00f01f93d560078f549ecb003c7ee4f61801e40420cfc00f033d3cfe00790589e3b003c78e4ed3801e3b4a0b5c00f02d5166600785988047003c0114f05885242822e5c3d70b950d5e2e3805300520d5c11d8f0506a20202782c5a11eca1c0a1abc0530b4200a43a587510e7e0d0411283570101) (ReplayFast.packedGroup 6 0x86e24d83e6832f021440140ff9c62387a042c08511ad037e1a382c705d90216042891101be058404280ff071a037c0428a41111d03fe1d583cf01fe245c43984a722f214bc48140ff8eee38441e2869681bf212c10d86b701fe065c1e2821d03be0e1c1d380df0216003400d80db0712207410c853511ae1b1466c81ed1cc21de41b283cf062e230a362c0b5111d065e4258197103a204c0cb881d0436085c05780b7016a18ec36288708c770e3c1d88555100e0f3c08790e4832f207427d88da81ff20740cb80ff113a211c43788e30a6a155428684a70df903fe0cb881d0c760ebc40e8197010a042c31d80ff107214d410d821717fa203c1e98871015e1b1643383a710fd03fe08580ff01da1b8468a463b907e229c4368868832f02140cb91530d89065e31d81df103a1adc41083ab076639ac46983a7032d20864128535103e220c44e481f8a6a20561c7911c8c7702142c9858d0c7620543708daa903b021448848139ba621ca260c38f22dd065e423888b11c6414c2a98e610f5242a206ec3950909021646b80dd02c2065c04283c5078213041b287771c22204c44d8c7310e5204e40e8c411f1d021606e816110260f0c2cb858d0d32164c31d80851141204e46b819701ba05841d5882106b2204c1b287771c22207c3428f8f203221a240fc8d7032e03740b083ab10420d641e38219103e20cc19f4813821622042ad88130fc920ce1b287770e6205b434e8872904320cc4108fc31039207e06e881f13d6207c2c285970cfd207e06e810b10d5065e06e81610216065c40f83c510d742b4161481f81ba065c40f8161078e42b406f481f81ba05841e088d701ba40dc4918161075621ac1c5881f10f2231c2ad8fe090d722a4435855b0d1a38c4802481f91ae037481b85970752065c2a286cf0c0640c459580af18ea05841d5866f071640dc49185970b1a1a6409e8219042e35a46bc8dad1a8e355c1e681cb038e16b42e88779193634dc1918e912089203617f8362832f16142cb90370cfd040647186351139037650480150036042c06e81010432086c0cb82b90756235c44d884b071e0f3c3bb8e111fce21ca0cbc0dd11ae0ecc425838f079e1ddc39888730a1a228206ec55f0a8a15bc24b855f03be03742a286b7043608742b88197101a0e9c3a9838710960eac1e283c311ae0e3c1e787770ef23844730910d113e23ec3d888c0901b077c08582c3226e0f1407388d70d6e39ac1c483b3079e1df438a8115103e223a0cbc1df02161adc10d821d042e1b1c364829b1c520e1a06ec54502161adc2c68585001a086c00a821d003602bc06d819701ba0e9c44c88a5092e068c25585f51d3a203463683870756235c08b871510961df44c748a58216065c006801b01ba036c31186b70a8a0e9c44c856f0a3e15a47b54899815e086c10e88990a460e1c46b83ab10960e3c1e787791cc207b429d89029133042c006801b01ba12042b748918d1a2ea2042c55f0a9a042c14e86b703be164c2c28219001a00542cb801b020622ec48782c31c1642b422e8edd0a5604e426a867f010a450c6aa8d771b0a41fc6b34085853a042c00a801b0206413c45d855f02c20f0c2a686b703be164c2c282190b2e0b0c70590ad08ba14ac26a8ed70cfe12cc8a184111122341468180851a0d224610c82a511ae13046a6488391c6129c8bd487f8c460a6a436c4a7100d209624f84a711f5203e1c783cf0eee1de43988e6103da142429a887f114a43fc40748199b3e36343248d96902b20fc31a886085570aac46b4809871e14fc0f546979142245c49089108d03151476b42e9873a14cc8b782e917090dae1b588aa8cf740043bb436b85560dac45b84fb11650dae00f800d02d2212c44985850b2e1a045e98355071e24b41d98c3686770ecc38b42ab90960cec48e836b055513061ac834f10490dae10b83b311990aae48e82ab1096224c40c90da8677212c48e83b3068a0e3c1e687790fc63eac48142ab867619ec42582ab06ba0dac1a2838f0b0a165c33c8697125a150474d83cd10ca180c3bc80af1cc21f8c0f5813d11fa224426083d311e6232440446978b0a165c33c833b0cf6212c155835d06d60d142ae838f0a760f343bc8e6103d604f447e886d0d2e22642a183d31fb22052436c84b067619ec155834506ba1c5c1b5c3ab209a21b2155c34511260e3c155892d186e0eac1d8904d10f10aae1c78883117a237c1558e6106d63e1a441c38f186e3efc1d583b1209a21aa33dc883001a007c33d825d02d2075a33dc5850b2e19ec3da492386aa0d3c45448838676212c1c7821916da0dcc86b904d10da24bc4918882925f086419d8b6d06e6435c826886d1096085c466c541071e0f3c4668b8492470f3c3bb892f229523f610e82171e5d2336332877920ea0c32464c4af115922d6184905b060d1a5e44c909f11f90cee42588c90766165c2c6869704320874466834506aa0cfc19d816d06e60f0c5b6886b116a3f54709869c919b0ecc4669093126123361d988cd0e2e248a466c38f1389232642583b3119224ac3bb8e11188923261a788cd11921a2c8164c459faa242a620c68d1049202640a8fab101130fe2a18ed6987b0eb47f545838a660e441aa85831d0930ee5bf862883070b1c0c14c398a660a1a61bd0e107992fe61c78f4890db0ec41d6886c9113))) (q (q (ReplayFast.packedGroup 6 0xa741a087bf0e061cfc2e382e5082201d401487a50b4a046413a86491b46122409582c2846b0aa4034404b80a60b94208807500d2012c6a480291d0e02040d88235037234e415481330092120423e87cd1d5508d66c881191fb9012e128802585ca10440348d6b06ae3524025802519d60a4c2de82e0809701a4380874905f21abc69c8dad026642242de8e0b0095009601282348553422415443218d660e6a172c0691d4a0aa2034c3211ad60c7c0348d9b064235ac1b782e5193a34940138c5d0b420f9c6ac8053092a1dac381870102da1cfc3a481cf044a08ec16d831306c50f9e190839b849235aa1b7c5c706310c8603486b31b350c7e1288d48863309246ac42fb807e0fe217bce991ab10b9603482b3854a366a110c41d1c8901a6034807d84ba3272034c0691a26349403a804f004e06fc12d8255049a35ac0eb8d4905ca01ec6c88fdd086601f417b87031b0e1cfc21d8225127e169c159812a80f73564689804f0f5a33ac03d87030e021cfc3a48221044a088c13a85791b4608e4836890e85ef013c03e87011d7a3a8417d406985ee01a46ac82f106290bde17b831584aa352217bcd2505ee0bee1268d5885ef0bdc6c38f73059a364217bc25d193a00cc1668d9102421eb467581bf0842014c04090490e02368c78980091ee10bc612e8c9d0052019c0358d390f16361a166c1191b36097464e84330232366c12d8d6b04ba32740148053038602043808ebd0fbe046e7508d8682330bc467580a502363c3c6d1864905ee32742188061023601142e385a10bde1ef43dd873f0e9204646c3843d013e09646b58eaf06320b3217bc2f119d6046c0528f0f1b4619242d080e718ba00a421a859d1d861ef43dd829d0e7e1d243d2822504fe09e4799841b1b0e01ac77142f181ce31741528c9d00a610d408985c31d510b863578dac859b34940e28d3885670bc46d142a98d5a36b2152c259053f1acc6b5427d8752443a13bc2050406145c807420d885a139a0d5c2a513ae1d3402f41a587361b0a0bfc38f0eee1de43988e611c0a06dc0f541618aa6401a017c51d005d04e610e8f2682630584805411f838e0bea061c47b0bf503067af82f681472b4c0d54085875e3eca03fc39302fd00be2948138803f0ea485f8d4e80371adc6334015853a164c2c6863d0c6a36aa006c015001a16342cb810107821a6487a88be802b08646ad83ab06e616342c28015003e165c10e8217072222841e283c10d3236c433c8daf11262db41878345027a0f343bc8e611c9e212c0ad81a51a760c8c444400d941236ac36d85930b1a3b340cb8dab0582003464c812319ce04a46c6801b023e343c05082171a8a00bc34b8059063e193462b80850d7a0eac1b9820d043a0a7c03f86c71b4e028c13e8315079e1c8c3bc860d0caa0b8473087410e861d1438587d5018219cc29d81eb027a04c418787fd0de1028e01780c280ff085c47b889704ba206200dc5930b0a0aca006cdab042e351418f819705821a5c04283730b2616342c2800d0036028c03f8197058202bc595827711160c541cc884684ef02bc59581970d2e085c6a282c101460a7c3268c57075609da051c2171a8a00a46d5831f032e0b0404285930b0a343c090811b1b1a339c15480a30567117c23286291b3d0aa60cb8d0f02362cac159864d0ebe0b0462b83ab0552227413bc2cd07ce1c8a051c2770146030e0618eba859b085c6a280290d2e36ac18f864d0ebe065c16083ab06e60dbc1b383cf0ef21df473086f9059a343c15482b30236229c4438ce705021834325873d0e923d6a166c2171a8a36ac18f8197010a164c2c68585001a006c166807f99ce049c6c6807f0c52038c6cf854d20621b3c8448d7708c210a203fc1271b1a00a418f845f0a92100421486cf1b3e35dc1908d97103210d403f8f350b390c8671e87df08223c8c6c242cd81ce01d46d582171a8a0c7c0cb80af165604ac24b82cc863f169c2d583211b3d0a7e13b829f057e221a166c0a1042e351401480591b561af42c6820d0c1a1cf43a18745063e1f541a08d970c9e01ec7a087ff10c2104437291391c7a0b2416686731b4d183611182251b3e0b84190c6c71b4d0c7e2e380590e7a1d143a4834104763d04190831f0822108c6d48d350f8a361218ac64d0ebe065c6d582c118ae085c6a283ab06e6164c2c288e311160c5436386291b4e16ac4078d67057e096c12c889d1b2e326413280290e460b843068d8d095a17b4468460d842e351411282bf04b609643a2889d1b2e32641a0807f0551100622f8123091232642148d76862b065c160888b11c6193462b82171a8a1a5c04283ab1b3e23dc306861304f2049c09187231b1a206464c84291aee096c3ef8d671b0a0c54200464d832e0b0410b8d450d2e0eac1b987250eaa1ddc3e386c50dfa0f3c471888b0c9a184c14088d316fe211c89e853b11b5193662b82171a8a36ac0428d9f0c960a2432686c7015e00bc24b8da7101e359c12c8c990256014c21a80e720e5203e10e8217068a0b9c18488aa8dfb085c6a281970b26161437e888b073209fc4238c3b1b3d1bf60cb85930b0a087410b83e706ca0e344288b2b20622dfc1a28309024e4224314888d1b1a35dc2308d9e8d8b1ddc1b483cf1116099415f889c8d2f164c2c682191d9a35521f3c38d071e20f218bc4b11dad) (ReplayFast.packedGroup 6 0x20a48ad8ffb11621fcc81b84010a7e2132235c43908ce151440284b11dfa164a233c10b08be119c2ad83bf0872076c1ea83db07b223645fe884d1656241405785370ee211aa231c1db07b60f64231459389ee24322c6c7f31fa915e61ac85788b0b0ec41ac917c8af30e4483144e78a8e15ba25cc3590e2d125629e860f1fc512263358b8488fb1cc439c87770ff2418c355900488f7150c41a446791de2464250880488731b6c2ba83d507ae362421c8d7c88cb150c74a44638e7607fa230c34503ad10ee307906e886b0e4414386a520c510a6258856e884f2d0c0768ab688370c8c8224371876609941c6837088030f641ed86ee87ff0e3c3b443e78c3609e21dbc64f0f9638721cdc5450d9d0dbe16e8f4d0159079e0a982dc82c701040f38162854b157c152820680a3174c5c4805086d711fc73343578a663ec47ff432187660e4429983cd0d561ac47d3911e863f154c2b3413783ba04dc29543198a62005a18ac3a921490be61c6911c85ef048c13680ac85e301241fc42e986f239ba173c77f0f321ddc70883b30aa614cc411805285cb129c71a400d801a40aa171c00d21d9024e006809285c300347eb400f801a003a16ec00d0fb9033e00680ce859b00343d542b3801a1aea157c00d1f190aae00683b68553003444a42a5801a3de2151c00d1ea50a7e00686908183003406040fd801a03f214bc00d1ec1067e006819e8527003479f428d801a3d920b5c00d02d509e6006859880470034011405b80b63c6a11dc5430ade147c0698ff1119108de0f881f306e6145c1034235877a388a10ec781216108662a38efc842f1a3c004421187422dfa006c00d122d06f67538e151c01003600681bd0c6a0afc45041bd801a0b0446b83b3111e0e341e787771c2238747ea86d310e6242c34690571185065e3468df4823f0994845411ba086109c6f6842f197d04663368b8480973844398855b009607fa083c4a722ed0406346800880e31a2c0044069a11a1f847089008801b245c0068197123900360cb86db00190056307853d07663f8a006c0691006065c03882ab00f2129c00682bb002a04046d540158b263b6a006c2171a96318c63082191ab616342c28597043a212c00a800d1cd60a347e4829719da0dac6d2822310b20ba439e8345075a1d241b282370efa171c2e68fcc80e3065c03481dd074a0054006910680d301c40cb85850b26189c0348da480e3065c36d40698c22223a029c5331fc5012e7f68f8e806310b464a402b8a921b3a012c05701421bb2004c04b1b3600946bd842b00960094034807108a601a400480250096113c03840098096366c004836f053d00260128d7b00d23274015804b1b3600243a587511c6e0d0479286b30a0235ac02980808013012c6cd8069193a1ab46d681191a2604840358031023633ac08381b1038606e40df8d6b1a72349417f8249026635647ad829d020600240b3411b80d232740258d9b055e3ca42338d58806300946bd8069193a00ac0258d9b0e060d0471b87bf20f21fc422f8db100fa368c018864319d63d746d441198096366c0128d7b00d2327401586ad1b5a046483c845f02361c0c1a0873f0f7e1fc43598db11ad601f46d186130f4a0c7a08dc069193a012c6cd80251af6013c7838d251e823e1467581b1038606e40208d6b1e2a34e208cc069193a012c6cd80251af6013c3c487090de63e140e1811f1ad501ee42a820680e3012c6cd829f0232361c08d80251af6012c6cd859f00f601a464e80710bde1efc1a087bb0e921cfc08fc2511a92092472e8d588237012c6cd85c705ed01ee0258d9b004a35ec0348c9d005601c471b907908be3c9439f859f00f6364423186471d6a33ac6d48da31b620a642fc8eb70c5236b42dc866f044a352203dc069193a01c40258d9b004a35ec0158e3720f2117c6d886ad1b5a01f403d8da28233012c6cd80251af601a41ff8c9c80fb1b1c2d4407b806212cc0938cea80e31d2c3818069193a00946bd804b1b36167c35686b31b5a35ac1b780531f0a1f040d88d2505fe09241b18d59062608ea029c053063101a602582b280bf163c314404b80fa046418a824d1ab2014c0128d7b005616b402581bd1a4a01a438187011c6e1cfc75e9069044a3df413a82dd05c601c46c8805f1ee6046a02fcdad0b6209d40128d7b006e117c8438ebd0e9209346ac85ad04220f5462e8d1300f6020c6d1803104f218246758127184a3a7c6c385d300be3b2c37382a309721dcc32b407b9ab236a44878f7680e300946bd803708be09346ac805300561e1c7828ceb1b4601047968ed51b523dd46894069849a35640128d7b009600ac832404b804a10b46bd40258096366c012807c809700941528c9c804b012c6a4802504aa366a025c0251b36012c6c3843b00e235647c08d39037201a4178874680d301a40128d9b0096361c038843b1d4a36b4014811f1b2201ec12d82e71ad5047e03480251b36012c6c380711ab2014c21d8ea51b5a00a421980810e061cfc7be811984b635aa025c04b1ab200941268d9a809701a40128d9b0b6601240258d91088a0fe2025c0290ba608841668d12804b00941908d58804b0b9420880690b8e009402587030e021cfc75e8235023210e4240847f1b0e33ac6d18f3d044634e408f8d488233009418f8d91046a012c38087491eb6)) (q (ReplayFast.packedGroup 6 0x1bb61d287588cf31bbc2bd46378a66159c71787668c2b1a3456f46058c1e184457c45c9896a3b9c31f8e4b1b1914463098084804b304c01289ee8183156c1d884950a7a0e447f18b85079e185430287771c22401470e85c90ca618da012c6ed0cf22f0c0128aff18220ecc87c87770ef21f8c55986e5080201fc5ba40258d6600943768679178625ec57f80c1212e1de473090af149103062af81df018243643bc87e30a222e0c4088c1a8a23184460385390a2100963768025178518de31b87c30de11c467088e1d15651bb65e183b30dda2f0c1c883cf0ef239847058a492272301a35cc6b91d591b9639886e5156519361c883cf0c9a1de2376c6ed17851c2e09d80228ddb0ecc1c883cf0ef21f8c608901d17dd003e2a3800e8cf30b0c3768bc3167e382c5248541075e35447f18b850ef2180c3328e6121e2393c057813d0cf11bf62528be08cf3432433c46ed8d662f0c376802592f62fbc3db8afe802f005c01246f3802e1f42002c01700091bc600b879e8af7005c2bd46ef802e1bc2376c6ed17de25ec8a2910c8ddb25ec3768b3f1aa21ddc398850d15651bb652483a5054a1ba634d80090d1a2e92373c0e702da39c2360c0b70d811b163628ab28dcb21745d246d3837234ea362cd0f01da2cfa361c737043d112e22585e11e051b0607681150e221c4c39887951f5a43fa35dc3a105491ace60786af93de13f460346a5875a2c9a34bc53307224472348c0fd22d91a0631f8e4b1b5519e659f8b75075e1e0a326c7e31d0a2dd2323c39716450f461e88bb48c7718ec6e9460d894e30422cfce29026115961a78dc884e709cc1c342a58a8e3e4c0fa80410549028e1d08f930a8e3c340af82a5219e028c73842a587860a9405287d68a6f27f430980bf1f2e0db43ad8e528a2b0e7c11382cf1169128e1d98e0f1fa10b9e1738d5088c71ddc3f083cd0d6230e2200c2cf06b62c5a1f8c39107b73e84706917482931a740a4821e87a31a6c080419d85ce43620a4c0170cda015c0ce86f521b61fac097814907a206042ef86e90e410f661f8905485a70b4c13c43d78b760fca00bc59f002e0f6c1ec905d0ef20ffc46c42d389760b4a1eac3af17f9044635186c0802f044400b8912841715840cf820a80d7396c06f4017802e2132025c38b22e9005e30680170c8d008687c804b0eed005e28a891f002e14bc29b856500420f541eb90311656054c06b84051ade12046bf40218a0623b200bc5150cf2247c00b85fb07aa0f5c8188b2b20be054c010904f014a008c0358d6e8043154c32681db08021ea418f84a311d1005e28a8679123e0ea42a683d507ae2cac81a801708c6193401084bb18ea35ba231c55303b60efc231840102da1fcc42f84e4802f40c40a9905f1656154c202802301ae0294827864d03b610043d4801711dd19e628a891f09f6191c30683d507ae202c28188ed20622cac81981e70b4210146b74607890216822fdc3a90c0e3fcc2fd84c28caf064c32b46738116195e59580d78196035c011465585ba2caa2d7c5b10b5e09f20d2c6110349193627d887a8c8f13c448645a587c6034c2a5866902a6169228ac4fb0a2918f605281cf220a00e4011462782b60b4481082dd0326021c0e74237846e413c0ac81530b6d14562a985330d7a04441ed83d911ba1b741908c5f0a29183628288288c13099411a4373874a3f1a11bc18f209a413c11b837906e603dc0fa8b0f05b917e62b085b7040a17e4808460780923a947f7827c8bf738b413e45f9818a067a2f7c6070ecd171e25e819902ae3c222e1c39122e906460c3819105b914de08885c3124e14dc47c42778b6e09da2e1c52f0a6223d22d2c1f706e616dc10190110316169415145b781ee03d401145ab878a03f4101404b847a012a2d4c0f72095169628f836e8b430ea42a68e1b0986012484483fb0b6e09f22cfc111122516762578ed68b330c8c7804111822213fc48245978a8646142b7423b8cd208ea2c6c6eb1f16459a2b9c4e10bc20c42007c3a51c1203240fa80d5001d044608888e8842f0c4c10b446b8d36002221cc8910011027e01f8065013d044608884b11de204442358545062d10a677e832d0ae9044648c880508d60444255849711b223bc21c8429109a247c09883c3078a231445184698f620d3c7184429872214f42344111885221d421481110ae61a044428eef10c515ce2358111085215cc34088d90222163461f88fe8b27096c12c84528b1b02dc29f910d1cc21de44788c4d106e3ef4467457390021a0440b42178d36085a234c3d507b212843078469203904462b988d9072210a4088858d0b263bbc429881b211a41347de87ed078a21143c08841069e1f622c9c21910751636214858d1dde21f4276887a8b1b216c2768852822304442b988d9076610a42c685930b2e20bc4928fbd0e2e0d3c465459791b2241441490030e2e063c63445938766122443d458d876607641ed83d90aae1bbc2c6457391b20ecc2b987e9120915ce46c842906b21c5c4298eef10f5044621485410a7a14e447a8853022221ea235c42910e9119e2af85470ae510e61ea83d9221a14fc3cb4429885210e42ad854503b6236477e890d09ee456c7fd882911621fcc81b8401109a14ec4824429885212ac477442988d6157421c84670a8a10a4402446b88d6156c0ed890d11b2) (ReplayFast.packedGroup 6 0x254a32ec57d0bae0fec227464d8aa6191a17acb8b05e90ee61d983bd077118f6064863c8633154c18c8567094e2fca31ec0d5033d185628d80ac8c1b09ac14d45eb803212f47cc45c9832a31aa2cfc4fb167911c63d787811dbd0d260c98348809f032402742ed871611c42b34027804e0b6628284fb13d9006e16a801a804f009c70582d91c92146428b82ed21561e9a16cce0b05b214bc2988bec85b30b642b18a4085db0c6417642d9804e382c2b186dd0cfa36bc16c849f17ea17ac5b342d9863e1e9c70886a31f1d040e27d8bc080cb019451240278206009c4cd417d8f02425c4cc410385b2009c0be8103224a1414705859f0ac2172459580af0192067c10280e70c1a1c6424f89e48c1b13ec18c89e68b9313ec4fc459f8d2e0fc624f82ed89f62fb2081d0570ac2158c1b182ed02061b7485e89c685db0d8c2b186bd0dba42f427d89c282fb0b6482b80270ac60bb41f8905f029e05f21f8c2db06c61b746b68353068e2752176c2db0d7a1b742e442d9804e27720cccfff1719040e8188b2b20be300c05380c9029e040a0bec2db0ac2382c0be90311656300c05380c902070664081417d96920b640be8bec85b305f427e89e482fb0e2c24f911c829f15841e28e19040e066407e410382060812013ce0b0ac6009c2538680809b13ec54d402785b21bb40d88e0b03ca158c26482ed151240d40ad82d120421b7469380c9004601340c98d3b025e05f4390871d029e009c0198035193e352c6be808b1cd10bb67058a9f05061dfc3cc84fb06322aa216cc56107e20bb42cf8b7b0ac61b8416c42eda0ae382c16d82ed05061ddc3bf8e110f323ffc27d831917350bb682b85610ac61b8416c82ec87e3154c82b85630d7a1b742f5859f0cfa2d6c6d783f10cd62d522cfd04f031e167a2f5c6bd05b617263368e548b3f171c0ad863d2041143e1a3867118790d260c4802285df008c049903883070d240c142ed85da0bbc1ab836d89f62f42177c4fb16b90bb627d8b8e85b3077c2a68b2b1a9e410406186211d610b5e1d2891484df0b5c7154167870e017e09a82d904fa160402f40a78026001c0b34077847a0d7c519401f98222f0c03b800f12f6029c00f83b304de0b0c524838f15fe0f3c1e98ab30eee14243988e110e2208040ff90050c5e039c0b686850d1a3d445d2426f87661d4c524838f079e1ddc3bc8ab30e6238443888e610d3a087c7c7862f1c9605b407386850d1a09bc5d28e5f048a0a4c5ba88df180d007e0538bc3003e2924603824313de3ef4374424386b204c68669138814f2f0c03b800f02620ecc05382431c162acc57f89ef21f240d460387770ef240c45ba87310eca04f40a9866f01be1a743398ba502da390a121c0a7178625ec007801f00ee1bf470582c313de2f8481a84ff0485029e5e1813100ee0ecc0d88e0b014e0d643bb87311c221b943888ab30c5e392c55e869d1f1e0b26073816d0d0a3d42098c077003e003c051ce0b0b3d01de6088bc312f601dc1b68bee80ef2fbc5e1897b003e003c03b80a3016627bc81a9031165604f405784a112122acc5ba8c070ab61b0c1c58355050619bc07580e90e4e1ddc3bc877d0c6218cc70887650e2a1be47c782ed05de045c2f58687059200a433c40a3803e003c725863f0b9204c41e1869b00121a9c3558d9704b6359a03bcbc3003e003c4bd80a301660ecc559890900ed028e0d88bc3003e003c725863f0b9204c405183c306c6143a2e4c97b020a1b12051c1b1001e028c8a1850f86b2359a1b6c3b317fa2922121c5ed01660ecc55d8b7d0ab60edc1c58355050618bc70b917d0eee039c0b68e111f1e1a143468f51175908361218e5e81670f1409840778ab612841ac9097157a1ddc3be80eb01d21cc470887150df21a7436b8f8f0bd605bc31986310d0e15ec37780770166045a101c38f1b99029e87c836506b226a200fc01f181d013e06a8022803f25ec00f804f17aa296c306881e809f007c007897b094e2f0c2879153094e193488e838f1491007e608897b001e1b8402784a7003d013e00786e12082353c2da860312f617243788bc3094e077402786290766163c2fe80a70a622be487c87770efa384437c911f0d4e1942053c6b705f233fc30a83c11e85013e4bd800f0d6617243788bc3094e013c537836d1555013e2a683a903ba1adc8189035053e0f140a98b2b219e43442d084b5040634240538d71038e07141c38d6119261974027820d1b1d1bc615d85c9858630444bd8e0b0b9106060c08eff0009143e28785531c6a2922287c81f14250db61c684a70a6202e430986f12152143c237879b0f021d741b646f1871a1ea43d787570f020db6144836d21f10a2605c861305111a0625a86618dc2364a326c5350a6228fa305c553094517ae2f5860b0ca1178e3468b908a7b1a345d94331866219842f142cb8d1a2ec203dc18502a601ea060c5ed076d00961ca81ec801f304c5e1800f07661bc2007cbc3004a1c4c340800f14920ecc81b8e0b18222dd41658afe801f0a7400783b3018240dc29e864c8183215c50380c1147d1bc62a086f11709003e7de873b17fe28fc5ce9037001e0eb45b586051b8d1cee7de8c1114922e943079037075a371c5ba453d8a7214f45fb46818db61a0239bc66d0cd62df2389cc0f17860ecc41686f18cd6301a352c3af0d49))))) (q (q (q (ReplayFast.packedGroup 6 0x26941c683af0f4a1ddc3af8e1104ca18d484a8fd51c3e047c4e689e91f2a265a042c9a70d02067c3098b2b015e02144dc419f93b6067c0598999134e0ecc87c87770e62384434e821f1c3a3e3c0b680e70c5e1a143468f51139d067e38989e483031a7410f8f8f025e03c4346818082ff12c421440c193e60aec00a83a7018227644db817f1fa625048598997054a11a44e6417f93b20ebc4c5838f079e1ddc7088e1f15f61ec44cb89e920ae2732060c2bb002a1f544ed83a70f7e3f4c060817f0942067c11983a7069e089a119c3a706ca1ddc70887b1044f266415289ce833f3f4c1d38993054a26c43b98e0920be085c05780c9003e19dc0cf80e71ce105fe49c8937054a11a449e40c18f7e3f4c06090b3137103062ad83b3074e24e431a8e1f01fe128c81f87f7068a0d541a7836902da1d8c49d893d054e08d411382cf0466039c1848945060e0ce4363815706f613b414d801f009e05fc24d80c1127d1efe16087bf12860f544c645dd8bba1fc600486a30d4e36623f5cf8905351f9e1df8bfc8fbf37542168cba8fbb156c251449b8936128449f401b84ce0f0400d47d5857618fc3d58daa8f9b273c1a789da8f7f26cc1d987be8ee71dcc4d946c18a7e1b023dfc9b312722ff44c447af8d3a130c10f47ab8c6a26e2379c12f0de500564fa89db13e600544f24797871a43a22fcc5f91461127624e91788f170ebc029467b84da1c9230ad03d04f9118e82f8ee520610c8634d8070803b007430a411187220ecc19084630ef238443f18111223d1986180866087e319ec8ba41498dea1f843988148803b141400e83f10f1614c417c89dc8f17007401387aa8e27276c4d389f30d0314dc4c641c18c262f6a00ec1c10ac2165400e4435893e0be210ec391164507064cd850503820fc434041c18a0a46243df85050f9a1e9c7088f8f0f5e1e043d48e61003a158c10e871303821e5c3c5421d8f9a1ebc3c085550a62087447584348fa31c7460147cd8aaa14c48c485668f970e34899479791d61e5a21ac3bf0aaa00742b390910f521ebc3f18781057a087421a89ac8f8b29cc30c8ac48f8708f4130472587823b220e0ce110e620af434e821f1c3a3e3c370816d01ce18bc3428d4f2082397c1248f6f1ecd05de1c781c102ee418c39281bb20d50706703838f02ee070483147c191d628323dfc2bd00391ef63098fa88f7702e44ff45ff8bfe11723cdc60f0c2629d23a6c60f0c262b8a389c98d1f2e269a32bc0b7017228422ffc5ff070d0fc624e849f128d08fe769874c82ff023411f41778a6a05fa02ec05d02ed0c061f8871285eb0c0417a4077878201da16bc36105ad149e0c48656842f132410b443d804e007a04fc43d013d00be293802e8e3f0ec48be41778ba605da019c0331ec5082608582088d970ebc1d88a78803b141400e4637869a1e6a00ed189003917e67cb8ae68af30e8c14986ca8a1f2f1c24e8bba803b14144dc8505003913f63c0857887d70fac1f48678803b007429889e4803b276c00e89990aaa159c3d787810f4a269c1608026898704bc00b426b875e130a029c60f00a509a6134826b08b9001638f8004843b27644f086371345007630a821d13ba007427e8ac7168a154c31b44fd8a62143c27e831e8a1f0be458244fda1461eba261c61900a500764ee821d0bf214c4013813720ae0ecc26184fd003a1dfc3cc831e803b30b458c801d164113f64df89bb135e143c4d844c3a0ae04dc29884c309fa154c2b387af0f0230b400e8b5289fb13f4606479f8a0a26e22fcc5050a621e7a10ec61513ba08742fc87bb0a62141417c899e8f7714c410e85f913ba154c2b387af0f021e943d5c505134d1e961d790f8843b27743d28b37147627941d7853504391e9629889dd0a0a1e7a10ec553071e159c10e87ae8f3f20544c6479b871e45aa2fccfcb004d130e4fa813720ae130c4e783471381130e26189cf138227b44d38671058e0e94068901b0fcd17be1c687d889870e442f741378ac2171c09b80cd018a16dc0afc19f040904de2b085c7026e09dc0cf85b7098504de1d0815f03e1030e2b086b71a9e1534595905f018604dc2fc46e981861ba23cbc68d13911e2e7ff89a08f0f25fc31a895c8f0718d45e34773869e26c230ac50513c9130e70c837b0c2a404222dc45b225d010e11880470086130a1cbca19072e2b2a2e8c5af0be9106e2e8841a8eb71d6c27246ef81d603a437747718cde2b023b5c4030bae13923aec5171e2116062c08e7c8eb712ec34c4073880a01ca3acce991f360cfa11fc405047e01ca0d6c1ad19060704646475581da26623a6c023009e02b21cbc397072a28da3a5c437085632a220ac4151b39009e01381028e8b13ec5e747218e422a62013c0270d650c667ff8ba2804f009c2b186e10632171427d8c0d033a302a18cc38f0a6a154c1d9831919ba1ea485a8bf28e87176427246818ac61a023a0c52f148d009e013873b89f6291a393c5031549105620a8d888e4303b459645738dba36ba217c18f0ac215cc77d43e18e4210bc20a83e0885f36042178c908e4335bc6b98423191d1c760f091548e3300fc02481ce8e2725fc24e89768e230ec476f46fd874a07d2378c61d0dd315fc13e46e589f62ac2362cef316c219ac5ae4027804e1aca361c4fb12d51ace27d89788d2f14647b6467389f6) (q (ReplayFast.packedGroup 6 0x13ec53e4027804e03345964027804e03345ad40f592da2f1c5e4810715cd009e066830f004e158c37080f50c7e057434d83730f0637f21b9c68b0bc5009e18780cd12da009c29a891b178d009e5188373004e30aa1b9cf5f2042131c8278c2a861f03344ee42c592422932066c0cd1636033416285050e4a1cb41b98b67061e13c4511472d8e4a0b1428280cd0e591c9606687248e5b16945104505819a14144e0430f875e08fc568830f16f10dce11b8a20847f0dcc72686ed02a6146c11f4725871e154c2d4c4a316f10c3e2a986350c26407a066c59f058a0c3c2b186e105b203d4066815d0d3618fc2d4863f0d3642dc7258dfc8b531a2c6fe863514990c3e1c782d901ea154c251815d01ef1a6c07b800881eb41441ae818d0b5203d2154c69b00121a343458ba481ef1a2c29e40cd9c92408406680c501ed0576154815d0552063c04781ce858b0b1458d82c5061e13ec4af430f858a0c3c389879f206a2b1c1e98a1a861f0b143968b44858b0c3c4b2830f0e4a158c1628a210586009c21e8c490b123c6403842c58e260b12392c30f0e4a14cc5bd472582222dea330c4f1003d12d62538a4c861f0b0c18785630e4a12d433047258a92188c1134489871a2842187c30f0911131e32f869e891326041d78533091225e2187c2d90e4a392428b8e3f074240840ad8f5f075e158c3a58d51105a1ddc3328e11218a0de418786dd06323e2469384c71af91d2e72485171c7e158c36e874a89a313446c4474b86c235b41a78baa8e4b1c4c1d78a19079e1de473087250e5b14cc0884725960a414c527471389e210f21e9c53507660f4a162c5350e5a2b4206ac15b20423c3406a80c90a2e0a8c10282c503991c2e04781cb0e151b9e1ba813a8017002c00381ae8d531aa43a587de8d5310942188433195518a668d81b9190517f665d841f19650fde02483f6810b0b0404245c980121a9c690458f9cce1faa134c2690a5515860ea82ff039d061e0c382148553413c16885b681ef0a8c28c8517040e08141bc80f70b6e0aa409d44ad86b227121c9c09703990b2e1a782ca867b0d6484f42cb8d1a090213bc37523250906741892a833f0e4c0cf85ee82bf15840af4215812e390a0fbd05500de113208fc0970255030e31a8b40810b2f1460a8b0101861aa404281f7023e085413b83b321f209043bc4277945a0d3430b8c1714b1085608f808501861aa486590f90eee1de410a82419cc2090210aca1f108628b208fc08503ee047c07c8b29228d047e0fb80c3010a1aa45a083af21f21ddc3bc875f1cc2047c0738b29042a090689c8c0883ef0afc0fb8ab4844f0e8c8a0414b813212b40954085810a052c55a83c5044e41344f8422781f2089c1d985950a9e43e43bb8e1121de1b52113d05113e105e634285c88297021406186a9156a052c1d9817921f21ddc3af8241076643e43bb8233044d09068278b4101ce047a113cb4b10862ec210ac2770aae29620bcc9bd13a6210c113414b8d52052c71f854f09462d020a5c2cb133a155c19e40858ab60ec410a90f90ef239843bb8e110e6202140fb829d03b6030c354810b040207fc36a82570d0a292c4f885c918122e9c29d817903d607b40a58016842b0ec406190f90ef239841208a4a810b07dc1d882150b1e43e43bb87311c2207fc0b686d50d0a02146358c0f22122e9a2c7cb7722b6303a0fbc1f716810b2e25189bc84ef128c50f424196ee237c60442158ab2303a061c3a916fe030a0fbc55b071a128a061cbf108be09dc0d886e703ee090410a8b15176e2b0c370868d018618a210ac45f04ee06c40fb82410dce0b2c5708a71075a1b8434682150187410406190310d3620346e442cb859614dc52542cb8dc2117c13b81f70dce353c82085871e5641040d88241156a030c818880d1b9213dc16541f78dce117c13b86e10bfa163c56181f70c5324a452e45fd8dc21b9c22f827714e20d641d981f7042b28545fc8b0883ef15342d481f70429163e22f82770dce14dc89f86e10d6e07746a790410b6a18a42c785fd156a0f0c7a146e788be09dc3739169076243e43bb855b0e623a9c5d342f386ce0bca373cc151602117c37386e10e2614dc52586b703ba0ea46a790410b6a18a42fe872516ed1b9e580838d0dcd1c4e15f871280870ea42a6901700851c4e1c586e79682156c2518c14885f10bc82743398eca0ce207ac0f5012e05540e643398ef217ba13bc33917e108fe06885b704ee062c11f41f382b207ca19cc33905821b7c31589df1b49185e1d98616817b076c05e46778dc2085219cc2bf06720052101c53f04050ce616086e106e219dc8718338817b0e3c1d9892b0ef2095c2ad838f0a7e0ecc49588650e3e16443bb80bd025e1cc400b82008d030d1c84f4339962a0ce452e467795920ce450f449b86c2380a234c087004505560aa815d00450dc62a68e49042b353c7b39040800b00140a8421384260854391433986722cc429b8b4e86730b7c8b18bd6864f1d544dc422f845e008a183c34f0f621fec3c087f70ec61fd43b6868d0fb20da41b3908b0dce0c9a071c0e302550a9e70f838b06aa23920c0d0fd030108d61bb826d21a108ce1d9907121f107de1d08f0d02ae0b740fb42278eee1e920cfc2a10eed03061a382c706e102167fd89fa802b27c400a80c113e6276c0cf8085136e) (ReplayFast.packedGroup 6 0x1ddc3988e0502da38442aa838d21d6447c34284fb167a030418c40d39ffa1dda05dc6b3003b040c07c8b7f06ee0e241f181530cd240cc069801d0aaa0ec40a680bb020e039c873414d96fe0ddc1c483e302a619a481980d307621554135810701ce074a083c107092e142a00ec0bf01f240cc00e82bf157200f45588a830ce205845c2410788b211a409540f9831a077c08380f901ce00f45ad8ae7043e0e640a68bc0831b041c0c641e3826605a20efc107146106461d882010e621ddc4c74107820e03e40c8855501ce0ec4100838f0aaa11f20c8c107017e00f454183b31dbe1de473088df1561041e0c8810683a7430410041918aaa03e407383b104021cc43bb803d1dbe1f0208fc30105d903e608f80f90aa628c45738bc705ca25b207cc11f017e064407c863b007a255c31d83b121f21de44bc90f312c903e629a803d07262a0c2a980f90acd06464a48107142212d41c6874122f1063605f8a98831702fc535411f823e040a0c2c03d15a105e61d88470823f05dc0a8873b071e14d44758779100e398424b81ed015e047a0b0c3af14f5054605f86e4820f02fc50140f98f52398446f82f914d903c60b481e11e8d037e2fc8bba817f0544013810701f202fc59e8c0d077a0d5c8138ba30fc2415c7088fd5003d02fe05f8151004e041c07c9031165604f405780f1003e415c57e8bc1167a037c5d1415181f221dc330412f80f604ba083c161004e05442b186dd007a19f40834151817e03e40a88315209e059e276801e82c303e443b84e9003d054605f80f9058601ee334807b030a1a44151407b878a16ac103815300f61474373412f878a077c35b90310a9a0a7c1d490d104da059a083c66f1b5d03e607c80bf046e30aa07cc0bf01f2009c11b85a5020e2cf40978b49075e456c08c8c1c820f041c1d7852f017e03e40138237025e13a408c8c12825f02fc2d28111807a158c33b4107817e03e411b84e9167d037e132838b068e0ce42f780df0ef219943ab861481f3165489580f90a2e147c0c5818505ba0dbc0f98022817f1cec27d80bf17820f4c57e40bf89f602fc4bc40c186be40ea05fc0c120ae02fc27d8c0701e32f048ad802681831cec05f84fb01822f0401380cf068e2e8a067d04d06f2063c82785350b2204f481180f1039d03060138bc103b2033c5d68b0701822d1a067cba301973dfc706804a817f13ec1e28877031a165489580f9188e14840c58185020e154c01e80cb16e602fc5d68bf7160e2f2c1d98680817f077c5e08535007a0ecc05f8567092e04ac0578f1d08c2219205fc7a70f5238447308f7f21e22b7405f8b9a819714d42a980cf0256125c2b387a71c2220540658b8e820f28a410b8a5081e3023c2db40ef8ce22e12076c7a71c220b1450d40cb9efe2f0a058c0ed225900f616d803d0bc9015e39881db0402084c263403d80ae02c4078803d05b2189c85340b1807a03c4853803d00ae03c405882d906c2032c07740f39622181458940cb85a2056c1d090470a9607e406580d7069203ca078c05705b204441df80f11856198481a8e490a5a041c1ae8190820f13c434d83d10012458429e40f182220b6402b815b07420b443138361080203c41c681070a9607e406b819301e5041e083852f0a620fc45cd4107877e15541f88ba919ba1b0a079c08903a503c616c80570c4e04442aa80f30e8a0db408380f082230b6402b815b09360bda079d03505b102ee299852f161902c616c903500af05dc01e8057140a00f402b811105b2158c05890a7087a14dc59d85490dc2089c30d8579061e31443bb8e111ffe078a058c03d009a015e081805707620b6427d90f90eee38440b08fff1f1e29440bc8a2880af040c14e82db05b206c427d863b0a6a0ec42aa90f909821ddc3bc87311cc23814100913d00ae04bc05d80b102a203cc386871a82233b842f184fb02222f0217bc4fb0a2109163dd8a0114d103be59d8b87009a03bc3db867283c713ec54841cd859e42140aa813b83c619ea01ec2d9007a04ec0c6d12b0b2a147c07c808f05ee0a8a09dc2d906c204ec1d182d9007a44ac0c585950a42145c1e281df0ac6075c0aa826d0de641da09dc2d9007a158c36e8d6d188e0f14826869b01f71aac004403d878a0b6437182cf031a312c1ae90851dd609148268e3f20a2147407d8155039a04ec2d5803d1e320c32379c3031e611b8e1e282d9209a1aba2f8c4fb17790e663998e61073228c2080c5f10d3604044e841a79d7e069a357c5f1003d182e28c8fde8be313241904399873214d40f542798be217cc13c45c78eb61382105c26d08b103f61e285c7208e03f48b6820a864f0c9c4a145e589e2001218fc531063e127c33945e389f63032288c50315dd10f627d8abe877718d455b417789f62bf2078c4fb12dd03be27d8a6c803b14cc2978ac0800b14442cf843d003a040c2cf83bb0aaa1cec29a8177071e13041e787770ef21cc473082011c0a43c407780f1025e00b427d89010009014e0298ab88a23009c3724505871e182a00ec2c1003909ae299852f181900762b1801d0a0a1b8c61089f720423d7c057862b1b4a14446148b1104d62ffa288c605162614446004505a06a1aba00ec627042200721c9d18712a106460ad902103220e4a263c0570de607aa21ec43d05850c3e1ae81950d2a0cfc2f284e4819b))) (q (ReplayFast.packedGroup 6 0x2de48808b62822303444b2407780e2382c03b40ef81a22d6a038c0d100e2046408880d10bf603ba08cc07101a202c41d28267023e03be2598b7316ce2de410d8b6280e3034403880ef022318ac56786db1b4903be0388077899203bc1904071819e151c05884c903ba0e9413381110db615c429080710d360cac03b41119f9e033c14685a10222022c226806f0b260752088ce0901921bc422e86b7051a004c2a384c903ba15a40a640ed9d1e098203bc28d1c121bb4064801300ed034634584c908d6456c06886bd0cfa1b6c3628dae81ab0ec438783ce81a3456c06880cf01aa2f440768b2a81ab034433780d501df2cac06780ed808602c4264866306be03b406b8089210a24cc137815081db02c411e866320620ea435b83c11f7a151c26481dd219e08d486885a106e20ae435c80a91e9612fc29580c109b615a47748e75089a3ae40a840d58db63952068c2bb0161033e0ad915b017d00861d980208163033c06890371636034481b80cf01623ef407680d5072201a44e2834f16a903b616180cf01a240dc5bd80d1051a02c42af8e090192449c1be80131c1613242a3903703ba1bc40b040d581a2033c07640b181aa034481b80cf01622a0a076d03716b503560689037019e2592068c001019e034408880d912c1034626480cf01da03bc34d811903021af436e81851ebe062c05f839101aa03441b0856481ab03540bb83450c2d062e00084ed130506160008b5915262d7c1c8861683030004067819902b700045bb40ef800238fc28b8e4916ed03b606780ed09da03ba076c001019e060407683a102b60d741858f590316199406780ed077a14e40c288e1050d061606791030309060600081990002259c0588a8681df00040c68001030203bc0ccc19901b3000406c4199a06a2612077c00112ce2d645438a930d1e0bcc077418d81da062e06c8001130503b60008b5f00020e444b380ed150d06160008ae912e22d7c132866b050906060008bd9206a2d7a0bcc34b054105de0008ba681a300045cf902515c1033e8ad80d1019e3ef434584c90d360b6c0bc911702ed05e636d867d0d8a37fa0bbc0d1058640c40a98b2b0a8e1adc264855f05b6077437880c902c311740a6c52b097e196c856413f80020f7a067c00107be456c067413b800225f208cc00121dd041e308860f15c903be1d78fe521f503b62ac90ea81a3456c06884ed1535034606780d1216613b459740d189da2f3a067c4ed12dd02fe0008bc480371adc00d8052800b1adc3e8400185b20004002871281771ce43fc8fd480a70e7c1ae813b02920b3c7ac9085045d009e08382e8802f176c19f400580020af40298027002e167c278800516b60e3c2aa85a8802f009c1df84f1002e014c2b186e100020efc29a80bb0b8a143c69680258f062cb200bc053072a15540d8810b0e220d5401287770ef21c7c7308016804f014c00080bf0b3e17940138a890a0a29fa05fc0bf075613c41d983bd167e413453b40bf89e213ec5e083551dbe1ddc70880be819b063c0e740bf80a6154c36b8e4b019e013205dc8d501762f22012c555076202fa00bce110e6214d40ec8395004a453410980a1005a04fc0c08016817f0d545a84053800202fc11f90991f96382c02980cd0e8a15545ad85f10c8e2f22066ca7f153e2a843268a9680a702fc0008e4d0a5a382c7e5909900a603345bc83b1183203bc60540cd819a0e2c24e83b117ea03bc5f640cd8aaa2dec10e8b6680a702fc00080d1074a07c409e8e4d0a5a3f2c84c823f00a62a242c58ac480a70004726852d1c163f2c15e9099047e03b408c80cd075e014a076c59f15161e2c54040bf946229340a680bf02c2286a05fc0bf029a154c07690a8817f02fc51d416185ce293a08ccaaf0d9604620a6c2bd000105261ae81cc81ab426406a411f9f16163a08ec355033d041e79b81068037078400d41118b3e2c7a002c2db0009014620b8050820f0dfc198410383c217aa07cc5e10cb903d6257823a817f455c0004027857a009a05dc7290291024e37a8b6280ef024c7128022809b0eec53d403d826606ba000c0010205007630c81c08003013401e801d0aaa000429880bb02f201da05dc001030901de2b3849f12ad00f600e80010176053200ec18b000301dc0268531003a000401e80bf0762155408f40bf8f96259203bc03d017e0134000807705061dfc3cc831e80ef14c421a894a800706547214001809a02ec00091150a620e3424e8c18800302ec085804d00ee132405f81b1007a2a0c55c87670fda1e0402580f50cfa025c558866b09f234dc64d80010e0a000a07ac195151d02ee07c804d0a6201dc00e803d01ea02ec08384fb022212645ef411187621554176410789f6140c5b240f581f201dc00e80bf0e4e02ee8188b2b03ce021c82f80c50692054c2d082ef080a1134227811d049e01ca026c03d017e00740268aa7017613ec2c18bfa817713ec5b4406b80d60eb48af4077807a158c278804d0dba19f46d7873709f63072026c01d022203e200ec1070aa6007407a80bb020e154c0268745094e159c2978bc0809b02ec02680bf020e1e9c3988e1101f2158c3708d4f0c3e410401e821f1f1e1a1433f87210f4e384403b819882a30d7c3e1404d817e041c026414d807a05342c18b04829b2b540ce8ad6820f05dc0a880bb11d6) (q (ReplayFast.packedGroup 6 0x2ee409b80ef000a0ebc0814137977203bc1e187d701ce415c0028be10aae38841b484a282070c1c5cb40d18aea0cb42b74069a09e10bc28c806881630ebc183406982423b5a002c14d01623e744dc800502a23e7403480d120ae0ecc592834d17f2286a002c06901a2415c0588f9d026e00145928b4503062c6a002c1370a8e157c35b90331806001459586e9020503467ce8b3e80d30544034815102a602c47ce89b91f3a07ec0688b452066428450d41538162117c277801482a33e7459640b19f3a157c0588543095e119477e8151166902c605881fb01a102c67de8f9d164a3e740a68b2d01622cfc11b815d14362c6c1a382c710622d142a2831709fe2cd2058cf9d165a3ef405887f30fc6213c5a28545062e13cc59a415189e62cfa0a6cf9d1679030e0ec860f0185051e342862f1ea103561e0855b0762100411e8acd07160d4c61680d50e3e1ddc156816d1c220c747a8410d992e33940868d0c825f15f48b2411f941e1844522411d8f3629a43088aae82371f145564119942e1ef452140bf826a15fc139407980f204ea02ec0bf00b9036606c813a817f0d6405f4113845a0b4a061c39d0876154472387e1005a1cc410981ff09860802052c1c90e15021622382fa80671314019408384fa0ea41488b2a8003000406140818002021200ac001002901e6000807880c3000460a405d800227c202ac00117d5014603090d2808b1b4c64f40418a8e392401840378aba1192014c12b057e4202006cc8d1a8200a46a682610ba600346ae80371a0a01440208ec0806f35046468045006e3582022c00101ce174c0148c43083a3a8476087930f221e343c7810b02260ed439f879d19b601140528f0f1aca169c75d822504ea099413f82c70d3e1d8422f864509510146110810d1ac21eb466d404184c232346a08d4d001a35742d98411083a35843d680370232336c6828ea308fe06ac16080831acd00de09084451d460462006c5d300aa00a420b80411a0a003401b87850f121d2475e87090472173c7658e8701020a7418984c9021606c402e8b931e7234ba006c0411a0a174c1fe84170b5a015401487010e7a1e14743808120d208941f780b904ea051c66d800d1a39010620b85ad00aa00a402883ef07da117c08d87010e7a3a1c0408f4120d2089408581b119b609d40a3911b1a3a01047a7411b8ba60ff2028c5d322e50036020841722fe003422f8d2f006e014402e8784823335046b285a7041e1eb466d82230e7a04646b485b30bea3be42eb8d67001217dc32985ca82331eb466d8c8d08423a9464681ad209103e62a38f0c81a32cdc7ce8aa681632bec7bf8b248137150c2ce408b800204640458085170229645298c268117046408d8fbd1f3a022c08e809b0a8a3ef47ce831705c618fc72584090161026e7ce8fbd01a20d54352838d01f217bc3bb8179176a026c5d640d19f3a3ef435280d0823b288c515811d1439046e08c8b7514922acc1aa892b0eee0b2c5d287310d3a05b410a41198466022a07ccb47169a1fbc593408b8582022a068cb5717060c1c58e40b181620ecc5d28307167d02c634d853d17d2379c21080971999022e568915b15fd02260448a850cd62a2a044c66d0ee100c601880d10161010e04580f8806340c40188b2b02a6010c04480d681f31e8c6e186ab1bed022e33286a30f461ac46e2404380e2007c05880310a8e02742598efc806301c400f81dd016215742a386b71dfa022c595905f08ea14ac25d80af206204f41d4849701f200c42f485af0cfe0e6c30184830b0e000c34c8043029a0d541a78b528087010c5c6834b16b503e6045812f058500c607c80b1075200c41cd8b2b0a8e01c400f907d1df903e60588b2b0a8e0ea40458071003e3bf4018839b0c0640c407c834503ba1adc82f8475015e04f424b811f051e0d7c02181190236053621c865122761f3a08dc6a1001104660a88d9880872f045ad866f171a2d6c5738a990d1a3a448304031816240c407c81c707522cac2a38071003e07742ae86b71dfa022c82f84750a5612ec63a80430ae21b1c2c4867f0b3604641af86990236165c01884388237092421c811b006317b40188d72823700243538d531b2a350c64a8d330836184c1918b94823302c4038801f03ba15742a386b71dfa022c595905f08ea15c436380f908ca047c147835f0872002434686a715b62e643098d9481f302c42a38071003e3bf40ea814d0a4e12ca058c001016203e40ad86e10236410207cc00101f20bac33e8daf0dba03e60ad903100e2007c37090411a9e16d408c81c501f1046604586e102b600042fd837100f240bc08c415b965640c40a9808b07521534038801f0dc241042c4857f02d6437c06b837082a31a9c004414d9656417c818815305de02a42a686b703ba075478f811f88a2181c227411b8b12174208cc11b12e904462408f8a81f3162433f865908161392077c00117c5022e03d808b01a3151c038801f019f1574814408b80e2007c03d828d074a151c3768e0b1c123bf42ae8e1b0de21adc0088071003e0774259845d21be101404580f9089e16bc15540b18cfa0bac2b9407b80020f7c09d406b871601aa03bc38b0cde01aa038c07700e240dc0c580010db101de81a807180e203bc03b80d1019e382c058807b0db618e40888a8315a22dec475877d0df2) (ReplayFast.packedGroup 6 0x9fe6628235196109d611a8c8e84e7331410d8cb884df32441078c8e84db33cc11a8cf884d71a8c3558d6884d300243558d6280e301c400f426785ea05a2132c84919d1098e00383f883eb07d46b9424f80c2151c2af8127024240420ccc19900c1090664681b91a5d08fe602800e8477151c0388f9f003d014e1e0805282ff05fc03042398d2e3e7a0cfc19f1b02083c6b94237846a07146b841f583ce362a0e5cd7d046a36720cfc21b046a35ba0cecf9f02bb146434b8f9b0c4904962ae819f16de058206ac51b01a903160ce815c810f072c2a381f506ea1f4c09280c5033e021a02ac42d00a908d62158054845f13fc02a422d894a0152115c43300a908a627a8054844f13cc02a422589d60152110c42300a9087621080548437107c02a4217883a0152108c41900a9083e2098054840310dc02a41c588620152013c381004d05e61c2817882bb12bc0ae4031a0ce00c202cc059038902160b882ae800b16cc0424001800a00020fcc171224507de1ce84c683e7001c1ec41f19cda45740b941ed8b660fda0f3c42500a907862588099043205641fd81f683bf17fc295411d889e040c25590888237047408d41c988123e440ea8e38837f075c0d680148347015426f8e7f07c1042602a85f5080e0f82074c1cf01d100662f6805480270064009810882e71aa4229805482e307242a280d882df015420a8d7c820711440df805481df0f8402a40a38a0e0152029ce5100a5015602a8bb881430a64315407f86b6145202ac05517c90176280801480ab01540508a3907fe1de4730807f00ba25cc576909b17bd024e345801e80ff28e403f83ff0ef21f8c7308be70bbe393c8378e41015e04f430186652192024a03fc3b314720ffc3bb8e110ef2398403f805d074e188c7ea801f0146001c11482bb0aee2a9459a8b290f622e5a051c0ef0b8a068c31183a714722f7c015853b21ee123a03fc38f0146156c1d983ff0eee1cc470890b903fe3e3c70e80e702da1a143178f5100fd028e2ad84a31669028602a80a11c16028c0818aec81472a9402e80a301dd040e1d9810321f21ddc708873101de0174020855b2166278c42e90b903fe3e3c70e8b3502de2e5a081c05d12e5028602e897317ce03bc02e804101422e5c0b886bb020505c60508b9721b21ddc708873107662a942ad8d31217207fc7c78e1d166a05be07380fd82da051a050d0d90eee38441c880ef00ba01047bf801f01422a9452f89e2814303bc02e8041014203f4081c9e317be20445b140a19c160174161405580aa2f741d9849517cd015602e80a100aa28e40b7897280ab03bc5cb83b300aa02cc1838b3480ab015455240a180aa01740508015213a007c0819057129d040e077805502de28e41d482a51549028602e83b301de01047de8a39129e2ff4551405580ba156c0818b970142015485980ff09460a9c4b18359071e0e34167801514720b5c4aa405592b6015459940a185760282081c05d01de31cc1658171002902862ad83b30782100411e80a102e61ddc3988e110df607fc7c7837f068502861a2835500422b3203fc2cb172d017602e82c115d901761d980ef21f21ddc7088fd500ba150c2578efd17c101765f2805d0a6e2f7202ec3b300fe43e43bb8e1101de28e402e814d1faa03bc4f181df17c101fe07780a11471017651c807f00b902867e98aec80ff03bc03f855d1656049c273407f81de3f4c5f2810300fe0284533407f871a12b45f0405d8db628e40778fd303c22bcc0d88be507660d641e687790fc601fc02e8be683c303bc7e99033135636ac15f8e3280bb0ecc02e871717bd01761a2805d06b2272c35d814d059e265449f8b171a6226d20efc547006208647cf89070db505ce8318283071a2b320b8c041147105be1d9838f03ca0f3c3bc8e61147244345ee410b89421b02050cc0515e1015e1c883b3079a1ddc7088e1d0ab61cc485c871f0ef21f8c73087171c9e15048378e410dfe177c2d18667005a090402b817102de028434485f70cf103ae32b8a3d016a2bda074c18b0029035628f857080ab03a41d8849500aa0ec45fe8a39021604fc020801506b20d943bb87310d3a087c07390b307521adc59a8173172e0aec1d88bfd1472077407580d481d3042c1d88bfd1472010400a835906ca1ddc3988e11094212542598be711ce156c10f869d200a38741d4858d01d22f7a075c55b09420ec41c6861311d6008470b8e810ef2039c31787570652098c14440e981d203ac0b786330c621a1c1f58d7083a73e74030c00100c1020604086dc839b07345bc41bd8ab606f2052c1d30029021e04380a483a705940d641cd8cda19bc61141c98a8a02020e2c5cd1e8900360068d5e831b187c1f340c3873a063406140bd81fe02f2061c55b018507063d589f2837f06fc2198431083232d20dfc5fd086e10846ef4185830a2fca0dbcc99037234d20d5cd67038632620cfc5191ed106767f788c88333157c068418d8ab624d20c5c629037e06dc64341858c6a2cda0c1c3a70c3a18320c0c32f0fe105e61c1826880573fbc1fa8e3b005505de28d8e7882c31a5c77e415d8a8608ac7fb406982fe01a20a9c38f02a5056e1c783b102a7383c7ea4151a0661b6a0a6d0370422005209bc9c512f5000609b82bf000104de15f863f01021b7c6d5407f95da2f9c03f8b628207)))) (q (q (ReplayFast.packedGroup 6 0x3bf40f98001002207540e7821504b6164c5e383730d3637d46f781690c92004c6d18e2d0295004615f80610016009431f8543095e0b040bb800d01323bf40f987b3000200440818e8f00de103c1308e9306be071c2c481af06e604b46db8d2b006637ea008c25b03c6380a006c061095e150c77e80f5011600348ae8097057e096c31f81d502da004417080688023018401284af1fee153c00082c10256039c0088c1f03f9004653b860914c90036030800d0246023c062400d80c2150c2578efd01ea022c0818f9103aa3d5c7db82bf06be009408f8bc68017002c00882cf00c2053400a809700060d7c713801d012e0d7c00190131c4e055410a816d0dd604f415f82c10c7e0724077824d04aa3acc04d845b01ee02142eb80fb0019007604b8061202612c4778905507463e247624011802a002c008835f012e01847138187000606fc045865505ba05647c9802306ee3bc409080ad0db60352008c35f012e0afc03082c11c4e000c00884b120aa2f1c0128ecf042e00a42f4801d0c9500a60768450803b1f1c70886d11785004604b835f037e000c10a80110dd63e440774011812e0d7c0df80031c4e0afc16081ed081a2f1c31f802500223acc10b8055198d00466e8821d195d002e0058061002a0b04008814d010e00a425881270fa62cac09e86eb0c56096c11a801d159e01dc01e4029802a002c00880610aea021c12d81730b421b6a008c01102fe0184008855d00160d1400082c10052151477e8129024e048415f825b04a2092431f804b008e019c6858c951aa601643a883411fea338a033ccfb198636cc68c8ff50e061cfc111836b1be1011e00a804704023262023c21b04020ee4012804d03360f2c3bb8c91008e42aa025c04b04020572025c15d050601546ed8db91a2e01647638ff480530184008855d01a20184008800b068a005400082c1025218ac12d8361072e00a400e811b020e2b3c1d883c90ef2398446f824f04ea3032014c2350052011c025819300bf3a742be83f2809715740e784e30b020fda023c4d50dd6073a017c273043a3622014c029192e08846c14029998208746f1401180160d1400a8361011600045e18b5b171a05ec54c400b80c2005400082c1012e011c01484b11c06075401781330016113408181af0b66004403381e101c500a60238015012e00bc014403d975207340358b78805f00040ea81bf00de00f2014c047002a025c15f806100020b040ea81bf026606bc008802f005244d40f78e5903ba05341e3804b00be02fc041404b8c7e0b04315809b019e007456783470196392c08c402f805e018400a809703aa011c00081bf026606bc036813d02da0afc160804b01e6435403e809b1d1203da079c08b0c7e01a2025c127002a025c03081bf008e0afc160814d165618ac025809a805f0054023802e809718fc1dc812700020b0400e811b159e3bdc0ed80cf068e032c02582c71c9603cc3bb872304f633ba067cba90e9a2e843088ad8805f0afc030863f00020f1c1dc8e590ad615a40938497012e07540df8133035e01b4008813d02da0b0434d86db165601a404590d5074601f4367809b005e04d40cc81df009a072c0d18c7d0636319203ec5871d6604242dc826080d31a6c0128373199a08746f34047802a025c15f806100020b042ae81d5037e064c0e980cf0512151477e8f9f078e12c4118818903261bac03484df013614a42c3807d1d663a5c13080470f72099c1a48271022508c67468f811d3a09842be8587008e16f40fc82308513005415f809703a601840ea81bf058218ac36d857509621bac04d8f810512332a11ac289195a08d4660428980aa08046ec409b8dd6026a067c1890326033c03041d380c207540c4819303a6033e2a38655019d01de13a8c0d00ee2eaa13ac6110c1e2bd20e9c061037e04f40ea816d03a6151407b424f9f4a2fca0e9c06103aa00041608efd092e12c4093863f03a62f1c10bcbbb0c262b9a0e9c3b9037e04f40b68199009a068c1a781cb952a2a343098a628347066c1e58ca519de1df410086f90c9e282a0ccc19b0332068c8a481ea8347066c513855b039506660cd8509032f0c943b440f780020b0400e811b020e066c1d883cf0eee1de43988e61177e07fa04dc09b196e083c656409b80aa08746e740698b02135c26e81a28003026c0348015032e00045f980f720ae074c1dc82c103322f1a034c0f700d201820ccc33d20b22c2a07bc199000201842af81211c320f0c07b409b813601820e5c34f1fc1065e0008a4d00c2093c77740018332000431a8061024212c473881d30c7e04a464c821d1b0a3e041008d96823f2e3400c8196823332946e082171b7d041e08c8a110c26047a00ec2c11792041c5758611003a2fca0cdc38f0911060610d8c9082e305c46eb822b196105c60f38055197d03661448543046e005406c824707e61bac5b890d50b7606040c540d9851203640e5415d84ea325206cc28902ba15ac06c8d7d00aa327a0aec28902e23bc206cc237051203640b885170a320574221819b09be0a348a78e8b201908de144819506ba05740ea41cb839615ac0fac23703e90a3628b8519051903662a380610a8e0362146ced909bd0a2603080d88277018409d42878c7e1eac1938d0e850b19645e6422d845a250a02bc35900ad0a0e02a820119e9) (q (ReplayFast.packedGroup 6 0x1fe24b810900fe25fc093813f149a30641ea87b716860aec581407f824e052400a813f094226044a4860f0a6e1c1c2a889570ef2050c31b896500fe25a20a4c125027f049c5fa813f154e0ec43168bec827f049c5fa849721b21de409f81098db6042209fc7e317ea28ec720866b17d90496093813f0942049209fc127092e046c526813f1752035455b897f0fce049a09fc97f092e046c526910d1cc21de42e18c188237046c038413b845a27ca02fc001003d016e2688d3a8017081410383c50cbd001e64b8007043a360a003c00707ca048c11a4007800e04ec0a581491aea017c74c8dbb0116314c000822b1bd611cc0058da300b63e4400f84cf1a7d016e62984c9018a14ac26a8d3f0646016c3a78eff03661a8c6948ea51be5017e09f8d74800f35d41fa800700bd052e63c8c710b660aca0a4c13b195a330409fc5b304c61d1a09dcc53040232b46198001038a32f43568cc91d4a32141eb808b08e6002c74c8da3194204ec26480c50a5613542cc8c88827b002c2f08e9d000e0fd2005c08b08e6002a09dc01f1f22133c644407780ee0c4209ac409080e15f41314133826632e41088cbe826708ac10e8de0825b33dc1078cf28247176401e406b80d609fa06dd0310dfa18aa040ce6701b600f404085d9010d036e0008e67096607d2040c0810965027600084b280ab057410080551ae5024610081808103020401e4079848e0fcc5b883f50afa420c081400d80f20032024c25d04b6075c00e8049218d001606d809d0122001471d82590f69036e12e80db013a09647cd826881b7097404e819e8153036c07080a9024504ae06285c68253066c3b44127977625b42508bc6805b00b43d74125876612544c04075807a01643a14011802201d2030c06100e9047608e80748083010403a4037806e01d2091cf1700e904863ba8074823f11ec03a411b843201d2068c0d100e904667cf807481f303e403a40b1816201d2059c0b300e9044e15280748213119c03a4107885201d207fc39b00e903ee232807481ef18e403a40f5917201d2079c5bf00e903c677e807481df3e4c03a40ed8fae01d2071cfc100e90366778807481ab3ef403a40cf9ce201d2065ceef00e9031e76b8074818b157403a40c38abe01d205fc4ab00e902b62b88074815715bc03a409b8ada01d204cc56900e9025e2a38074811f151403a408b8a8601d2043c0871afe083c6b840878422079c6b740859afe07146c040838422086c6c540818582161a021c68b008501f64d389db1332270472b89f480ef15f41fc404f809e01da036cfdb00e900c6018806c80f7113c07740779c1201d609f813a804f1f6c013406d990e06ec120403f89ee007a018c07503860902015ce930995004625e86248007000c01f8001096d000e03b8e59007e00ac0ca855d0ad60004001835f0eb20744312803b00da14940788031022200440cf4077800200fc0ca8077096e08ec7cf8239039e075414682370d2a2a7474e4077807e06540ce84b680d7080402a8ddc807f00fc00bc57500ed00461af801100b2005c2fa403f832a00fc272806b00b2040a03cc22b0422079c653406b8dc20654092403f832a00fc1af8758807f065401f81610dc100fe72c819509b2134c02c8173007e073c375847708f222b43704059802239fa01fc03f18ee0804617403f84560714618402b80b21b6c00080790082157402c81950a8a1b1c364856f0966000c015806b00f616242058624805700fc015407b897a01ac249803902d20d7c0e8406b80f239640ca856100d6448203cc059010201ea02cc05900ef000403c405980ee0d7402c867c80ef0ccc0ca819c80db03647cf819506ba1d6406c8efd09ca1a4c187809709661b6c0c681f880d706542ae835d0eb2138429284e5033a0c3c1818f2102920d7431f824b22520dec36d8601052501a61df80c280cf34f42678de880c31244305848f0516115c166862480b315147cf404b85962b6a023c65715ea02d451d40438aae0ecc7079004807b00442fa401d84de015410e8d6e802317cc12d85b30b62097400886b11af2015464d4011991a01546ae400d801a32a410e8dca801b01541078cb280170a3c7db400180160afc0088501003a00340008bcb1562306c07f8b46806714e40d240298a022f0200ec17f0146002a008c00b06b200440068bc280270d441ac8b8c802301842ae801102520342008c2bf00160d641a2863f004a06aa006c00b213a000454c8c0500170184006801100150036000800d133200344f989db0ab60b040cd84a3057e26e2006c061001600340a68061095e3fdc00e803d0026153c2a18efd05823bc40fc856102da00a40cd83b1032d00a65e184ed1781007601480c700c212bc2ba803d00263fdc2a785431dfa0b04716817304aa3c2c77883a3057e0d8400e83090c7e0efc0ea844d059e05b4034819b032d00a603084af007a150c77e88ad025602ac1b0802903aa0b3c03084af0aea3fdc2918521058200ca01ec061095e05dc2a181230132023c2468fef115900ce7788f0b07460c241c38255066a010a014c001057e0d843b781d48027000403084af1562150c77e8012803b404c1b08ff902a9004e2768ab2801b01840058543095e3bf4009808b0019004e0308011895e05442ba400d857e018400580250c7e003404c8543095e) (ReplayFast.packedGroup 6 0x7a02ec001002e125c0924055802e022c0558e590122015426a8f82803b00740718054803f00044b68001003d01066cb86ad1b4d007e00f8978805b1b6c07a401f80ba00044bf801f00820e3c016834f016204dc000887712b900b6000801f01aa25a200fc00100820e3c0ec801f00de25dc10183cf0eee1de4730880901e20004708873112fe084c0164041800201044a4405d80ba01be000807100de25e2038c0170235009e0c7802680df02fc1174007822a001a036c01701f500b670f802c80cb00ac032406181160182009c0130f9901a6002856080b700ac23140598056300a022c005229d00fe00281ce8077023c366402b8002010200fc3bf00020ecc4a6401b8002117c00d8a310722043c3e440178002005c01d838f018a01a200bc001002e030c00f80c500e2280a00fc001002e00fc00f87871c3a1fec3c0896d018a01c44578948803f000401f863f018604140158641000200fc062801700e2007c7fd8b2d1ef6286a01fc001018a007c01d80cb000200ec062801f2212005c0388a2701a6000406280710a423fa4094838b00a6288201dcbc1000203140b3402b978e0004062801700e2007c0ad8a4c804f00140ea401780020314357803f008a024c01d802b077e005c2a78f8f0ff21ce40ff816d047a009a022c0010056031400f80c3180a0c9a01fc02b01264444000802b077e031485d801e804f0314013403b80020314073802b077e007c05d821e8057030c54c8001018a007c061900902fa1fea00bc25b000200fc01580d900b2011406280170076460c02d8e931e7601bc71c80e903161d4c8988c811285016e00b805b00b100ee062803a802f000401f8017018a007c75b807d0eba01b203ec059005603148c185bb00fa0d8c14281650cfe162473b8e931e7601bc106818b013501f606280c306b60bfc0d4818b020101b627b801480b717843f84059807e096412d8102807f000402280bf007e0052022c0c5008a4574736813500a90116000804501320314061801f020e097c02c801d099631bc863404580020314061801f008a021c04190c70b6631bc73f84ca808b031402d402b8056011202dc13503e1011606280ea805700ac02280d9165638b42c94045805602fc02283a9074a18aa022c0010a2e00ac05f80db0132031400f80ef0142456482084630b1215fc053816b1d26016a015c02b018603140d4835b005601140798517018a030c63783451dca01b437e8389011201f44f94089800219f4062801f018602246d740f38056011404c80d8808b430c231402b8002031400f851f0a2e011405f848b01e61b6c81890c304fa029c1428589005503ce07b8045802a03cc04c8259008903ce000801b1b261b6c2d0859281270004062809281c710fc091403f818a00fa04fc17519a9026e00089f301860414143407780020b0a035c5d50bb9019e000865f00ed01960e7871902d100ee22587f0800f019c6ce803b000e0014035400b8186002a01dc00704b206c403380170002026c003809f007601940b7409f9a7635b40da8d26813700040038005000e027c071808b015a0314093406b803227ca017c0010275001e003813302e200bc0358ded04563312035c201038a32fa017d15d018a026c0458246800f019c003802f01e601ac72c813c81e730d41008c7a800f019c03580011a76047c267801f09ca03cc1b58111000e3a640a186a71989050e1008db519fa36f42d382810835047e66782011bf1019e03380011a76133403a801e80cf0004091807500b2019c00f4115818a047a076c25d033d03ae000801f0452000400f822513d9009e19f8eeb04ee009a006c44d001900865e08143033600841b287791cc212145f640218336050c0758021092e1cac73087150ef204547f483cf01ce2ac41d580ec80430d142428bf315ee0d3c1ac8b9b002a035455890b300422ce20a1c00112fe25dc4ac853712dd04fe4578e63221504b6000801a824f007c6c484cd1a75049600d811b811602aa03dc4e500f61604178410f949a18d450d40918122325410e8d80820f367410d8d8880af041c4f789091786304c55980571491041e0848107133227d4070898c8213276c6028a98820f0d6460289c507222ae2078c00112a1039600080e5056d0226362882b011103862a0839d0ab2076c34583bf07ba39cc7fd8fbb0fe61fe473082570e7207dc0ff40cb8766054a063c12d0422079c678408584da07140f38cf48107020c042409780aa102c0cf407f8002038202dc05b001101a6021801e8037006c00a80690a02302a034c097021201fc250801b002a01a424b80bd180a25ea05ec08f01e1025e03f84a10036005424b8127012e0ecc82c8978812f032c4a4407f8036005403f8aa7024e125c065809704862fb203fc01b092e00546028107003d006e24b8069024e023c063811b00fe025c1c781090ab6006c4bb88af1c2e1de40878e6122162fb200dc55b071e128c2508537017a25744ab834f1dea006c4b4410992a2128455340979292128451d407f892e01a4093808f018e046c5f9897f156e1f9c5264069827e01a4092801480d301fc09f8097021212844c0895100d22522084c13f1832025c526839d12fe121439787ed024e4234605409780fe042455b8497012e03c411f410980fe04fc250898112a2049c42784fd0fd9))) (q (q (ReplayFast.packedGroup 6 0xd405980768027001401780110166016c02c80e9019d00460038038801f01b4051400ba13a017a004ca31000f001c27b805e800f028c004800704ba096c01840078012001c04781e5001601c42208011008a0964341400b801e00240118007011e07940d880710316002c06e81b700260474201850102ca0794182829303060082009c1e501ba023c03e816503f2007c043801705760612007c0090046001c35b81e50362003c0c5802501ba004c15a82b1055a01cc06580370f6a0a540b240378de60592009c005000e023c03e8013006e007c0438aa6806f06dc07a8643192a06e46994025800a18fc02681b6801f033c004c007017a0024007401f8d8e099200bc08701262bd2007c023001d002601d801f0046001c04781e503620e9c00480ff002e0094124803d00820bf415d8183006e18fc14984d509ae179a020c00503620d8c35f90570b920514558403d85fe0592012c269035a103c08e4017800e07940d8825b035a05941d380ff060a19d40c18278801300ec011800703ca06c4310861d002e1b1c035800904b61fc419782bb0772009402040098f6a09ac00481391f46029200bc017000d00ee224844104b20014003808f00fa094c00f802303ca1ed413486c90d8e135c32c8099006e01dc04a814f01e2337c66d848719b100de079829a803f007c01ac005005f1404558401f834202bc00f4025804a03640c2401f8a0200a45d1838f11e214241ed400781461b6c00f838f005e0454003402f803e0d641b287791cc203140988bec803f2f243f48bc080272f1c1218c0a801b001455b4007895a017a002c0050056007c002802b000e0ec431689ed001a0ec4002802b000e004c4f94005800e001451883b10c5a291a011c0370145004e25c8c0a801b001c35e83b106b2427438b84950db6017c5f681150145001e003800d00260aec573835906ca06f42ad87e50eee2b6c07387311c221a7480280fd1c39004e00681fb0ab6004c5e380e306b21f92009c0b10a022cf2006c00d000a284415d8005149a02c450d400d83f600ac4d382bb0382026c7dc4007800e008c0098035001a00ac4ed89f3005e0ec41c688eb00321ddc2ad83db01620edc3988e111c2e07fc4e789b90c5e0b24802400d800a003451840398a02291a01ac0230026028a011c1fb00be008c0d887970211008e0028023046628c2011c02b0466276a009c013000a28c4015801f8052276a009c8eb0eee1df43988e110e2a0174006802b0ab6029c34e90050a4a12f425d816d0d0a139420184050026005400f80890a022fb200fc1b90105004e05f80a1031a035c030400d800a23ac3bb8e110e620e342ad83db0d3a087c05690051c3a289c0b680e7028e286a003c005149e00ac4fa850118190016002806d001a0ec40f28007003e036409f8bec801b001c0f28005001a01b45dd8ae7178e037c16f8e6100d22cb2006c005000e003405f8015001f14040f28020801b003400381e5001e007c0968ce0801f00140068007006e003c05d807704b2023410580950172008c00982d5162d003e02f8559001a001c0f281fb01ce03dc0c880a9013e276a006c005000e0794036807e800b001c0f2800d013a003c0618481000a379400e4005813a1204002801c801f003404e8e59001e00d402a8123000a337c10e8c7e806b001c0f2809301520e3c01a804300bd00d600380030095003e0518007134e276c049813f13d90036007800703ca00d401d848f0186011c01c800c807701fc00f80c70246021201ac071011601e2007c007001e01c4003808108fe00d4097803d012d00d6040847f003a00d473680ec806b00d40408e5900ea015201ac007006a020423f801d0d8e00140318d1f014627b201ac07d001f022c047862a800f001c01a8015001e0ec41ac80d320b22fb201ac00700ca2eec043853f11aa2f1c02b812d016e2f2435b803b074e0484301861d0cca01bc59680691cc21e5405580db016a11bc236836716b6144c22a80350f420a4c0298bc10b822e340a083e9223203ac2bd40698fe61ccc7c7869d0d0a1a340b680c11719019600382bb00d1015e00783b12302001c02b806500d2014c06c82cb173101a61c783b101b22fcc3ee8b3680cb03645b3405787621c441aa877901a6398446f8bec801f2f1c05882bb1659001e03680072302003c02ac0a3044e08bc02f808b00e2012400e847301de024460589ed0032313c09e80550fe201a40324049800a27b2007c123014608bc02489ec800f171402b8bc9071e22bc0218777001e1cc4413800680af1714045805701c2046402f4057873a156c0f281fb03621fa402b8007178205b42c240a99462024c5734017811e01f2006c00d0e8e05ca005c01701c90006000800a808f0004054401f808e007a07bc001034d03d6086801e81e7005c0bc40d1802e0342078c245003d03be00b871c81d71bbc00f40e980022e4a007c001001d038e213801e80c7000403140dd8002058a06dc0dd003d03665fe801e81a745c400f40cb8412007a062d10d003d030e00091308177320400f40b999a2007a05bc735003d02d60f4801e816342cc00f40ad8a1a007a055c485003d029e00b90aa8143005c14b409b80020c9a04cc017066d024e05a801e811302e400f4087816e007a041c117003d01f600b80ac80e3005c055406f8216) (ReplayFast.packedGroup 4 0x24002904f00050026154800501aa000a003c02b000b00140038014800b000c06880bf000a002406a800b001a413c0c78877019a01d4033807a801b000c00480d50551002e00280d1017e0072004c00701a202fc11789ec800b001c06880bf045e0122001c00515320ecc001898f000a003c0044003800a034400180bf001200ac3bc8e6100160314501400b800a2a9a001c0050012002c346868b00be000c547400b800a2a64002800713320014005804d076600ac00682bb02510036002802b140600143bb8e112012017c36a85090ef61bdc3bc8e61001a03641c781eb154e001406880bf00060064547834f0d6a2ac2005c00b000e00141d990f9079e0e3c00880151322382c4c34011800a0ecc1e7838f001f00ac501400b8766444c3bb4009800e00144cc4007800a003c0038ab100520d641b287790fc642340028ab8800f0044003800f149e001c0058a11002600241ac8033148d004e0078007146a29545308359175e3eba005c0a3002e004c00786db022a002a00bc0110011004e00780070022004c1ac80170a02295a00bc33b147a29545d7884e8027003c0038011146a28bc51b82bb00350046016800f8022003c2d0803500260e8c0898b2b20be005c07c8157009e032427b80a300be057c31e840500a21dac09540178022)) (q (ReplayFast.packedGroup 1 0x600180090002001c0b44003801a00fc0024001801a00040014009801603a4004800510ee000a007c0090006009c002400d801200140c780028017) (ReplayFast.packedGroup 0 0x40028361001d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23546 : (runProg 6 (evenMask 217) (s23546,get4 s23546 0) p23546).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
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
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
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
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h39 h44 h60 h63 h64 h80 h84 h88 h96 h103 h106 h108 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s23546 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3983,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z748 u16 16),Z5064,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1791 u39 39),Z5805,(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z2731⟩,⟨⟨(R Z165 u20 20),(R Z4238 u120 120),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1114,Z5238,Z1114,Z1114⟩,⟨Z1963,(R (R Z6733 u16 16) u80 80),Z1963,Z1963⟩,(R Z2997 u106 106)⟩,⟨⟨(R Z348 u103 103),(R (R (R Z4621 u39 39) u103 103) u106 106),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1350,(R (R Z5483 u39 39) u103 103),Z1350,Z1350⟩,⟨(R u60 (R u44 Z2258 44) 60),(R (R Z7068 u16 16) u80 80),(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,Z3351⟩,⟨⟨Z536,(R (R Z4881 u39 39) u103 103),Z536,Z536⟩,⟨(R u93 Z1494 93),Z5638,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2508 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4066,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z904 u20 20),(R (R Z5119 u39 39) u103 103),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u44 Z1827 44),(R Z5845 u106 106),(R u44 Z1827 44),(R u44 Z1827 44)⟩,Z2778⟩,⟨⟨(R u1 Z195 1),(R (R Z4390 u39 39) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1161,(R Z5266 u96 96),Z1161,Z1161⟩,⟨Z2046,Z6813,Z2046,Z2046⟩,(R u60 Z3054 60)⟩,⟨⟨(R u88 Z389 88),(R (R Z4644 u39 39) u103 103),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1375,Z5519,Z1375,Z1375⟩,⟨(R u109 Z2320 109),(R (R Z7196 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3424⟩,⟨⟨Z557,Z4954,Z557,Z557⟩,⟨(R u93 Z1532 93),Z5678,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2526 49),(R (R Z7480 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4135,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z971 84),Z5160,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1851,(R (R Z6296 u16 16) u80 80),Z1851,Z1851⟩,(R (R (R Z2838 u103 103) u120 120) u127 127)⟩,⟨⟨Z269,Z4478,Z269,Z269⟩,⟨(R u88 (R u84 Z1239 84) 88),(R Z5296 u106 106),(R u88 (R u84 Z1239 84) 88),(R u88 (R u84 Z1239 84) 88)⟩,⟨(R u44 Z2150 44),Z6869,(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z466,Z4742,Z466,Z466⟩,⟨Z1411,(R (R Z5561 u39 39) u103 103),Z1411,Z1411⟩,⟨(R u45 Z2339 45),(R (R Z7400 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3491⟩,⟨⟨(R u44 Z581 44),(R (R Z4983 u39 39) u103 103),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 Z1590 93),(R (R (R (R Z5725 u39 39) u96 96) u103 103) u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2575,Z7708,Z2575,Z2575⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4174 u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1039 84),(R Z5188 u120 120),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1936,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1936,Z1936⟩,(R u113 Z2934 113)⟩,⟨⟨Z297,(R Z4536 u96 96),Z297,Z297⟩,⟨Z1316,Z5449,Z1316,Z1316⟩,⟨(R Z2237 u108 108),(R (R Z6938 u16 16) u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127)⟩,⟨⟨Z506,Z4821,Z506,Z506⟩,⟨(R u84 Z1453 84),(R Z5606 u96 96),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2421 109),(R (R Z7436 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3538⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5010 u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5762 u39 39) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2615 113),(R Z7775 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4022 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z774 u80 80),Z5068,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1813 u103 103),(R (R (R Z5818 u39 39) u103 103) u106 106),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2744⟩,⟨⟨(R u84 Z175 84),Z4318,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R Z1119 u24 24),(R Z5243 u120 120),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1969,Z6774,Z1969,Z1969⟩,(R u63 (R u60 Z3004 60) 63)⟩,⟨⟨(R Z352 u103 103),(R (R Z4625 u39 39) u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1355,(R Z5489 u106 106),Z1355,Z1355⟩,⟨(R u45 Z2297 45),(R (R Z7074 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3359⟩,⟨⟨Z542,Z4907,Z542,Z542⟩,⟨Z1500,(R Z5648 u120 120),Z1500,Z1500⟩,⟨(R u113 Z2512 113),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4091 u39 39) u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z921 84),(R Z5131 u106 106),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1831,(R Z5858 u120 120),Z1831,Z1831⟩,(R Z2783 u120 120)⟩,⟨⟨(R u65 Z227 65),Z4422,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1172 u24 24),(R Z5278 u106 106),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z2051 u39 39),Z6840,(R Z2051 u39 39),(R Z2051 u39 39)⟩,(R u60 Z3061 60)⟩,⟨⟨(R u88 Z398 88),(R Z4656 u106 106),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1388,Z5527,Z1388,Z1388⟩,⟨(R u109 Z2324 109),Z7278,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3454⟩,⟨⟨Z561,Z4960,Z561,Z561⟩,⟨(R u93 Z1536 93),(R (R (R Z5683 u39 39) u103 103) u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2530 49),(R (R Z7484 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4154,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u84 Z1020 84) 88),(R (R Z5166 u39 39) u103 103),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1863,(R (R Z6312 u16 16) u80 80),Z1863,Z1863⟩,Z2852⟩,⟨⟨Z281,Z4490,Z281,Z281⟩,⟨(R u29 Z1260 29),Z5426,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2189,Z6875,Z2189,Z2189⟩,Z3197⟩,⟨⟨Z476,(R (R Z4760 u39 39) u103 103),Z476,Z476⟩,⟨Z1416,(R Z5567 u106 106),Z1416,Z1416⟩,⟨(R u109 Z2363 109),(R (R Z7409 u16 16) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3498⟩,⟨⟨Z599,(R Z4991 u96 96),Z599,Z599⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R (R Z5730 u39 39) u96 96) u103 103),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2586 49),(R Z7732 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4198,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1076 93),Z5213,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1945,Z6534,Z1945,Z1945⟩,Z2953⟩,⟨⟨Z302,(R (R Z4559 u39 39) u103 103),Z302,Z302⟩,⟨Z1327,(R Z5459 u96 96),Z1327,Z1327⟩,⟨(R u44 Z2243 44),(R (R Z6943 u16 16) u80 80),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3319⟩,⟨⟨(R Z510 u106 106),(R (R Z4841 u39 39) u103 103),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u29 Z1470 29),(R Z5618 u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2469,(R (R Z7441 u16 16) u80 80),Z2469,Z2469⟩,Z3572⟩,⟨⟨(R Z693 u16 16),Z5023,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1729,(R Z5775 u120 120),Z1729,Z1729⟩,⟨Z2628,(R Z7796 u64 64),Z2628,Z2628⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4032,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5094 u39 39) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1818,(R (R (R Z5824 u39 39) u103 103) u120 120),Z1818,Z1818⟩,Z2749⟩,⟨⟨(R u84 Z181 84),(R Z4342 u106 106),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1131,(R Z5251 u106 106),Z1131,Z1131⟩,⟨Z1974,(R (R Z6784 u16 16) u80 80),Z1974,Z1974⟩,(R u63 Z3018 63)⟩,⟨⟨Z360,(R (R Z4630 u39 39) u103 103),Z360,Z360⟩,⟨Z1359,(R Z5495 u120 120),Z1359,Z1359⟩,⟨(R u45 Z2305 45),(R (R Z7079 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3392⟩,⟨⟨Z546,Z4922,Z546,Z546⟩,⟨(R u29 Z1504 29),(R Z5657 u96 96),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2516 113),(R (R Z7466 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4104,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z934,(R (R (R Z5140 u39 39) u96 96) u103 103),Z934,Z934⟩,⟨(R u44 Z1835 44),Z6006,(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R u63 Z2789 63)⟩,⟨⟨Z255,(R (R Z4439 u39 39) u103 103),Z255,Z255⟩,⟨(R u88 Z1181 88),(R (R (R Z5285 u39 39) u103 103) u106 106),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2074,(R Z6847 u64 64),Z2074,Z2074⟩,(R u60 (R u44 Z3068 44) 60)⟩,⟨⟨(R u1 Z414 1),Z4686,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1401,(R Z5537 u96 96),Z1401,Z1401⟩,⟨(R u45 Z2331 45),(R (R Z7298 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3460⟩,⟨⟨Z565,Z4967,Z565,Z565⟩,⟨(R u29 Z1556 29),Z5693,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2550 113),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4162 u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 (R u84 Z1026 84) 88),(R Z5172 u106 106),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨(R Z1869 u108 108),(R (R Z6328 u16 16) u80 80),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨Z287,(R Z4514 u96 96),Z287,Z287⟩,⟨(R u93 Z1286 93),(R (R Z5435 u39 39) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2209,(R (R Z6886 u16 16) u80 80),Z2209,Z2209⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z483,(R (R Z4776 u39 39) u103 103),Z483,Z483⟩,⟨(R u60 Z1423 60),Z5579,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2383 45),(R (R Z7415 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3505⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4996,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5736 u96 96) u106 106),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2590 49),Z7737,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4218,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1088 93),Z5217,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1950,Z6552,Z1950,Z1950⟩,Z2965⟩,⟨⟨Z317,(R (R Z4592 u39 39) u103 103),Z317,Z317⟩,⟨Z1336,Z5467,Z1336,Z1336⟩,⟨(R u60 (R u44 Z2248 44) 60),Z6992,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,Z3325⟩,⟨⟨Z517,(R Z4854 u96 96),Z517,Z517⟩,⟨(R (R u29 Z1483 29) u61 61),Z5623,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z7445 u16 16) u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3591⟩,⟨⟨(R Z718 u80 80),(R (R Z5031 u39 39) u103 103),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1751,(R (R Z5791 u39 39) u103 103),Z1751,Z1751⟩,⟨(R u84 Z2664 84),Z7833,(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4050,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5100,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u44 Z1823 44),(R (R (R Z5833 u39 39) u103 103) u120 120),(R u44 Z1823 44),(R u44 Z1823 44)⟩,Z2754⟩,⟨⟨Z185,Z4362,Z185,Z185⟩,⟨(R u88 Z1137 88),(R (R (R Z5260 u39 39) u96 96) u103 103),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2041,(R (R Z6789 u16 16) u80 80),Z2041,Z2041⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z380,(R (R (R Z4635 u39 39) u103 103) u120 120),Z380,Z380⟩,⟨Z1368,Z5509,Z1368,Z1368⟩,⟨(R u109 Z2314 109),Z7159,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3399⟩,⟨⟨Z551,(R (R Z4929 u39 39) u103 103),Z551,Z551⟩,⟨(R u29 Z1508 29),(R (R Z5672 u39 39) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2521 113),(R (R Z7476 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4122,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z959 u20 20),(R (R Z5149 u39 39) u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1845,(R (R Z6044 u16 16) u80 80),Z1845,Z1845⟩,(R (R (R Z2834 u103 103) u120 120) u127 127)⟩,⟨⟨Z263,Z4452,Z263,Z263⟩,⟨Z1200,(R (R Z5290 u39 39) u103 103),Z1200,Z1200⟩,⟨(R u45 Z2084 45),(R Z6855 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u65 Z447 65),Z4737,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1407,(R Z5552 u106 106),Z1407,Z1407⟩,⟨(R u45 Z2335 45),(R (R Z7305 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3465⟩,⟨⟨(R u44 Z574 44),(R (R Z4971 u39 39) u103 103),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R (R Z5709 u39 39) u96 96) u103 103),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2555 113),Z7591,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4166,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 (R u84 Z1032 84) 88),Z5178,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨(R u109 Z1906 109),(R (R Z6338 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2921 113)⟩,⟨⟨Z293,(R (R (R Z4523 u39 39) u96 96) u103 103),Z293,Z293⟩,⟨Z1304,Z5445,Z1304,Z1304⟩,⟨Z2232,(R (R Z6933 u16 16) u80 80),Z2232,Z2232⟩,(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨⟨Z496,(R Z4806 u106 106),Z496,Z496⟩,⟨(R u60 Z1432 60),Z5593,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2395 45),(R (R Z7421 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3530⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5003 u96 96),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5745 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2604 113),Z7754,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3860⟩⟩,⟨⟨⟨Z159,(R Z4226 u106 106),Z159,Z159⟩,⟨Z1102,Z5226,Z1102,Z1102⟩,⟨Z1957,Z6656,Z1957,Z1957⟩,(R (R Z2993 u106 106) u124 124)⟩,⟨⟨Z334,Z4603,Z334,Z334⟩,⟨Z1345,Z5475,Z1345,Z1345⟩,⟨(R u44 Z2253 44),Z7010,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3335⟩,⟨⟨Z524,(R (R (R Z4876 u39 39) u103 103) u106 106),Z524,Z524⟩,⟨(R u93 Z1489 93),(R (R (R Z5628 u39 39) u103 103) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2490 49),(R (R Z7450 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3615⟩,⟨⟨Z722,(R Z5040 u106 106),Z722,Z722⟩,⟨(R Z1762 u106 106),(R Z5797 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2708 113),(R Z7842 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4018 u39 39) u103 103),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z771 u80 80),(R (R Z5065 u39 39) u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1799,(R Z5807 u120 120),Z1799,Z1799⟩,Z2734⟩,⟨⟨(R Z166 u20 20),Z4246,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1116 u24 24),(R (R Z5239 u39 39) u103 103),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1966,(R (R Z6749 u16 16) u80 80),Z1966,Z1966⟩,(R (R Z2998 u106 106) u124 124)⟩,⟨⟨(R Z349 u103 103),(R (R (R Z4622 u39 39) u103 103) u106 106),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1352,(R (R (R Z5484 u39 39) u103 103) u120 120),Z1352,Z1352⟩,⟨(R u60 (R u44 Z2259 44) 60),(R (R Z7069 u16 16) u80 80),(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,Z3352⟩,⟨⟨Z537,(R Z4884 u106 106),Z537,Z537⟩,⟨(R u93 Z1496 93),(R Z5639 u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2509 113),(R (R Z7456 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4070,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z906 u20 20),Z5121,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1828,(R (R Z5848 u106 106) u120 120),Z1828,Z1828⟩,Z2780⟩,⟨⟨(R u1 Z200 1),(R (R Z4391 u39 39) u103 103),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1165,Z5268,Z1165,Z1165⟩,⟨Z2048,(R Z6817 u64 64),Z2048,Z2048⟩,(R u60 (R u44 Z3055 44) 60)⟩,⟨⟨(R u88 Z391 88),(R Z4650 u106 106),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1380,(R Z5521 u96 96),Z1380,Z1380⟩,⟨(R u109 Z2321 109),(R (R Z7199 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3427⟩,⟨⟨Z558,(R Z4955 u96 96),Z558,Z558⟩,⟨(R u93 Z1533 93),(R (R (R Z5680 u39 39) u103 103) u106 106),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2527 49),(R (R Z7481 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4138,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z979,(R Z5161 u120 120),Z979,Z979⟩,⟨Z1854,(R (R Z6305 u16 16) u80 80),Z1854,Z1854⟩,Z2841⟩,⟨⟨Z270,(R (R Z4482 u39 39) u103 103),Z270,Z270⟩,⟨(R (R (R u88 Z1251 88) u96 96) u120 120),(R Z5303 u120 120),(R (R (R u88 Z1251 88) u96 96) u120 120),(R (R (R u88 Z1251 88) u96 96) u120 120)⟩,⟨(R u44 Z2151 44),Z6870,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z471,(R (R Z4743 u39 39) u103 103),Z471,Z471⟩,⟨Z1412,(R (R (R Z5562 u39 39) u103 103) u120 120),Z1412,Z1412⟩,⟨(R u109 Z2357 109),(R (R Z7405 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3493⟩,⟨⟨(R u44 Z585 44),(R Z4984 u106 106),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u93 Z1591 93),(R (R (R Z5726 u39 39) u96 96) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2576 49),Z7720,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4183,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1042,Z5210,Z1042,Z1042⟩,⟨Z1937,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1937,Z1937⟩,Z2942⟩,⟨⟨Z298,(R (R Z4538 u96 96) u120 120),Z298,Z298⟩,⟨Z1318,Z5452,Z1318,Z1318⟩,⟨(R Z2238 u108 108),(R (R Z6940 u16 16) u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R (R (R Z3316 u96 96) u120 120) u124 124)⟩,⟨⟨(R Z507 u106 106),Z4828,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R (R Z1462 u96 96) u124 124),(R (R Z5609 u39 39) u103 103),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨Z2435,(R (R Z7438 u16 16) u80 80),Z2435,Z2435⟩,Z3540⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5013 u39 39) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5763 u39 39) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2616 113),Z7782,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4023 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z776,(R Z5069 u120 120),Z776,Z776⟩,⟨(R Z1814 u103 103),(R (R (R (R Z5819 u39 39) u103 103) u106 106) u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2746⟩,⟨⟨Z176,(R Z4326 u96 96),Z176,Z176⟩,⟨(R Z1121 u24 24),Z5245,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1971,(R (R Z6779 u16 16) u80 80),Z1971,Z1971⟩,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨Z353,(R (R Z4626 u39 39) u103 103),Z353,Z353⟩,⟨Z1356,(R (R Z5490 u106 106) u120 120),Z1356,Z1356⟩,⟨(R u45 Z2299 45),(R (R Z7076 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3375⟩,⟨⟨Z543,Z4912,Z543,Z543⟩,⟨(R u29 Z1501 29),(R Z5653 u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2513 113),(R (R Z7462 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4092 u39 39) u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z923 84),Z5132,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u44 Z1832 44),(R Z5864 u120 120),(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R Z2784 u120 120)⟩,⟨⟨(R u65 Z232 65),(R Z4426 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1177 88),Z5279,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z2067,Z6842,Z2067,Z2067⟩,(R u60 (R u44 Z3062 44) 60)⟩,⟨⟨(R Z401 u80 80),(R (R Z4660 u106 106) u120 120),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1390,(R Z5532 u96 96),Z1390,Z1390⟩,⟨(R u109 Z2328 109),Z7288,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3455⟩,⟨⟨Z562,Z4961,Z562,Z562⟩,⟨Z1553,(R (R Z5685 u39 39) u103 103),Z1553,Z1553⟩,⟨(R u49 Z2531 49),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4158 u39 39) u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 (R u84 Z1021 84) 88),(R (R Z5167 u39 39) u103 103),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨(R Z1865 u108 108),(R (R Z6314 u16 16) u80 80),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨Z282,Z4491,Z282,Z282⟩,⟨(R u29 Z1261 29),(R Z5432 u96 96),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u44 Z2197 44),(R Z6877 u64 64),(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3207⟩,⟨⟨Z477,Z4771,Z477,Z477⟩,⟨(R u60 Z1417 60),Z5572,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2364 109),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3500⟩,⟨⟨Z605,Z4992,Z605,Z605⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5732 u96 96) u106 106),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2587 49),Z7733,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4202,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1077 93),(R (R Z5214 u39 39) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1946,Z6536,Z1946,Z1946⟩,(R u60 Z2958 60)⟩,⟨⟨Z305,(R (R Z4560 u39 39) u103 103),Z305,Z305⟩,⟨Z1329,(R (R Z5460 u96 96) u120 120),Z1329,Z1329⟩,⟨(R u44 Z2244 44),(R (R Z6944 u16 16) u80 80),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3320⟩,⟨⟨(R Z511 u106 106),(R Z4842 u106 106),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u29 Z1473 29),Z5619,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2475,(R (R Z7442 u16 16) u80 80),Z2475,Z2475⟩,Z3574⟩,⟨⟨(R Z694 u16 16),Z5024,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1730,Z5781,Z1730,Z1730⟩,⟨(R u60 Z2639 60),Z7803,(R u60 Z2639 60),(R u60 Z2639 60)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4034 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5096,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u44 Z1820 44),(R (R Z5826 u39 39) u103 103),(R u44 Z1820 44),(R u44 Z1820 44)⟩,Z2750⟩,⟨⟨Z182,Z4350,Z182,Z182⟩,⟨(R u88 Z1133 88),Z5253,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1975,(R (R Z6785 u16 16) u80 80),Z1975,Z1975⟩,Z3041⟩,⟨⟨Z366,(R (R Z4631 u39 39) u103 103),Z366,Z366⟩,⟨Z1360,Z5497,Z1360,Z1360⟩,⟨(R u45 Z2306 45),(R (R Z7080 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3393⟩,⟨⟨Z547,Z4923,Z547,Z547⟩,⟨(R u29 Z1505 29),(R Z5658 u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2517 113),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4106 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z936,(R Z5143 u96 96),Z936,Z936⟩,⟨(R u44 Z1836 44),Z6012,(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R u63 Z2792 63)⟩,⟨⟨Z260,(R Z4442 u106 106),Z260,Z260⟩,⟨(R u88 Z1182 88),(R (R Z5286 u39 39) u103 103),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R (R Z2079 u103 103) u120 120),Z6848,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,(R u60 (R u44 Z3072 44) 60)⟩,⟨⟨(R u65 Z434 65),(R Z4693 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1404,Z5542,Z1404,Z1404⟩,⟨(R u45 Z2332 45),(R (R Z7301 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3462⟩,⟨⟨Z567,(R Z4968 u96 96),Z567,Z567⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5694 u120 120),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2551 113),Z7553,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4163 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1027 84) 88),(R Z5173 u106 106),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨(R Z1870 u108 108),(R (R Z6330 u16 16) u80 80),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u49 Z2895 49)⟩,⟨⟨Z288,(R Z4518 u96 96),Z288,Z288⟩,⟨(R u93 Z1287 93),Z5438,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2229,(R (R Z6902 u16 16) u80 80),Z2229,Z2229⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z486,(R Z4777 u106 106),Z486,Z486⟩,⟨Z1425,(R (R Z5590 u39 39) u103 103),Z1425,Z1425⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z7417 u16 16) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3506⟩,⟨⟨(R Z615 u108 108),Z4997,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5738 u96 96),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2591 49),(R Z7740 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3841⟩⟩,⟨⟨⟨Z139,(R (R Z4222 u39 39) u103 103),Z139,Z139⟩,⟨Z1091,(R Z5218 u120 120),Z1091,Z1091⟩,⟨Z1951,Z6578,Z1951,Z1951⟩,Z2971⟩,⟨⟨(R Z323 u39 39),(R Z4594 u106 106),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1337,Z5471,Z1337,Z1337⟩,⟨(R u60 (R u44 Z2250 44) 60),Z6993,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,Z3328⟩,⟨⟨Z518,(R (R Z4860 u39 39) u103 103),Z518,Z518⟩,⟨(R u93 Z1484 93),(R (R (R Z5625 u39 39) u103 103) u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2485 u80 80),(R (R Z7447 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3596⟩,⟨⟨(R Z719 u80 80),(R (R (R Z5032 u39 39) u103 103) u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1759 u106 106),(R (R (R Z5792 u39 39) u103 103) u120 120),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u84 Z2670 84),Z7834,(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4051,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5107 u39 39) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1824,(R (R Z5839 u106 106) u120 120),Z1824,Z1824⟩,Z2768⟩,⟨⟨(R u84 Z186 84),Z4370,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1146,(R (R Z5261 u96 96) u106 106),Z1146,Z1146⟩,⟨Z2042,(R (R Z6790 u16 16) u80 80),Z2042,Z2042⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R u88 Z382 88),(R (R (R Z4636 u39 39) u103 103) u120 120),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1369,(R (R Z5513 u39 39) u103 103),Z1369,Z1369⟩,⟨(R u109 Z2315 109),(R (R Z7173 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3412⟩,⟨⟨Z554,(R Z4930 u106 106),Z554,Z554⟩,⟨(R u29 Z1509 29),(R Z5673 u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2522,(R (R Z7477 u16 16) u80 80),Z2522,Z2522⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4123,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z960 u20 20),(R (R Z5157 u39 39) u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1847,(R (R Z6110 u16 16) u80 80),Z1847,Z1847⟩,(R (R Z2835 u120 120) u127 127)⟩,⟨⟨Z264,(R Z4454 u120 120),Z264,Z264⟩,⟨(R u88 (R u84 Z1228 84) 88),(R Z5292 u106 106),(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨(R u109 Z2121 109),Z6857,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z455,Z4738,Z455,Z455⟩,⟨Z1408,Z5554,Z1408,Z1408⟩,⟨(R u45 Z2336 45),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3467⟩,⟨⟨(R u44 Z575 44),(R Z4972 u106 106),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u29 Z1567 29),(R (R (R Z5717 u39 39) u96 96) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2556 113),Z7618,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4167,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 (R u84 Z1033 84) 88),(R Z5179 u120 120),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨(R u109 Z1917 109),(R (R Z6340 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u113 Z2927 113)⟩,⟨⟨Z294,(R (R Z4526 u96 96) u106 106),Z294,Z294⟩,⟨Z1307,(R (R Z5446 u39 39) u103 103),Z1307,Z1307⟩,⟨Z2233,(R (R Z6935 u16 16) u80 80),Z2233,Z2233⟩,(R (R (R (R Z3312 u96 96) u120 120) u124 124) u127 127)⟩,⟨⟨Z497,Z4816,Z497,Z497⟩,⟨(R u84 Z1441 84),(R (R (R Z5600 u39 39) u96 96) u103 103),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3531⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z5004 u39 39) u96 96) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5748 u96 96) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2605 113),Z7755,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3861⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4227 u106 106),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1105,(R (R Z5227 u39 39) u103 103),Z1105,Z1105⟩,⟨Z1960,(R Z6670 u64 64),Z1960,Z1960⟩,(R Z2994 u124 124)⟩,⟨⟨Z340,(R Z4606 u120 120),Z340,Z340⟩,⟨Z1347,Z5476,Z1347,Z1347⟩,⟨(R u60 (R u44 Z2254 44) 60),Z7023,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,Z3337⟩,⟨⟨Z531,(R (R Z4877 u39 39) u103 103),Z531,Z531⟩,⟨(R u93 Z1490 93),(R (R Z5630 u39 39) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2505 49),(R (R Z7451 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3616⟩,⟨⟨Z724,Z5042,Z724,Z724⟩,⟨(R Z1763 u106 106),(R Z5800 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2713 113),Z7849,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4019 u39 39) u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z772 u80 80),(R Z5066 u106 106),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1800,Z5809,Z1800,Z1800⟩,Z2742⟩,⟨⟨(R Z167 u20 20),Z4247,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R Z1117 u24 24),(R Z5240 u106 106),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1967,Z6759,Z1967,Z1967⟩,Z2999⟩,⟨⟨(R Z350 u103 103),(R (R (R Z4623 u39 39) u103 103) u106 106),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1353,(R (R Z5486 u39 39) u103 103),Z1353,Z1353⟩,⟨(R u60 (R u44 Z2261 44) 60),(R (R Z7071 u16 16) u80 80),(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,Z3355⟩,⟨⟨Z539,Z4896,Z539,Z539⟩,⟨(R u93 Z1497 93),(R Z5643 u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2510 113),(R (R Z7457 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4074,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z907 u20 20),Z5122,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u44 Z1829 44),(R Z5853 u120 120),(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R Z2781 u120 120)⟩,⟨⟨(R u65 Z221 65),Z4402,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1167,(R (R Z5269 u39 39) u103 103),Z1167,Z1167⟩,⟨Z2049,Z6835,Z2049,Z2049⟩,(R u60 Z3056 60)⟩,⟨⟨Z392,(R Z4651 u106 106),Z392,Z392⟩,⟨Z1382,(R (R Z5524 u39 39) u103 103),Z1382,Z1382⟩,⟨(R u109 Z2322 109),(R (R Z7200 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3451⟩,⟨⟨Z559,Z4957,Z559,Z559⟩,⟨(R u93 Z1534 93),(R (R Z5681 u39 39) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2528 49),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4143,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z980,Z5163,Z980,Z980⟩,⟨Z1856,(R (R Z6308 u16 16) u80 80),Z1856,Z1856⟩,Z2843⟩,⟨⟨Z275,(R (R Z4483 u39 39) u103 103),Z275,Z275⟩,⟨Z1254,(R Z5308 u120 120),Z1254,Z1254⟩,⟨(R u44 Z2152 44),(R Z6873 u64 64),(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R Z3183 u61 61)⟩,⟨⟨Z472,(R Z4744 u106 106),Z472,Z472⟩,⟨Z1413,(R (R Z5564 u39 39) u103 103),Z1413,Z1413⟩,⟨(R u109 Z2358 109),(R (R Z7407 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3495⟩,⟨⟨Z593,Z4986,Z593,Z593⟩,⟨(R u93 Z1593 93),(R (R (R Z5727 u39 39) u96 96) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2578 49),Z7721,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4184,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1044 29),(R Z5211 u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1940,Z6434,Z1940,Z1940⟩,Z2946⟩,⟨⟨Z299,(R Z4546 u96 96),Z299,Z299⟩,⟨Z1321,(R Z5455 u96 96),Z1321,Z1321⟩,⟨(R Z2239 u108 108),(R (R Z6941 u16 16) u80 80),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3317⟩,⟨⟨(R Z508 u106 106),(R (R Z4830 u39 39) u103 103),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u29 Z1468 29),(R Z5610 u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u44 Z2446 44),(R (R Z7439 u16 16) u80 80),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3564⟩,⟨⟨Z671,(R (R Z5021 u39 39) u103 103),Z671,Z671⟩,⟨Z1712,(R (R (R Z5764 u39 39) u103 103) u120 120),Z1712,Z1712⟩,⟨(R u113 Z2617 113),(R Z7786 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4024 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z830,Z5089,Z830,Z830⟩,⟨Z1815,(R (R (R Z5821 u39 39) u103 103) u106 106),Z1815,Z1815⟩,Z2747⟩,⟨⟨(R u84 Z177 84),Z4334,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u88 Z1124 88),Z5249,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1972,(R (R Z6782 u16 16) u80 80),Z1972,Z1972⟩,(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨Z354,(R (R Z4627 u39 39) u103 103),Z354,Z354⟩,⟨Z1357,(R Z5492 u106 106),Z1357,Z1357⟩,⟨(R u45 Z2301 45),(R (R Z7077 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3382⟩,⟨⟨Z544,(R (R Z4913 u39 39) u103 103),Z544,Z544⟩,⟨(R u29 Z1502 29),(R (R (R Z5655 u39 39) u96 96) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2514 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4094 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z924 84),Z5133,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u44 Z1833 44),(R (R Z5970 u16 16) u80 80),(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R Z2786 u120 120)⟩,⟨⟨Z244,Z4434,Z244,Z244⟩,⟨(R u88 Z1178 88),(R Z5281 u120 120),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z2069,Z6843,Z2069,Z2069⟩,(R u60 (R u44 Z3066 44) 60)⟩,⟨⟨Z406,(R Z4666 u106 106),Z406,Z406⟩,⟨Z1393,(R (R (R Z5534 u39 39) u96 96) u103 103),Z1393,Z1393⟩,⟨Z2329,(R (R Z7294 u16 16) u80 80),Z2329,Z2329⟩,Z3456⟩,⟨⟨Z563,Z4964,Z563,Z563⟩,⟨(R u29 Z1554 29),(R Z5687 u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2532 49),(R (R Z7486 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3763⟩⟩,⟨⟨⟨Z88,(R (R Z4159 u39 39) u103 103),Z88,Z88⟩,⟨(R u88 (R u84 Z1022 84) 88),(R (R (R Z5168 u39 39) u103 103) u120 120),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨(R Z1866 u108 108),(R (R Z6316 u16 16) u80 80),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨Z284,Z4506,Z284,Z284⟩,⟨(R u29 Z1273 29),Z5433,(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨(R u44 Z2198 44),Z6879,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3208⟩,⟨⟨Z478,(R Z4773 u96 96),Z478,Z478⟩,⟨Z1419,Z5575,Z1419,Z1419⟩,⟨(R u109 Z2365 109),(R (R Z7412 u16 16) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3501⟩,⟨⟨(R Z612 u80 80),Z4993,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5733 u96 96) u106 106),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2588 49),Z7735,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4206,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1082 93),(R Z5215 u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1947,Z6546,Z1947,Z1947⟩,(R u60 Z2959 60)⟩,⟨⟨Z308,(R Z4563 u106 106),Z308,Z308⟩,⟨Z1330,(R (R Z5465 u39 39) u103 103),Z1330,Z1330⟩,⟨(R u60 (R u44 Z2245 44) 60),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,Z3321⟩,⟨⟨Z512,(R (R (R Z4851 u39 39) u96 96) u103 103),Z512,Z512⟩,⟨(R u29 Z1474 29),Z5620,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2482 u108 108),(R (R (R Z7443 u16 16) u64 64) u80 80),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3575⟩,⟨⟨(R Z695 u16 16),(R (R (R Z5029 u39 39) u103 103) u106 106),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1735,(R (R (R Z5789 u39 39) u103 103) u106 106),Z1735,Z1735⟩,⟨(R u60 Z2645 60),(R Z7807 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4042,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5097,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1821,(R (R (R Z5828 u39 39) u103 103) u120 120),Z1821,Z1821⟩,Z2751⟩,⟨⟨(R u84 Z183 84),Z4352,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u88 Z1135 88),(R Z5254 u120 120),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1976,(R (R Z6787 u16 16) u80 80),Z1976,Z1976⟩,Z3045⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4632 u39 39) u103 103),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1362,(R Z5499 u120 120),Z1362,Z1362⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R (R Z7081 u16 16) u64 64) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3395⟩,⟨⟨Z548,Z4927,Z548,Z548⟩,⟨(R u29 Z1506 29),Z5663,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2518 113),(R (R Z7474 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4114,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z957 u20 20),(R (R Z5144 u96 96) u120 120),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1837,(R Z6026 u64 64),Z1837,Z1837⟩,(R u63 Z2796 63)⟩,⟨⟨Z261,Z4446,Z261,Z261⟩,⟨(R u88 Z1183 88),(R (R Z5287 u39 39) u103 103),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R (R Z2080 u103 103) u120 120),Z6850,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u65 Z440 65),(R Z4695 u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1405,(R (R Z5543 u39 39) u103 103),Z1405,Z1405⟩,⟨(R u45 Z2333 45),(R (R Z7303 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3463⟩,⟨⟨Z568,Z4969,Z568,Z568⟩,⟨(R u29 Z1564 29),Z5696,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2553 113),(R Z7556 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4164 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1028 84) 88),(R (R Z5174 u106 106) u120 120),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨(R u45 Z1879 45),(R (R Z6332 u16 16) u80 80),(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R u49 Z2902 49)⟩,⟨⟨Z290,(R (R (R Z4521 u39 39) u96 96) u103 103),Z290,Z290⟩,⟨(R u93 Z1292 93),(R Z5439 u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2230,(R (R Z6917 u16 16) u80 80),Z2230,Z2230⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z488,Z4803,Z488,Z488⟩,⟨(R u60 Z1426 60),(R Z5591 u106 106),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2386 45),(R (R Z7419 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3527⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5000,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5739 u96 96) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2602 113),Z7742,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3847⟩⟩,⟨⟨⟨Z141,(R (R Z4223 u39 39) u103 103),Z141,Z141⟩,⟨Z1095,Z5220,Z1095,Z1095⟩,⟨Z1954,Z6580,Z1954,Z1954⟩,Z2979⟩,⟨⟨Z328,(R Z4595 u106 106),Z328,Z328⟩,⟨Z1341,(R (R Z5473 u39 39) u103 103),Z1341,Z1341⟩,⟨(R u44 Z2251 44),Z6995,(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3331⟩,⟨⟨Z519,Z4863,Z519,Z519⟩,⟨(R u93 Z1485 93),(R (R Z5626 u39 39) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z7448 u16 16) u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3613⟩,⟨⟨(R Z720 u80 80),(R (R Z5034 u39 39) u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1760 u106 106),(R (R Z5794 u39 39) u103 103),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2675 u120 120) u124 124),Z7838,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4054,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5109,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1825,(R Z5841 u106 106),Z1825,Z1825⟩,Z2769⟩,⟨⟨(R u84 Z187 84),(R Z4378 u96 96),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1148,(R Z5263 u96 96),Z1148,Z1148⟩,⟨Z2044,(R (R Z6791 u16 16) u80 80),Z2044,Z2044⟩,(R Z3049 u124 124)⟩,⟨⟨Z383,(R (R Z4642 u39 39) u103 103),Z383,Z383⟩,⟨Z1370,Z5515,Z1370,Z1370⟩,⟨(R u109 Z2318 109),(R (R Z7191 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3413⟩,⟨⟨Z555,Z4932,Z555,Z555⟩,⟨(R u29 Z1510 29),Z5674,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2523 49),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4130,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z967 84),(R Z5158 u106 106),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1848,(R (R Z6234 u16 16) u80 80),Z1848,Z1848⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z265,Z4462,Z265,Z265⟩,⟨(R u88 Z1230 88),(R Z5293 u106 106),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R u109 Z2122 109),Z6858,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3158⟩,⟨⟨Z459,Z4739,Z459,Z459⟩,⟨Z1409,(R (R (R Z5559 u39 39) u103 103) u106 106),Z1409,Z1409⟩,⟨(R u45 Z2337 45),(R Z7369 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3488⟩,⟨⟨Z579,Z4974,Z579,Z579⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5718 u96 96) u106 106),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2557 113),(R Z7622 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4170,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 (R u84 Z1034 84) 88),(R Z5183 u120 120),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨(R Z1920 u103 103),(R (R Z6341 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u113 Z2928 113)⟩,⟨⟨Z295,(R (R Z4527 u96 96) u106 106),Z295,Z295⟩,⟨Z1309,(R Z5447 u106 106),Z1309,Z1309⟩,⟨Z2235,(R (R Z6936 u16 16) u80 80),Z2235,Z2235⟩,(R (R (R Z3313 u96 96) u124 124) u127 127)⟩,⟨⟨Z499,(R (R Z4818 u39 39) u103 103),Z499,Z499⟩,⟨Z1442,(R (R Z5601 u96 96) u106 106),Z1442,Z1442⟩,⟨(R u109 Z2409 109),(R (R Z7434 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3534⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5005 u96 96) u106 106),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5753 u39 39) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2612 113),(R Z7758 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3866⟩⟩,⟨⟨⟨Z163,Z4231,Z163,Z163⟩,⟨Z1112,(R Z5228 u106 106),Z1112,Z1112⟩,⟨Z1961,Z6694,Z1961,Z1961⟩,(R (R Z2995 u106 106) u124 124)⟩,⟨⟨Z343,Z4614,Z343,Z343⟩,⟨Z1348,(R (R (R Z5481 u39 39) u103 103) u106 106),Z1348,Z1348⟩,⟨(R u44 Z2255 44),(R Z7026 u64 64),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3339⟩,⟨⟨Z534,(R (R Z4878 u39 39) u103 103),Z534,Z534⟩,⟨(R u93 Z1492 93),(R Z5632 u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2506 113),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3617⟩,⟨⟨(R Z746 u16 16),(R Z5047 u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1788 u39 39),Z5802,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2714 113),(R Z7851 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4020 u39 39) u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z773 u80 80),Z5067,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1812 u103 103),(R (R (R Z5817 u39 39) u103 103) u106 106),(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2743⟩,⟨⟨Z172,Z4314,Z172,Z172⟩,⟨(R Z1118 u24 24),Z5242,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1968,(R (R Z6764 u16 16) u80 80),Z1968,Z1968⟩,(R u63 (R u60 Z3000 60) 63)⟩,⟨⟨(R Z351 u103 103),(R (R (R Z4624 u39 39) u103 103) u106 106),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1354,(R Z5488 u106 106),Z1354,Z1354⟩,⟨(R u60 (R u44 Z2262 44) 60),(R (R Z7073 u16 16) u80 80),(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,Z3357⟩,⟨⟨Z541,Z4904,Z541,Z541⟩,⟨(R u93 Z1499 93),Z5645,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2511 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4086,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z920 84),(R (R Z5130 u39 39) u103 103),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1830,Z5855,Z1830,Z1830⟩,(R Z2782 u120 120)⟩,⟨⟨(R u65 Z226 65),(R Z4406 u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1170 u24 24),(R (R Z5277 u39 39) u103 103),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2050,Z6839,Z2050,Z2050⟩,(R u60 (R u44 Z3060 44) 60)⟩,⟨⟨(R u88 Z395 88),(R Z4655 u106 106),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1383,Z5526,Z1383,Z1383⟩,⟨(R u109 Z2323 109),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3452⟩,⟨⟨Z560,(R (R Z4958 u39 39) u103 103),Z560,Z560⟩,⟨(R u93 Z1535 93),(R (R Z5682 u39 39) u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2529 49),(R (R Z7483 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4146 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z988,(R (R (R Z5165 u39 39) u103 103) u106 106),Z988,Z988⟩,⟨Z1860,(R (R Z6310 u16 16) u80 80),Z1860,Z1860⟩,Z2846⟩,⟨⟨Z277,(R Z4486 u106 106),Z277,Z277⟩,⟨(R u29 Z1255 29),(R (R Z5423 u39 39) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2156,Z6874,Z2156,Z2156⟩,Z3195⟩,⟨⟨Z475,(R Z4747 u120 120),Z475,Z475⟩,⟨Z1414,(R Z5566 u106 106),Z1414,Z1414⟩,⟨(R u109 Z2359 109),(R (R Z7408 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3496⟩,⟨⟨Z594,Z4989,Z594,Z594⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R (R (R Z5728 u39 39) u96 96) u103 103) u120 120),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u49 Z2579 49),Z7730,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4194,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1070 93),Z5212,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1943,(R Z6529 u64 64),Z1943,Z1943⟩,(R u60 Z2947 60)⟩,⟨⟨Z300,(R (R Z4557 u39 39) u103 103),Z300,Z300⟩,⟨Z1322,(R (R (R Z5456 u39 39) u96 96) u103 103),Z1322,Z1322⟩,⟨(R Z2240 u108 108),(R (R Z6942 u16 16) u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3318⟩,⟨⟨(R Z509 u106 106),Z4833,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u29 Z1469 29),(R (R Z5617 u39 39) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7440 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3566⟩,⟨⟨(R Z692 u16 16),(R Z5022 u106 106),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1723,(R (R Z5766 u39 39) u103 103),Z1723,Z1723⟩,⟨Z2626,Z7792,Z2626,Z2626⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4030,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5093,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1817 u103 103),(R (R Z5823 u39 39) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2748⟩,⟨⟨Z178,(R (R Z4338 u39 39) u103 103),Z178,Z178⟩,⟨(R u88 Z1125 88),(R (R Z5250 u39 39) u103 103),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1973,(R (R Z6783 u16 16) u80 80),Z1973,Z1973⟩,(R u60 Z3009 60)⟩,⟨⟨Z357,(R (R Z4628 u39 39) u103 103),Z357,Z357⟩,⟨Z1358,Z5494,Z1358,Z1358⟩,⟨(R u45 Z2303 45),(R (R Z7078 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3385⟩,⟨⟨Z545,Z4916,Z545,Z545⟩,⟨(R u29 Z1503 29),(R (R Z5656 u96 96) u106 106),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2515 113),(R (R Z7465 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4099,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z926,(R Z5139 u96 96),Z926,Z926⟩,⟨Z1834,Z5998,Z1834,Z1834⟩,Z2787⟩,⟨⟨Z247,Z4436,Z247,Z247⟩,⟨(R u88 Z1180 88),Z5283,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2071,Z6844,Z2071,Z2071⟩,(R u60 Z3067 60)⟩,⟨⟨(R u1 Z408 1),(R Z4678 u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1396,(R (R Z5535 u96 96) u106 106),Z1396,Z1396⟩,⟨(R u45 Z2330 45),(R (R Z7296 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3458⟩,⟨⟨Z564,Z4966,Z564,Z564⟩,⟨(R u29 Z1555 29),(R Z5688 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2549 113),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4160 u39 39) u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1024 84),(R (R Z5170 u39 39) u103 103),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1868 u108 108),(R (R Z6326 u16 16) u80 80),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨Z286,Z4507,Z286,Z286⟩,⟨(R u93 Z1281 93),Z5434,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2199 44),(R Z6883 u64 64),(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3209⟩,⟨⟨Z480,Z4774,Z480,Z480⟩,⟨(R u60 Z1420 60),(R Z5577 u120 120),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2382,(R (R Z7414 u16 16) u80 80),Z2382,Z2382⟩,Z3503⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4994 u39 39) u103 103),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z5734 u96 96) u106 106) u120 120),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2589 49),Z7736,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4210 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1083 93),Z5216,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1948,Z6548,Z1948,Z1948⟩,(R u60 Z2962 60)⟩,⟨⟨Z314,(R (R Z4591 u39 39) u103 103),Z314,Z314⟩,⟨Z1333,(R Z5466 u106 106),Z1333,Z1333⟩,⟨(R u44 Z2246 44),Z6988,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3323⟩,⟨⟨Z513,(R (R Z4852 u96 96) u106 106),Z513,Z513⟩,⟨(R u29 Z1477 29),(R Z5621 u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z7444 u16 16) u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3589⟩,⟨⟨Z714,(R (R Z5030 u39 39) u103 103),Z714,Z714⟩,⟨Z1736,(R (R Z5790 u39 39) u103 103),Z1736,Z1736⟩,⟨(R Z2651 u20 20),Z7813,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4043,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5098 u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1822,(R (R Z5830 u39 39) u103 103),Z1822,Z1822⟩,Z2752⟩,⟨⟨(R u84 Z184 84),(R Z4354 u120 120),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u88 Z1136 88),(R Z5259 u96 96),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2030,(R (R Z6788 u16 16) u80 80),Z2030,Z2030⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R (R Z4634 u39 39) u103 103) u120 120),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1365,Z5501,Z1365,Z1365⟩,⟨(R u109 Z2313 109),Z7131,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3397⟩,⟨⟨Z550,Z4928,Z550,Z550⟩,⟨(R u29 Z1507 29),(R (R Z5664 u39 39) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2519 113),(R (R Z7475 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4115,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z958 u20 20),(R Z5146 u96 96),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u44 Z1838 44),(R (R Z6042 u16 16) u80 80),(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R Z2810 u39 39)⟩,⟨⟨Z262,Z4450,Z262,Z262⟩,⟨(R u88 Z1184 88),(R (R (R Z5288 u39 39) u103 103) u120 120),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R (R Z2081 u103 103) u120 120),Z6851,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u65 Z441 65),Z4734,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1406,(R (R Z5551 u39 39) u103 103),Z1406,Z1406⟩,⟨(R u45 Z2334 45),(R (R Z7304 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3464⟩,⟨⟨(R u44 Z569 44),Z4970,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u29 Z1565 29),(R Z5698 u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2554 113),Z7562,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4165,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1031 84),(R Z5176 u106 106),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u109 Z1905 109),(R (R Z6333 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z2916 u61 61)⟩,⟨⟨Z291,(R (R (R Z4522 u39 39) u96 96) u103 103),Z291,Z291⟩,⟨(R u93 Z1293 93),Z5441,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2231,(R (R Z6932 u16 16) u80 80),Z2231,Z2231⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z491,(R (R Z4805 u39 39) u103 103),Z491,Z491⟩,⟨(R u60 Z1429 60),Z5592,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z7420 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3528⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z5002 u96 96),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5743 u96 96) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2603 113),(R Z7747 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3854⟩⟩,⟨⟨⟨Z152,(R (R Z4224 u39 39) u103 103),Z152,Z152⟩,⟨Z1101,(R Z5224 u96 96),Z1101,Z1101⟩,⟨Z1956,Z6606,Z1956,Z1956⟩,Z2990⟩,⟨⟨Z331,(R Z4596 u106 106),Z331,Z331⟩,⟨Z1343,(R Z5474 u106 106),Z1343,Z1343⟩,⟨(R u60 (R u44 Z2252 44) 60),Z7001,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,Z3333⟩,⟨⟨Z522,(R (R Z4868 u39 39) u103 103),Z522,Z522⟩,⟨(R u93 Z1486 93),(R (R Z5627 u39 39) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z7449 u16 16) u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3614⟩,⟨⟨(R Z721 u80 80),(R Z5036 u106 106),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1761,(R Z5796 u106 106),Z1761,Z1761⟩,⟨(R u49 Z2682 49),Z7840,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4062,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z883,Z5110,Z883,Z883⟩,⟨(R u44 Z1826 44),(R (R Z5843 u106 106) u120 120),(R u44 Z1826 44),(R u44 Z1826 44)⟩,Z2777⟩,⟨⟨Z189,Z4386,Z189,Z189⟩,⟨Z1160,(R (R Z5264 u96 96) u120 120),Z1160,Z1160⟩,⟨Z2045,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2045,Z2045⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R u88 Z385 88),(R (R Z4643 u39 39) u103 103),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1374,Z5516,Z1374,Z1374⟩,⟨(R u109 Z2319 109),(R (R Z7192 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3417⟩,⟨⟨Z556,Z4952,Z556,Z556⟩,⟨(R u93 Z1531 93),Z5675,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2525 49),(R (R Z7479 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4134,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z970 84),Z5159,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1850,(R (R Z6294 u16 16) u80 80),Z1850,Z1850⟩,(R (R (R Z2837 u103 103) u120 120) u127 127)⟩,⟨⟨Z267,(R Z4470 u96 96),Z267,Z267⟩,⟨(R u88 (R u84 Z1233 84) 88),(R (R Z5294 u106 106) u120 120),(R u88 (R u84 Z1233 84) 88),(R u88 (R u84 Z1233 84) 88)⟩,⟨(R Z2133 u106 106),(R Z6862 u64 64),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z465,Z4741,Z465,Z465⟩,⟨Z1410,(R (R Z5560 u39 39) u103 103),Z1410,Z1410⟩,⟨(R u45 Z2338 45),Z7383,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3489⟩,⟨⟨(R u44 Z580 44),Z4977,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5720 u96 96),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2558 113),Z7701,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4172,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1035 84),Z5185,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1924,(R (R (R Z6345 u16 16) u64 64) u80 80),Z1924,Z1924⟩,(R u113 Z2933 113)⟩,⟨⟨Z296,(R Z4534 u96 96),Z296,Z296⟩,⟨Z1315,Z5448,Z1315,Z1315⟩,⟨(R Z2236 u108 108),(R (R Z6937 u16 16) u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R (R (R Z3314 u96 96) u120 120) u127 127)⟩,⟨⟨Z502,(R Z4819 u106 106),Z502,Z502⟩,⟨(R u84 Z1447 84),(R Z5603 u96 96),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2412 109),(R (R Z7435 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3536⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5007 u96 96),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5761 u39 39) u103 103) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2613 113),Z7770,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3868⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4234,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1113,(R Z5236 u96 96),Z1113,Z1113⟩,⟨Z1962,(R (R Z6716 u16 16) u80 80),Z1962,Z1962⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨Z347,Z4615,Z347,Z347⟩,⟨Z1349,(R (R Z5482 u39 39) u103 103),Z1349,Z1349⟩,⟨(R u60 (R u44 Z2256 44) 60),(R (R Z7053 u16 16) u80 80),(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,Z3341⟩,⟨⟨Z535,(R (R (R Z4879 u39 39) u103 103) u120 120),Z535,Z535⟩,⟨(R u93 Z1493 93),(R Z5633 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2507 113),(R (R Z7453 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3618⟩,⟨⟨(R Z747 u16 16),Z5058,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1789,(R Z5803 u120 120),Z1789,Z1789⟩,⟨(R u113 Z2726 113),(R Z7852 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,(R Z3959 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23546 ok23546)
