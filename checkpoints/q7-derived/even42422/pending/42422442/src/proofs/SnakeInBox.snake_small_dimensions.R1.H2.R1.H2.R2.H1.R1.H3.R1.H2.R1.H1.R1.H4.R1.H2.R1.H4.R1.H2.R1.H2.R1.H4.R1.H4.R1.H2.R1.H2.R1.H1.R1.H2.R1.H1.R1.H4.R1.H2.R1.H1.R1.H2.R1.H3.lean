import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s31191 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 936831191771381782) (lf 57349)) (node (lf 819750800901554310) (lf 116558433779736) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166964805) (lf 7896107279136445759534) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986798663) (lf 140754334040102) (lf 7986798663) (lf 7986798663))) (node (node (lf 40134926082057) (lf 10940022812) (lf 7305793449980110340134) (lf 40134926082057)) (node (lf 12886327468) (lf 8265042150715703230492) (lf 12886327468) (lf 12886327468)) (node (lf 121509793800333) (lf 9298023804341949300790) (lf 121509793800333) (lf 121509793800333)) (node (lf 1657386792662171728) (lf 1071986464089030764) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 12147990675) (lf 954862087988478004) (lf 1107993268392230980) (lf 12147990675)) (node (lf 35737953558581) (lf 105563719991326) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348821) (lf 14227996756) (lf 53332287348821) (lf 53332287348821)) (node (lf 1711436585663037532) (lf 8707800026287440527368) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 12416393353) (lf 5829873772398985314328) (lf 12416393353) (lf 12416393353)) (node (lf 16980123837) (lf 954875276826345512) (lf 16980123837) (lf 16980123837)) (node (lf 778327) (lf 140754333827084) (lf 778327) (lf 778327)) (node (lf 3473719) (lf 675618015336906766) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1597579) (lf 3391869) (lf 6789149506826970382372) (lf 1597579)) (node (lf 3154485291) (lf 7084261378811794538524) (lf 3154485291) (lf 3154485291)) (node (lf 48933703852041) (lf 8265105211006091182126) (lf 48933703852041) (lf 48933703852041)) (node (lf 7584161833) (lf 1130517868833275972) (lf 7584161833) (lf 7584161833))) (node (node (lf 7453250302387237781643) (lf 810734798842003486) (lf 7305793459875714990136) (lf 7453250302387237781643)) (node (lf 11363716799950764785700) (lf 1008892085954936860) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 7584096337) (lf 963870383332311094) (lf 7584096337) (lf 7584096337)) (node (lf 8389566517) (lf 8781280757807751200776) (lf 8389566517) (lf 8389566517))) (node (node (lf 954862087250788484) (lf 12885450816) (lf 8781695123058330501190) (lf 954862087250788484)) (node (lf 94298575369917379513745432) (lf 10604118046) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 761939) (lf 698134917183275016) (lf 761939) (lf 761939)) (node (lf 210014640521278) (lf 1153055654153191432) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 105014031999119) (lf 6420178589958019465240) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953575607) (lf 138546787516456) (lf 12953575607) (lf 12953575607)) (node (lf 1153045214564942032) (lf 140747891392526) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3162439) (lf 8560172033800502018062) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221601413) (lf 711652308504789016) (lf 1153022670682914852) (lf 13221601413)) (node (lf 11068532865973856010252) (lf 1134992876326158364) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1044949476249747652) (lf 7527172400960118521908) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9224444023324234301610) (lf 1062958374113345606) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7527046286980775231620) (lf 963877533244899358) (lf 9002947957855609290808) (lf 7527046286980775231620)) (node (lf 9002857885867424759972) (lf 94568603549726) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544200349672429731908) (lf 1135012667536048192) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 7986896983) (lf 738665111585325064) (lf 7986896983) (lf 7986896983))) (node (node (lf 87421443301511) (lf 109962102440008) (lf 1153051260938453072) (lf 87421443301511)) (node (lf 516123) (lf 1008900880973791272) (lf 516123) (lf 516123)) (node (lf 1826971) (lf 936833943771676680) (lf 1826971) (lf 1826971)) (node (lf 3383707) (lf 8707691942095406694412) (lf 3383707) (lf 3383707))) (node (node (lf 532509) (lf 954846689523728408) (lf 532509) (lf 532509)) (node (lf 614467) (lf 900814490990870572) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 90170356072484) (lf 1925283) (lf 1925283)) (node (lf 3473749) (lf 140747018534926) (lf 3473749) (lf 3473749)))) (node (node (node (lf 11208302727) (lf 83570400452632) (lf 8707908128071660404772) (lf 11208302727)) (node (lf 11142328850567594852390) (lf 7896017197248293535772) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 100344827939109294114947140) (lf 7896161325630509187124) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1067481769849749676) (lf 140754334384208) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5435940873) (lf 864785697394393132) (lf 9003083065844430651448) (lf 5435940873)) (node (lf 101717107859607) (lf 7527082316872943042590) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426780905495) (lf 116561923440716) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986815065) (lf 8781478916191355863048) (lf 7986815065) (lf 7986815065))) (node (node (lf 7896026202252887867526) (lf 1335408) (lf 9003074085033454960744) (lf 7896026202252887867526)) (node (lf 2056347) (lf 963870381587218472) (lf 2056347) (lf 2056347)) (node (lf 6241755165) (lf 738675560435449868) (lf 6241755165) (lf 6241755165)) (node (lf 3260711) (lf 1044912086343942156) (lf 3260711) (lf 3260711))) (node (node (lf 88255274378863047984037892) (lf 7084369463003828371480) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7822338331541218279556) (lf 963864885774172204) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241477) (lf 1130512369261789222) (lf 15638241477) (lf 15638241477)) (node (lf 3375457) (lf 1153011674626949142) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457393) (lf 1153035863883120662) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 138548666662936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874311) (lf 7822338317239982850094) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577798375) (lf 138001058037816) (lf 16577798375) (lf 16577798375))) (node (node (lf 83572078723204) (lf 963856087936163868) (lf 8560226090190170095654) (lf 83572078723204)) (node (lf 3691421747) (lf 7896125283639350624284) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132620) (lf 9298059833138968330294) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7986913395) (lf 1108015261108060268) (lf 7986913395) (lf 7986913395))) (node (node (lf 12147990681) (lf 98963563241524) (lf 9076843027138708570180) (lf 12147990681)) (node (lf 35737953558553) (lf 864777997390446622) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510288983) (lf 138552827412566) (lf 6510288983) (lf 6510288983)) (node (lf 141304224719085) (lf 1071931485487562760) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1286299) (lf 6715317487938654404632) (lf 1286299) (lf 1286299)) (node (lf 16980091053) (lf 14362001448) (lf 16980091053) (lf 16980091053)) (node (lf 15101321375) (lf 828747553117241358) (lf 15101321375) (lf 15101321375)) (node (lf 3391803) (lf 7305649321597894688782) (lf 3391803) (lf 3391803)))) (node (node (node (lf 872488965) (lf 3506557) (lf 8560036937906308562980) (lf 872488965)) (node (lf 15772000427) (lf 7822131141761518780444) (lf 15772000427) (lf 15772000427)) (node (lf 99135164195684672269221896) (lf 7084369478396991160372) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 128108541542600) (lf 1130531062973005892) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5167751181) (lf 878307491057238046) (lf 8707746009480191049784) (lf 5167751181)) (node (lf 134702591025331) (lf 810734797835272222) (lf 134702591025331) (lf 134702591025331)) (node (lf 15034097864) (lf 112163071557696) (lf 15034097864) (lf 15034097864)) (node (lf 139104664576181) (lf 8559928836122088685576) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 30238650343447) (lf 963875879145463872) (lf 9076861042636729712710) (lf 30238650343447)) (node (lf 106115288703129) (lf 954849989938020382) (lf 106115288703129) (lf 106115288703129)) (node (lf 778315) (lf 698140414741495816) (lf 778315) (lf 778315)) (node (lf 17249042656) (lf 675616915825278988) (lf 17249042656) (lf 17249042656))) (node (node (lf 999903581552459918) (lf 86871619387416) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819292319) (lf 7527082324569524437036) (lf 12819292319) (lf 12819292319)) (node (lf 106994141370981130044981282) (lf 137998776336406) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3342663) (lf 8560181040999756775438) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1105927) (lf 810737553325326360) (lf 891802892078989348) (lf 1105927)) (node (lf 12684992677) (lf 7895981168451274506268) (lf 12684992677) (lf 12684992677)) (node (lf 1044949476249747592) (lf 900818889037381684) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 62129722466349) (lf 1130538759688732742) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 96217938911371) (lf 107212987826206) (lf 1071957873766629432) (lf 96217938911371)) (node (lf 65424633258023) (lf 774706004842872862) (lf 65424633258023) (lf 65424633258023)) (node (lf 12544308438262711230532) (lf 117661166649416) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 7986667575) (lf 1153011673687425032) (lf 7986667575) (lf 7986667575))) (node (node (lf 118207768879239) (lf 13690830915) (lf 1153056758496673872) (lf 118207768879239)) (node (lf 1548467) (lf 11677319208) (lf 1548467) (lf 1548467)) (node (lf 2056395) (lf 1044920334828765192) (lf 2056395) (lf 2056395)) (node (lf 3326217) (lf 1153022669072302092) (lf 3326217) (lf 3326217))) (node (node (lf 6510092313) (lf 7379472332187444281368) (lf 6510092313) (lf 6510092313)) (node (lf 1663171) (lf 8265060173910305767468) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 1062939682415673380) (lf 1876069) (lf 1876069)) (node (lf 3408215) (lf 9076842997451894620174) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13355835527) (lf 878288799225069596) (lf 1153051257985663012) (lf 13355835527)) (node (lf 11745452199) (lf 7084369465202851627036) (lf 11745452199) (lf 11745452199)) (node (lf 100344827939109294114897932) (lf 8265105214304626065460) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584211047) (lf 138004547862616) (lf 7584211047) (lf 7584211047))) (node (node (lf 663565) (lf 864786796906020910) (lf 1153055657374416952) (lf 663565)) (node (lf 135801968418983) (lf 8264952079822667284510) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038389123694614) (lf 138552156323916) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7852597305) (lf 7305793433487435923464) (lf 7852597305) (lf 7852597305))) (node (node (lf 1677910025) (lf 16912449603) (lf 1153052362060709992) (lf 1677910025)) (node (lf 4362575917) (lf 900825483422728232) (lf 4362575917) (lf 4362575917)) (node (lf 16980386013) (lf 1130511268005314572) (lf 16980386013) (lf 16980386013)) (node (lf 3391789) (lf 140746884317196) (lf 3391789) (lf 3391789))) (node (node (lf 1026919682631049378) (lf 8265006119719660945432) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1630279) (lf 7084360467899201519662) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 137999850078246) (lf 15906676901) (lf 15906676901)) (node (lf 3490145) (lf 8560117995003019984918) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335429) (lf 3408249) (lf 140747555405846) (lf 1335429)) (node (lf 31338833174537) (lf 963853890657894424) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259986953) (lf 117659421818926) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 1130533261190987832) (lf 16040911047) (lf 16040911047))) (node (node (lf 109961364447366) (lf 107212853608476) (lf 8707908129171172032550) (lf 109961364447366)) (node (lf 12282388627) (lf 116558702215196) (lf 12282388627) (lf 12282388627)) (node (lf 62127843418185) (lf 8265060179407863906358) (lf 62127843418185) (lf 62127843418185)) (node (lf 16577880275) (lf 1130537662861443182) (lf 16577880275) (lf 16577880275))) (node (node (lf 14295670937) (lf 900819985864613942) (lf 8560226107782356140102) (lf 14295670937)) (node (lf 3825655833) (lf 7822338308443889827870) (lf 3825655833) (lf 3825655833)) (node (lf 53332287332425) (lf 8265105231896812109908) (lf 53332287332425) (lf 53332287332425)) (node (lf 139104664527037) (lf 8707908112678497615880) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1286173) (lf 85772107743256) (lf 1286173) (lf 1286173)) (node (lf 4362592303) (lf 963886874261880872) (lf 4362592303) (lf 4362592303)) (node (lf 6510321753) (lf 1130517865209397262) (lf 6510321753) (lf 6510321753)) (node (lf 3506497) (lf 7305739393590442262542) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630618117) (lf 3408255) (lf 7305739405685070168100) (lf 4630618117)) (node (lf 8633859947400709554314) (lf 9297870667660967264284) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 110514274869385) (lf 8264961099116549947444) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638249672) (lf 1130537660042870852) (lf 15638249672) (lf 15638249672))) (node (node (lf 112711552835723) (lf 918841536971112478) (lf 8560181064089500958776) (lf 112711552835723)) (node (lf 103916265447589) (lf 10603528222) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309199059) (lf 116561118134336) (lf 16309199059) (lf 16309199059)) (node (lf 139104664330421) (lf 8559964864919107715080) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 47832447049751) (lf 1135012667535679552) (lf 1098992666073038928) (lf 47832447049751)) (node (lf 105565532897432) (lf 1008893185466564638) (lf 105565532897432) (lf 105565532897432)) (node (lf 1827037) (lf 747682759421771784) (lf 1827037) (lf 1827037)) (node (lf 17248813248) (lf 6789140486433576091660) (lf 17248813248) (lf 17248813248))) (node (node (lf 4362330141) (lf 711652311524687896) (lf 4362330141) (lf 4362330141)) (node (lf 12953575609) (lf 810742498443296812) (lf 12953575609) (lf 12953575609)) (node (lf 1876163) (lf 747687708499165220) (lf 1876163) (lf 1876163)) (node (lf 3375437) (lf 936826793724870670) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4764803079) (lf 900803493190197272) (lf 8560226089090658467876) (lf 4764803079)) (node (lf 15906218125) (lf 7084333436405832597532) (lf 15906218125) (lf 15906218125)) (node (lf 1053954476615417994) (lf 8265060178308352278580) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127639757) (lf 1044949473161969744) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 95667109314694) (lf 95668450738216) (lf 8781695115361749106744) (lf 95667109314694)) (node (lf 93696104730989123407855638) (lf 7527055295275178770462) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134705007206597) (lf 7896161336625625464904) (lf 134705007206597) (lf 134705007206597)) (node (lf 135805928259766) (lf 8560036922513145774088) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 118209782145171) (lf 112157702848579) (lf 140753058463832) (lf 118209782145171)) (node (lf 1564843) (lf 918833285130780712) (lf 1564843) (lf 1564843)) (node (lf 6510321749) (lf 1071941932593037320) (lf 6510321749) (lf 6510321749)) (node (lf 3490077) (lf 891789697939456012) (lf 3490077) (lf 3490077))) (node (node (lf 352291) (lf 7379481339386699038744) (lf 352291) (lf 352291)) (node (lf 97926681115943860034904130) (lf 123156845821996) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852630117) (lf 1098968479434702884) (lf 7852630117) (lf 7852630117)) (node (lf 3211609) (lf 9003083042754686468110) (lf 3211609) (lf 3211609)))) (node (node (node (lf 7305658333200028598407) (lf 783712101566103580) (lf 7674674288259443916838) (lf 7305658333200028598407)) (node (lf 16040452263) (lf 8264961085922410414108) (lf 16040452263) (lf 16040452263)) (node (lf 130305886871749) (lf 1135006070466281524) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407344877742) (lf 138005219033176) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1466515) (lf 954858784151855150) (lf 9076689904751377694788) (lf 1466515)) (node (lf 135801968320663) (lf 100066161770526) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804653068487) (lf 9298113888429124780108) (lf 135804653068487) (lf 135804653068487)) (node (lf 1693418338862825528) (lf 9076680864566774104072) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 48929945346057) (lf 1008922871206674499) (lf 9076870070726705397868) (lf 48929945346057)) (node (lf 4094074909) (lf 918844280247222312) (lf 4094074909) (lf 4094074909)) (node (lf 14832803997) (lf 137998105247756) (lf 14832803997) (lf 14832803997)) (node (lf 3457327) (lf 8781713105571002810380) (lf 3457327) (lf 3457327))) (node (node (lf 1368103) (lf 8265042148516679974936) (lf 1368103) (lf 1368103)) (node (lf 118210990497927) (lf 8264952088618760306734) (lf 118210990497927) (lf 118210990497927)) (node (lf 9003074085041038983332) (lf 1130533259983028262) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3228003) (lf 7305793441184017317910) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1335431) (lf 3539321) (lf 1153049058022850582) (lf 1335431)) (node (lf 57728185999397) (lf 711654505716105244) (lf 57728185999397) (lf 57728185999397)) (node (lf 57730333745221) (lf 7896161322331974303790) (lf 57730333745221) (lf 57730333745221)) (node (lf 15503777959) (lf 1130538758749208632) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624254603) (lf 774706001822973982) (lf 9076861025044543668262) (lf 13624254603)) (node (lf 64325255864357) (lf 138548935098396) (lf 64325255864357) (lf 64325255864357)) (node (lf 7583965261) (lf 12214730806) (lf 7583965261) (lf 7583965261)) (node (lf 2007157) (lf 1130538762775740532) (lf 2007157) (lf 2007157))) (node (node (lf 14295670917) (lf 100063074869302) (lf 1062958370959065158) (lf 14295670917)) (node (lf 3825639465) (lf 9298077834343338311710) (lf 3825639465) (lf 3825639465)) (node (lf 6510288921) (lf 1135023662652325972) (lf 6510288921) (lf 6510288921)) (node (lf 9445872513899808129212) (lf 1153049057083326472) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 990895282651873420) (lf 702645112269930520) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 516151) (lf 1008923970718318632) (lf 516151) (lf 516151)) (node (lf 141302345474257) (lf 1062934733740933134) (lf 141302345474257) (lf 141302345474257)) (node (lf 3195205) (lf 9076626824669780443150) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074084997) (lf 3539327) (lf 8707691955289546227748) (lf 11074084997)) (node (lf 11068316684945203691532) (lf 10469310492) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128107132035269) (lf 7822284277342989189172) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726091) (lf 108862053744710) (lf 15906726091) (lf 15906726091))) (node (node (lf 774704907278172292) (lf 954852741804097566) (lf 936849883469054008) (lf 774704907278172292)) (node (lf 16443187381) (lf 86868935114782) (lf 16443187381) (lf 16443187381)) (node (lf 8929188018558074372242) (lf 138551351017536) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135041812513849524) (lf 6125057697579801018376) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 84023517546408279848181766) (lf 13423370312) (lf 9003056057440805912656) (lf 84023517546408279848181766)) (node (lf 499755) (lf 900814488306286632) (lf 499755) (lf 499755)) (node (lf 1810587) (lf 882790748243132424) (lf 1810587) (lf 1810587)) (node (lf 3449251) (lf 7305739392490930634764) (lf 3449251) (lf 3449251))) (node (node (lf 6509813785) (lf 864774695634141208) (lf 6509813785) (lf 6509813785)) (node (lf 17248559289) (lf 8264961094718503436332) (lf 17248559289) (lf 17248559289)) (node (lf 1892547) (lf 891802896575283236) (lf 1892547) (lf 1892547)) (node (lf 3490125) (lf 1044913185855569934) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4764917767) (lf 13087473688) (lf 9076734923155465437220) (lf 4764917767)) (node (lf 1433647) (lf 9297942725255005323292) (lf 1433647) (lf 1433647)) (node (lf 59928820162629) (lf 117659824472116) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127590573) (lf 1071971067906097179) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1006739465) (lf 548904) (lf 8781713129760258621496) (lf 1006739465)) (node (lf 101717107957911) (lf 8264925058224903012382) (lf 101717107957911) (lf 101717107957911)) (node (lf 1761367) (lf 9298122893429356281928) (lf 1761367) (lf 1761367)) (node (lf 1112522164304265398) (lf 7674674271766769500168) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 118209782145159) (lf 14362001475) (lf 1108016358136594520) (lf 118209782145159)) (node (lf 1466523) (lf 900819985864507432) (lf 1466523) (lf 1466523)) (node (lf 6241820749) (lf 1107970729612066824) (lf 6241820749) (lf 6241820749)) (node (lf 3195173) (lf 8707800028486463782924) (lf 3195173) (lf 3195173))) (node (node (lf 1466531) (lf 7084360455804573614104) (lf 1466531) (lf 1466531)) (node (lf 117111747322053) (lf 8265096202707324796972) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564517) (lf 140754334023716) (lf 7852564517) (lf 7852564517)) (node (lf 3440987) (lf 6789140491931134230550) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4899020805) (lf 864776894858919964) (lf 8781478932684030279718) (lf 4899020805)) (node (lf 8781505959233624260750) (lf 9298023790048298139676) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724033677) (lf 7822284278442500816950) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856946281) (lf 1130534363923857512) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14161436819) (lf 864790088998453300) (lf 1153035866970128452) (lf 14161436819)) (node (lf 9076626847213796245654) (lf 819742001116659742) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568553951382) (lf 9298167931624653324364) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2072827) (lf 8560181037701221892104) (lf 2072827) (lf 2072827))) (node (node (lf 48932092846089) (lf 117655261069379) (lf 1153056760509939822) (lf 48932092846089)) (node (lf 8389107741) (lf 1008916274136809512) (lf 8389107741) (lf 8389107741)) (node (lf 1826911) (lf 1130533258238197772) (lf 1826911) (lf 1826911)) (node (lf 3473717) (lf 9076870017950147264524) (lf 3473717) (lf 3473717))) (node (node (lf 88859811120682653817520134) (lf 7822338305145354944536) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486466154191170060422) (lf 8264961095818015064110) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274535) (lf 1130537658029604902) (lf 7047274535) (lf 7047274535)) (node (lf 3342697) (lf 891795195497594902) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 155653) (lf 3375473) (lf 8560226081394077073430) (lf 155653)) (node (lf 1035927981531652258) (lf 117657945423896) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729259987013) (lf 8265042160611307880494) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798631) (lf 1130511270958104632) (lf 7986798631) (lf 7986798631))) (node (node (lf 79791760605869319544422404) (lf 10469531676) (lf 8560172046994641551398) (lf 79791760605869319544422404)) (node (lf 1573038) (lf 900805694897848348) (lf 1573038) (lf 1573038)) (node (lf 130305886822541) (lf 109963377180726) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657386792662138960) (lf 1130534364192292972) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 14295474323) (lf 954870335466537012) (lf 140750642413636) (lf 14295474323)) (node (lf 31339772813353) (lf 7822284265248361283614) (lf 31339772813353) (lf 31339772813353)) (node (lf 48934106603593) (lf 138552693194836) (lf 48934106603593) (lf 48934106603593)) (node (lf 1711436585663037500) (lf 8781587002582412951560) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 101165338640520) (lf 702645107438092312) (lf 101165338640520) (lf 101165338640520)) (node (lf 12685058205) (lf 1008918473160097832) (lf 12685058205) (lf 12685058205)) (node (lf 6376054815) (lf 738675560569667598) (lf 6376054815) (lf 6376054815)) (node (lf 3522871) (lf 8781325797102559870990) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597587) (lf 3416479) (lf 7305658340891777351716) (lf 1597587)) (node (lf 3154468875) (lf 7379409283991684235292) (lf 3154468875) (lf 3154468875)) (node (lf 57729796874249) (lf 963865985285799982) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129453998121) (lf 107762542116932) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1155085) (lf 819741998096760862) (lf 7674728341350577111096) (lf 1155085)) (node (lf 11363716799950966136868) (lf 9298167905236374257692) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 123709085556937) (lf 1008906379606097974) (lf 123709085556937) (lf 123709085556937)) (node (lf 7852433461) (lf 9076428662987640897544) (lf 7852433461) (lf 7852433461))) (node (node (lf 954862087519223940) (lf 13087801408) (lf 9003056051943247773766) (lf 954862087519223940)) (node (lf 106115288719541) (lf 138549069316126) (lf 106115288719541) (lf 106115288719541)) (node (lf 761931) (lf 1130480481410842632) (lf 761931) (lf 761931)) (node (lf 210014103650366) (lf 8707502790911056789516) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 855771350710796430) (lf 6641539518842936737816) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575599) (lf 7822203208151649861676) (lf 12953575599) (lf 12953575599)) (node (lf 140752589668560) (lf 140754333843470) (lf 140752589668560) (lf 140752589668560)) (node (lf 3211591) (lf 9002893891570336563214) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1351813) (lf 89620398538776) (lf 7674728330355460833316) (lf 1351813)) (node (lf 11611234469) (lf 6641602571436743295004) (lf 11611234469) (lf 11611234469)) (node (lf 936859236700815496) (lf 109963242962996) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1941613) (lf 1130533262130511942) (lf 1941613) (lf 1941613))) (node (node (lf 918828892453707908) (lf 1008895937332641822) (lf 9076734934150581715000) (lf 918828892453707908)) (node (lf 1499191) (lf 7822194193255813709854) (lf 1499191) (lf 1499191)) (node (lf 12544308438262711230546) (lf 7822338331533634011208) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 974935) (lf 8560027915313891016712) (lf 974935) (lf 974935))) (node (node (lf 100615985504407) (lf 109964249923656) (lf 9076870055333542608976) (lf 100615985504407)) (node (lf 417835) (lf 94565516541992) (lf 417835) (lf 417835)) (node (lf 1728715) (lf 1130517864806744072) (lf 1728715) (lf 1728715)) (node (lf 3178761) (lf 8781478918390379118604) (lf 3178761) (lf 3178761))) (node (node (lf 794653) (lf 1008889885857480728) (lf 794653) (lf 794653)) (node (lf 680003) (lf 112161729380396) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 137999715860516) (lf 1990851) (lf 1990851)) (node (lf 3490133) (lf 8707908115977032499214) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13355786375) (lf 1134996726496591896) (lf 9003056033251550101540) (lf 13355786375)) (node (lf 11142328842320922066958) (lf 8264952078723155656732) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 100344237589254090412032012) (lf 8265096207105371308084) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1135037413930401964) (lf 127553751547992) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 663567) (lf 11544059948) (lf 9076870042139403075640) (lf 663567)) (node (lf 135802102669479) (lf 98966650126366) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151174) (lf 117661435084876) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986815033) (lf 9002839845076273135624) (lf 7986815033) (lf 7986815033))) (node (node (lf 7896026205551489900678) (lf 917571) (lf 9076861061328427384936) (lf 7896026205551489900678)) (node (lf 9224227824150015983770) (lf 1008906378532012072) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369885) (lf 1130494775330652172) (lf 8389369885) (lf 8389369885)) (node (lf 3309863) (lf 1062926485121859596) (lf 3309863) (lf 3309863))) (node (node (lf 88255274414891845003001860) (lf 100065759117336) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412634141899923931268) (lf 1008900882047959084) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241445) (lf 936839992360697894) (lf 15638241445) (lf 15638241445)) (node (lf 3408225) (lf 6789149499130388987926) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 1044917583902081046) (lf 1106053)) (node (lf 31338833174565) (lf 7896161310237346398232) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535120453641) (lf 8265060175009817395246) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257863) (lf 1044936279022436408) (lf 15638257863) (lf 15638257863))) (node (node (lf 900803497552822404) (lf 963877533110681628) (lf 8781587019075087368230) (lf 900803497552822404)) (node (lf 12282405043) (lf 8265060165114212745244) (lf 12282405043) (lf 12282405043)) (node (lf 8707854107422429315212) (lf 112162400469046) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577896691) (lf 1130538762238869612) (lf 16577896691) (lf 16577896691))) (node (node (lf 14295474329) (lf 1135006073083625524) (lf 1153049061109858372) (lf 14295474329)) (node (lf 4362543159) (lf 9298023791147809767454) (lf 4362543159) (lf 4362543159)) (node (lf 5973401673) (lf 15033303136) (lf 5973401673) (lf 5973401673)) (node (lf 141304224719069) (lf 1098953083654438920) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1302683) (lf 7084252369413516525592) (lf 1302683) (lf 1302683)) (node (lf 16980091037) (lf 15033172008) (lf 16980091037) (lf 16980091037)) (node (lf 14967038111) (lf 1130511268139532302) (lf 14967038111) (lf 14967038111)) (node (lf 3350935) (lf 7674584203072756809742) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3539325) (lf 8707610890496253411364) (lf 2483101701)) (node (lf 11745452171) (lf 7895918118056491204636) (lf 11745452171) (lf 11745452171)) (node (lf 99135754527523827993837576) (lf 7379517383576880857140) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638249700) (lf 1062957274601717828) (lf 15638249700) (lf 15638249700))) (node (node (lf 42334217805837) (lf 900806791725080606) (lf 9002893914660080746552) (lf 42334217805837)) (node (lf 12148170917) (lf 819741997224230942) (lf 12148170917) (lf 12148170917)) (node (lf 123159329734856) (lf 7822338327135587500096) (lf 123159329734856) (lf 123159329734856)) (node (lf 134706483601589) (lf 8707502788712033533960) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 47830836387863) (lf 1008911880586788928) (lf 1044949469739286608) (lf 47830836387863)) (node (lf 105565532897460) (lf 9298113863140357341214) (lf 105565532897460) (lf 105565532897460)) (node (lf 778267) (lf 1130485978969063432) (lf 778267) (lf 778267)) (node (lf 17249042624) (lf 8707538819708075819020) (lf 17249042624) (lf 17249042624))) (node (node (lf 8191210140077751713934) (lf 7822131139562495524888) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819226783) (lf 98967589650476) (lf 12819226783) (lf 12819226783)) (node (lf 1892581) (lf 1130531059885998102) (lf 1892581) (lf 1892581)) (node (lf 3424585) (lf 8781541969884674048014) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1006706695) (lf 819744752580083736) (lf 8560181053094384680996) (lf 1006706695)) (node (lf 11611185293) (lf 8264916049926136627228) (lf 11611185293) (lf 11611185293)) (node (lf 1044949476249731208) (lf 9298059832039456702516) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 68726792233005) (lf 140754334302278) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 96217938911367) (lf 1134993975838007326) (lf 1098979471933505592) (lf 96217938911367)) (node (lf 65424633159703) (lf 9297933719155262193694) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470319301) (lf 123158724870216) (lf 134704470319301) (lf 134704470319301)) (node (lf 135805995245751) (lf 6789149491433807593480) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 118209782161559) (lf 13691805772) (lf 1071984262045827160) (lf 118209782161559)) (node (lf 1548459) (lf 1008901980485435432) (lf 1548459) (lf 1548459)) (node (lf 1663131) (lf 1130531058946473992) (lf 1663131) (lf 1663131)) (node (lf 3457297) (lf 7305793435686459179020) (lf 3457297) (lf 3457297))) (node (node (lf 794689) (lf 94568200896536) (lf 794689) (lf 794689)) (node (lf 1728707) (lf 9298077842039919706156) (lf 1728707) (lf 1728707)) (node (lf 7315726437) (lf 1130533259848810532) (lf 7315726437) (lf 7315726437)) (node (lf 3424599) (lf 1153049057485979662) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11208417415) (lf 89620666974236) (lf 1153055656032239652) (lf 11208417415)) (node (lf 11745452175) (lf 7379517370382741323804) (lf 11745452175) (lf 11745452175)) (node (lf 114912724082885) (lf 963869283820683316) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584210991) (lf 130852286480472) (lf 7584210991) (lf 7584210991))) (node (node (lf 663561) (lf 11678277678) (lf 1153056756886061112) (lf 663561)) (node (lf 135801968418967) (lf 810734801861902366) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116164807) (lf 7896161338824648720460) (lf 135804116164807) (lf 135804116164807)) (node (lf 7852466233) (lf 7674728314962298044424) (lf 7852466233) (lf 7852466233))) (node (node (lf 3825410071) (lf 16913031292) (lf 9076897090125446414440) (lf 3825410071)) (node (lf 4362575901) (lf 12885426216) (lf 4362575901) (lf 4362575901)) (node (lf 15101304989) (lf 1130512367516958732) (lf 15101304989) (lf 15101304989)) (node (lf 3440941) (lf 8707908114877520871436) (lf 3440941) (lf 3440941))) (node (node (lf 1026915284114751620) (lf 7527172385566955733016) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12027736542807803314182) (lf 7379508373079091216430) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16443547845) (lf 1044926383417786406) (lf 16443547845) (lf 16443547845)) (node (lf 3514795) (lf 8781478923887937257494) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3424633) (lf 8707908120375079010326) (lf 1597573)) (node (lf 57728185999399) (lf 1008889886931681304) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933703852101) (lf 123156980039726) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911015) (lf 1071957876786708536) (lf 16040911015) (lf 16040911015))) (node (node (lf 109961364447364) (lf 1134992876326379548) (lf 8781695105466144456742) (lf 109961364447364)) (node (lf 16308953267) (lf 117658213859356) (lf 16308953267) (lf 16308953267)) (node (lf 5436448841) (lf 116560447045686) (lf 5436448841) (lf 5436448841)) (node (lf 16577880243) (lf 1108016360619688046) (lf 16577880243) (lf 16577880243))) (node (node (lf 12147990661) (lf 12214362166) (lf 8781587036667273412678) (lf 12147990661)) (node (lf 35737953542185) (lf 7896125284738862252062) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510288981) (lf 963886876006727764) (lf 6510288981) (lf 6510288981)) (node (lf 9445872513900345131228) (lf 8781695088973470040072) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10478164998020038606860) (lf 7822122132363240767512) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 532543) (lf 1008922871206674472) (lf 532543) (lf 532543)) (node (lf 6510288977) (lf 137998239465486) (lf 6510288977) (lf 6510288977)) (node (lf 3522881) (lf 828740402667782158) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630814725) (lf 3441023) (lf 7674674287159932289060) (lf 4630814725)) (node (lf 1417261) (lf 810733698323644444) (lf 1417261) (lf 1417261)) (node (lf 128107132035271) (lf 9297978767246163886132) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638233288) (lf 1130538759554515012) (lf 15638233288) (lf 15638233288))) (node (node (lf 95118293049477) (lf 10940039198) (lf 8707755016679445807160) (lf 95118293049477)) (node (lf 12685090997) (lf 954849988058611742) (lf 12685090997) (lf 12685090997)) (node (lf 14295916691) (lf 117660629778496) (lf 14295916691) (lf 14295916691)) (node (lf 134705544077493) (lf 8781325793804024987656) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 84023517438318590189256710) (lf 918844280247222307) (lf 1107999865461997648) (lf 84023517438318590189256710)) (node (lf 105565532881048) (lf 9298167906335885885470) (lf 105565532881048) (lf 105565532881048)) (node (lf 1810643) (lf 1130494775062216712) (lf 1810643) (lf 1810643)) (node (lf 3187075) (lf 7674584201973245181964) (lf 3187075) (lf 3187075))) (node (node (lf 6509813789) (lf 9297870665461944008728) (lf 6509813789) (lf 6509813789)) (node (lf 17248559295) (lf 9297969755648862617644) (lf 17248559295) (lf 17248559295)) (node (lf 1876131) (lf 1130494776941264932) (lf 1876131) (lf 1876131)) (node (lf 3391821) (lf 8560226076996030562318) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2617368583) (lf 918823944382414872) (lf 8707800041680603316260) (lf 2617368583)) (node (lf 103915460010125) (lf 95667980976156) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 918833287546896436) (lf 1679437) (lf 1679437)) (node (lf 139104127639725) (lf 1130531063778312272) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 95668115988618) (lf 100066497314856) (lf 9003056044246666379320) (lf 95668115988618)) (node (lf 93696104703966975552176150) (lf 95668115193886) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14832804037) (lf 954873079682203720) (lf 14832804037) (lf 14832804037)) (node (lf 135805928128694) (lf 8707610875103090622472) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 100615985488007) (lf 112163273179212) (lf 1099008059235991640) (lf 100615985488007)) (node (lf 1564827) (lf 954862082686615592) (lf 1564827) (lf 1564827)) (node (lf 6510321741) (lf 1130534357481406472) (lf 6510321741) (lf 6510321741)) (node (lf 3440927) (lf 8560181039900245147660) (lf 3440927) (lf 3440927))) (node (node (lf 1351843) (lf 95667712540696) (lf 1351843) (lf 1351843)) (node (lf 97926090784102505085681668) (lf 11543642156) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315693637) (lf 1107975678689460260) (lf 7315693637) (lf 7315693637)) (node (lf 3277145) (lf 9076870019049658892302) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1122313) (lf 878297595318222876) (lf 828753596807315494) (lf 1122313)) (node (lf 12819226767) (lf 105563585773596) (lf 12819226767) (lf 12819226767)) (node (lf 112713566560397) (lf 7379562420672666271798) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040935598) (lf 17181925464) (lf 16040935598) (lf 16040935598))) (node (node (lf 1728659) (lf 107214061568046) (lf 936856480538820676) (lf 1728659)) (node (lf 7010591510958326464662) (lf 7822239229252087496734) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116066455) (lf 8265105227498765598796) (lf 135804116066455) (lf 135804116066455)) (node (lf 1693418338862694456) (lf 1153029265873731592) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 3825410057) (lf 116555749425219) (lf 9076897092324469669996) (lf 3825410057)) (node (lf 8389107765) (lf 13422362664) (lf 8389107765) (lf 8389107765)) (node (lf 16980353229) (lf 1044920335097200652) (lf 16980353229) (lf 16980353229)) (node (lf 3375413) (lf 9003074034455920082956) (lf 3375413) (lf 3375413))) (node (node (lf 30239724216359) (lf 900803495874592792) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023044231) (lf 7084369475098456277038) (lf 127008023044231) (lf 127008023044231)) (node (lf 1892455) (lf 1071947981182058534) (lf 1892455) (lf 1892455)) (node (lf 3178857) (lf 8560172038198548529174) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 9076861016248450646038) (lf 1597575)) (node (lf 57727112224777) (lf 6346391615862070296604) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933166948361) (lf 8265096203806836424750) (lf 48933166948361) (lf 48933166948361)) (node (lf 1908841) (lf 140754334187576) (lf 1908841) (lf 1908841))) (node (node (lf 11476787339) (lf 878296495940796446) (lf 1153051258119880742) (lf 11476787339)) (node (lf 11363464596172608782372) (lf 9298113862040845713436) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 62128917192777) (lf 8265096208204882935862) (lf 62128917192777) (lf 62128917192777)) (node (lf 8389566579) (lf 140754334679156) (lf 8389566579) (lf 8389566579))) (node (node (lf 810733705035399300) (lf 900825483422752832) (lf 1071965570348023878) (lf 810733705035399300)) (node (lf 3825639449) (lf 116558836432926) (lf 3825639449) (lf 3825639449)) (node (lf 5973286937) (lf 1008923971792142422) (lf 5973286937) (lf 5973286937)) (node (lf 9335178535360133824700) (lf 9076861008551869251592) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1302559) (lf 9297861658262689251352) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 117655261069352) (lf 4228243487) (lf 4228243487)) (node (lf 1153045214564942032) (lf 1071941932995690510) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3227973) (lf 1153022669206519822) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221568645) (lf 702645109250031640) (lf 8781478931584518651940) (lf 13221568645)) (node (lf 11068532865973856059428) (lf 963856087935942684) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 114912455598217) (lf 8265006135112823734324) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726059) (lf 138001997561926) (lf 15906726059) (lf 15906726059))) (node (node (lf 918820095354028164) (lf 954849988058832926) (lf 8560226100085774745656) (lf 918820095354028164)) (node (lf 12685058213) (lf 1134993975837786142) (lf 12685058213) (lf 12685058213)) (node (lf 1744981) (lf 954868681635692608) (lf 1744981) (lf 1744981)) (node (lf 1103514964915290292) (lf 6789140484234552836104) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 87421443301523) (lf 954873077803057219) (lf 9076843033735778336848) (lf 87421443301523)) (node (lf 499739) (lf 918828887084204072) (lf 499739) (lf 499739)) (node (lf 1827027) (lf 1130511267736879112) (lf 1827027) (lf 1827027)) (node (lf 3482023) (lf 7674674273965792755724) (lf 3482023) (lf 3482023))) (node (node (lf 532511) (lf 900803493189976088) (lf 532511) (lf 532511)) (node (lf 1153027620231151800) (lf 7379562415175108132908) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892515) (lf 1130512369127571492) (lf 1892515) (lf 1892515)) (node (lf 3375445) (lf 1071934784022446094) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4765048839) (lf 954846689523949592) (lf 1153035864822644772) (lf 4765048839)) (node (lf 61026049810471) (lf 7084360458003596869660) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535388872717) (lf 123157382692916) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127393965) (lf 1130534362313244752) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 122893) (lf 1597480) (lf 9003074058645175894072) (lf 122893)) (node (lf 135802102669491) (lf 9297942726354516951070) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426915254343) (lf 1008916275210747976) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986913385) (lf 828737104132898824) (lf 7986913385) (lf 7986913385))) (node (node (lf 6715326495144419672198) (lf 15033720928) (lf 1108019656671527000) (lf 6715326495144419672198)) (node (lf 2056371) (lf 918834384642424872) (lf 2056371) (lf 2056371)) (node (lf 8389369941) (lf 1130538755527983112) (lf 8389369941) (lf 8389369941)) (node (lf 3309861) (lf 9002947933666353479692) (lf 3309861) (lf 3309861))) (node (node (lf 29140078370853) (lf 7379508360984463310872) (lf 29140078370853) (lf 29140078370853)) (node (lf 125907840344261) (lf 954857686519414828) (lf 125907840344261) (lf 125907840344261)) (node (lf 6778560549) (lf 828753601303609382) (lf 6778560549) (lf 6778560549)) (node (lf 3473755) (lf 7305649325995941199894) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2751668233) (lf 878307490923020316) (lf 9002839861568947552294) (lf 2751668233)) (node (lf 12953444525) (lf 7527172387765978988572) (lf 12953444525) (lf 12953444525)) (node (lf 130306960662733) (lf 7896071254737473241142) (lf 130306960662733) (lf 130306960662733)) (node (lf 62129856946257) (lf 1130537662458789992) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10537345171) (lf 918833285130903604) (lf 1044942872669519940) (lf 10537345171)) (node (lf 9076653869361651826838) (lf 9297978755151535980574) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108003719927611542) (lf 1135019264605814860) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056435) (lf 9076689871766028861448) (lf 2056435) (lf 2056435))) (node (node (lf 10268893321) (lf 1135024762163740739) (lf 1153056760912593012) (lf 10268893321)) (node (lf 12953559221) (lf 109958679560232) (lf 12953559221) (lf 12953559221)) (node (lf 6510338135) (lf 1130534357749841932) (lf 6510338135) (lf 6510338135)) (node (lf 3522869) (lf 1153052355886694412) (lf 3522869) (lf 3522869))) (node (node (lf 88859811120685952352403462) (lf 8265060162915189489688) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035945575395639430) (lf 105564793733166) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986864231) (lf 1107976778201088038) (lf 7986864231) (lf 7986864231)) (node (lf 3178861) (lf 8560181045397803286550) (lf 3178861) (lf 3178861)))))) (node (node (node (node (node (lf 155655) (lf 3408241) (lf 8781587010278994346006) (lf 155655)) (node (lf 1035923583015338118) (lf 123155503644696) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 40136939708425) (lf 900815590502498350) (lf 40136939708425) (lf 40136939708425)) (node (lf 6912794663) (lf 1130512370469748792) (lf 6912794663) (lf 6912794663))) (node (node (lf 110511187370119) (lf 13087506460) (lf 891803991590617126) (lf 110511187370119)) (node (lf 1573036) (lf 9298059818845317169180) (lf 1573036) (lf 1573036)) (node (lf 8707854109071898132676) (lf 7822320307239519846454) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1657386792527921232) (lf 1099008061853302892) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 14295670931) (lf 963869282075697204) (lf 8707908145663846449220) (lf 14295670931)) (node (lf 31339772813337) (lf 7896071241543333707806) (lf 31339772813337) (lf 31339772813337)) (node (lf 5973401685) (lf 123159664394326) (lf 5973401685) (lf 5973401685)) (node (lf 1711436585662906428) (lf 9076734907762302648328) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 237595) (lf 6346382606463792283672) (lf 237595) (lf 237595)) (node (lf 16980091061) (lf 112157702848552) (lf 16980091061) (lf 16980091061)) (node (lf 778271) (lf 747682759824424974) (lf 778271) (lf 778271)) (node (lf 3277113) (lf 9076473702282449567758) (lf 3277113) (lf 3277113)))) (node (node (node (lf 7158066364012550996100) (lf 3441021) (lf 7674593222366639472676) (lf 7158066364012550996100)) (node (lf 11745468587) (lf 7526983236581629083676) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745161) (lf 9298167915131978907694) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047028777) (lf 138001863344196) (lf 7047028777) (lf 7047028777))) (node (node (lf 3020136461) (lf 864780749256523806) (lf 882806687940509752) (lf 3020136461)) (node (lf 101716973740197) (lf 1134992876326748188) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027423944) (lf 9298167919530025418806) (lf 14027423944) (lf 14027423944)) (node (lf 68727329169461) (lf 6051171642093026263048) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 954862087519273092) (lf 954868685058244672) (lf 9076843028238220197958) (lf 954862087519273092)) (node (lf 101717107974297) (lf 7896161313535881281566) (lf 101717107974297) (lf 101717107974297)) (node (lf 761883) (lf 698136016694919176) (lf 761883) (lf 761883)) (node (lf 1720439936224313406) (lf 8781289767206029213708) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 999886538786652302) (lf 7084261376612771282968) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575583) (lf 8264925065921484406828) (lf 12953575583) (lf 12953575583)) (node (lf 140752589652176) (lf 1130493676490096662) (lf 140752589652176) (lf 140752589652176)) (node (lf 3260743) (lf 7674737325460087685134) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1613957) (lf 107212584583192) (lf 8560172045895129923620) (lf 1613957)) (node (lf 11611234445) (lf 7527046286976412385308) (lf 11611234445) (lf 11611234445)) (node (lf 8560226109437932765320) (lf 7822320306140008218676) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68727060930637) (lf 1130534361642156102) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1171471) (lf 89620801781790) (lf 1044936275599753272) (lf 1171471)) (node (lf 31339772698647) (lf 7895981169550786134046) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544308436063486623812) (lf 8265060189303468556360) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 974903) (lf 8707601867903835865096) (lf 974903) (lf 974903))) (node (node (lf 118208171548823) (lf 1135017065582231619) (lf 1153052360450097232) (lf 118208171548823)) (node (lf 11584834534455200006170) (lf 1135001672419213352) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 2056403) (lf 85221278679048) (lf 2056403) (lf 2056403)) (node (lf 3211529) (lf 9002839847275296391180) (lf 3211529) (lf 3211529))) (node (node (lf 532505) (lf 83570400231448) (lf 532505) (lf 532505)) (node (lf 1614019) (lf 7822338316140471222316) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 1044925283906158628) (lf 1990819) (lf 1990819)) (node (lf 3539285) (lf 8781695092272004923406) (lf 3539285) (lf 3539285)))) (node (node (node (lf 10134610055) (lf 734173611149213724) (lf 1153049058962374692) (lf 10134610055)) (node (lf 11142328850567594852366) (lf 810733702350274588) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100344827885064449117683724) (lf 954862084565925940) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1135037413527748780) (lf 138004279394392) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 106505) (lf 11543273516) (lf 1153052358839484472) (lf 106505)) (node (lf 135802102669463) (lf 7822230222052832739358) (lf 135802102669463) (lf 135802102669463)) (node (lf 103366625961301253300994070) (lf 123158993305676) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986683961) (lf 9076626821371245559816) (lf 7986683961) (lf 7986683961))) (node (node (lf 7896026205551422750854) (lf 1597552) (lf 1153051262549065832) (lf 7896026205551422750854)) (node (lf 1548349) (lf 100063074762792) (lf 1548349) (lf 1548349)) (node (lf 15101305045) (lf 828747552983023628) (lf 15101305045) (lf 15101305045)) (node (lf 3326247) (lf 1098955282677694476) (lf 3326247) (lf 3326247))) (node (node (lf 88255274414894044026257412) (lf 8264961083723387158552) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670170696942895236) (lf 9298167914032467279916) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443613413) (lf 1130517866820010022) (lf 16443613413) (lf 16443613413)) (node (lf 3440993) (lf 1153012774138593302) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 1071939182068957206) (lf 1138821)) (node (lf 22542605918217) (lf 954846691403137048) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333745223) (lf 9298077843139431333934) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257831) (lf 1130531062167699512) (lf 15638257831) (lf 15638257831))) (node (node (lf 109960357789828) (lf 1008895937198424092) (lf 1044926379995103270) (lf 109960357789828)) (node (lf 12148170899) (lf 918820093407363100) (lf 12148170899) (lf 12148170899)) (node (lf 1712209) (lf 7822338321638029361206) (lf 1712209) (lf 1712209)) (node (lf 16443662547) (lf 140754334613612) (lf 16443662547) (lf 16443662547))) (node (node (lf 12147957893) (lf 1135014320561684532) (lf 9076861041537218084932) (lf 12147957893)) (node (lf 31339772715033) (lf 109961766567966) (lf 31339772715033) (lf 31339772715033)) (node (lf 48934106505241) (lf 138553498501216) (lf 48934106505241) (lf 48934106505241)) (node (lf 141304224719037) (lf 1107960283043397640) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1269907) (lf 7379400274593406222360) (lf 1269907) (lf 1269907)) (node (lf 1564735) (lf 917544) (lf 1564735) (lf 1564735)) (node (lf 123160269340830) (lf 1130512367651176462) (lf 123160269340830) (lf 123160269340830)) (node (lf 3375425) (lf 8560027918612425900046) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630585349) (lf 3359103) (lf 9002758795676143108132) (lf 4630585349)) (node (lf 15772016811) (lf 8264852999531353325596) (lf 15772016811) (lf 15772016811)) (node (lf 114912455614661) (lf 7822239241346715402292) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108541542600) (lf 1130533261996294212) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 95118293049483) (lf 918823944785068062) (lf 7674737348549831868472) (lf 95118293049483)) (node (lf 134702322573477) (lf 864777994169024542) (lf 134702322573477) (lf 134702322573477)) (node (lf 5839167571) (lf 918839884616663104) (lf 5839167571) (lf 5839167571)) (node (lf 139104664461525) (lf 8781289765007005958152) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 47832447000599) (lf 105564055928896) (lf 1062963868517204048) (lf 47832447000599)) (node (lf 864792845495992472) (lf 8265105202209998159902) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 680011) (lf 738675560167014408) (lf 680011) (lf 680011)) (node (lf 141304157438144) (lf 9076473701182937939980) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 2080612377) (lf 7895918115857467949080) (lf 2080612377) (lf 2080612377)) (node (lf 1581121) (lf 7822230229749414133804) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 1062934734277804054) (lf 1925349) (lf 1925349)) (node (lf 3457353) (lf 9002902898769591320590) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1543577607) (lf 864780748853870616) (lf 9002902910864219226148) (lf 1543577607)) (node (lf 15906218149) (lf 774704905331245084) (lf 15906218149) (lf 15906218149)) (node (lf 15772262603) (lf 112162266251316) (lf 15772262603) (lf 15772262603)) (node (lf 110016824881924623630630988) (lf 114359611883600) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 783713206178758790) (lf 1135014319085289502) (lf 1107986671322464312) (lf 783713206178758790)) (node (lf 93694038668630720082395158) (lf 6641611579735509680158) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14295916741) (lf 13422690376) (lf 14295916741) (lf 14295916741)) (node (lf 135805189939383) (lf 7674593206973476683784) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 100615985488019) (lf 954875276826345507) (lf 1099005860212703320) (lf 100615985488019)) (node (lf 2056381) (lf 819754091852234792) (lf 2056381) (lf 2056381)) (node (lf 9224371956932425629850) (lf 1062934733338279944) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3162391) (lf 882782498684698636) (lf 3162391) (lf 3162391))) (node (node (lf 303139) (lf 7822194189957278826520) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 116559775957036) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 1071946881670430756) (lf 7047258181) (lf 7047258181)) (node (lf 3490135) (lf 9076861011850404134926) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13355901063) (lf 107212853018652) (lf 1153056755543883812) (lf 13355901063)) (node (lf 12819226791) (lf 100066027552796) (lf 12819226791) (lf 12819226791)) (node (lf 130306155323595) (lf 1008905280094470196) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040935654) (lf 138004682096728) (lf 16040935654) (lf 16040935654))) (node (node (lf 1225023080049508360) (lf 11677491246) (lf 891820484265033796) (lf 1225023080049508360)) (node (lf 105015642742935) (lf 9297969747952281223198) (lf 105015642742935) (lf 105015642742935)) (node (lf 118211661586583) (lf 8265096220299510841420) (lf 118211661586583) (lf 118211661586583)) (node (lf 7047159865) (lf 882780299661443080) (lf 7047159865) (lf 7047159865))) (node (node (lf 5972893719) (lf 963886874261880899) (lf 1153055660595642472) (lf 5972893719)) (node (lf 8389140541) (lf 954868679756480552) (lf 8389140541) (lf 8389140541)) (node (lf 14832804045) (lf 1130517865075179532) (lf 14832804045) (lf 14832804045)) (node (lf 3457325) (lf 9003056020057410568204) (lf 3457325) (lf 3457325))) (node (node (lf 1026919682161262724) (lf 109961363914776) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 98531217821732469624815622) (lf 98967723868206) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547813) (lf 1130531060959739942) (lf 16443547813) (lf 16443547813)) (node (lf 3162467) (lf 9076626829067826954262) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 8781695096670051434518) (lf 1138823)) (node (lf 57727112241161) (lf 9298167903037351002136) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874309) (lf 11677859886) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781959) (lf 1130534360702631992) (lf 16577781959) (lf 16577781959))) (node (node (lf 9597722763) (lf 89620801191966) (lf 9003056034351061729318) (lf 9597722763)) (node (lf 8929043885775664726162) (lf 123155772080156) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62128917192781) (lf 117659958689846) (lf 62128917192781) (lf 62128917192781)) (node (lf 16309182643) (lf 1130538762373087342) (lf 16309182643) (lf 16309182643))) (node (node (lf 14295474309) (lf 954863182198366262) (lf 9076734941847163109446) (lf 14295474309)) (node (lf 4362543157) (lf 8265060166213724373022) (lf 4362543157) (lf 4362543157)) (node (lf 5973385289) (lf 1008922872280514644) (lf 5973385289) (lf 5973385289)) (node (lf 9445872513900345131196) (lf 9003056017858387312648) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12684861581) (lf 7895909108658213191704) (lf 12684861581) (lf 12684861581)) (node (lf 4228309039) (lf 116555749425192) (lf 4228309039) (lf 4228309039)) (node (lf 12986944728738600517712) (lf 1044920335231418382) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3547567) (lf 8560117990604973473806) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 3473791) (lf 828752497295687716) (lf 9463472261)) (node (lf 59926403964965) (lf 864776894657396764) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455614601) (lf 7527136372163099492404) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449976939) (lf 140754334285892) (lf 7449976939) (lf 7449976939))) (node (node (lf 112710479093893) (lf 10603749406) (lf 8781541992974418231352) (lf 112710479093893)) (node (lf 12416622757) (lf 963857187447570462) (lf 12416622757) (lf 12416622757)) (node (lf 16309215443) (lf 123158187999296) (lf 16309215443) (lf 16309215443)) (node (lf 1135041812513980628) (lf 9076473698983914684424) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 84023517546408279848181778) (lf 918844288233209928) (lf 8707908152260916215888) (lf 84023517546408279848181778)) (node (lf 516157) (lf 1134993975838375966) (lf 516157) (lf 516157)) (node (lf 1810635) (lf 828747552714588168) (lf 1810635) (lf 1810635)) (node (lf 3293443) (lf 8707610877302113878028) (lf 3293443) (lf 3293443))) (node (node (lf 253977) (lf 774702701744554008) (lf 253977) (lf 253977)) (node (lf 12953559225) (lf 7822239236948668891180) (lf 12953559225) (lf 12953559225)) (node (lf 1925351) (lf 828752501791981604) (lf 1925351) (lf 1925351)) (node (lf 3440973) (lf 8781587005880947834894) (lf 3440973) (lf 3440973)))) (node (node (node (lf 4764852231) (lf 918817891968114712) (lf 8781587017975575740452) (lf 4764852231)) (node (lf 130303739076749) (lf 8264925057125391384604) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551710789) (lf 9298077846437966217268) (lf 59928551710789) (lf 59928551710789)) (node (lf 130307900154029) (lf 1062963871671484496) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 95668115988614) (lf 112163272884264) (lf 9076843020541638803512) (lf 95668115988614)) (node (lf 93696104730989123407757334) (lf 7822203200455068467230) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16443416773) (lf 9298113886230101524552) (lf 16443416773) (lf 16443416773)) (node (lf 1112522164304265398) (lf 9002758780282980319240) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 118208171532423) (lf 1135019264605519939) (lf 1108015258624950360) (lf 118208171532423)) (node (lf 2056383) (lf 1008905279020367912) (lf 2056383) (lf 2056383)) (node (lf 8389402717) (lf 1098963530357309448) (lf 8389402717) (lf 8389402717)) (node (lf 3490079) (lf 9076689873965052117004) (lf 3490079) (lf 3490079))) (node (node (lf 1368227) (lf 8264925054926368129048) (lf 1368227) (lf 1368227)) (node (lf 97926681079912863791333380) (lf 138550008840236) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 1130538757407031332) (lf 7315693605) (lf 7315693605)) (node (lf 3359067) (lf 1153052356020912142) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2751537159) (lf 819740898585133084) (lf 8560118003799113007142) (lf 2751537159)) (node (lf 16040452239) (lf 7822284264148849655836) (lf 16040452239) (lf 16040452239)) (node (lf 130305886871693) (lf 7527136373262611120182) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040902830) (lf 1062977065811017832) (lf 16040902830) (lf 16040902830))) (node (node (lf 12013723795) (lf 819754099167117364) (lf 8560226106682844512324) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 7896026205547059920926) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553951430) (lf 963882477960216652) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1693418338057388088) (lf 7674737322161552801800) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 5972893705) (lf 1135023665269669972) (lf 1153055660864077932) (lf 5972893705)) (node (lf 4094009373) (lf 954873077803057192) (lf 4094009373) (lf 4094009373)) (node (lf 14832738461) (lf 1130531059214909452) (lf 14832738461) (lf 14832738461)) (node (lf 3391797) (lf 9076861010750892507148) (lf 3391797) (lf 3391797))) (node (node (lf 88858040197222780681601030) (lf 9298059816646293913624) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 963880284776317062) (lf 7822239238048180518958) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449944167) (lf 1130534359494672422) (lf 7449944167) (lf 7449944167)) (node (lf 3211625) (lf 1153029266813255702) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1204363) (lf 3219847) (lf 1153055655092715542) (lf 1204363)) (node (lf 57728185999369) (lf 6420178592157042720796) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259970569) (lf 954858786031042606) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258185) (lf 891820488761327684) (lf 7047258185) (lf 7047258185))) (node (node (lf 13624270987) (lf 783715955963707422) (lf 9076870032243798425638) (lf 13624270987)) (node (lf 93091568025198314593337380) (lf 8265105201110486532124) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510223433) (lf 9298113876334496874550) (lf 6510223433) (lf 6510223433)) (node (lf 7852679253) (lf 140754334695542) (lf 7852679253) (lf 7852679253))) (node (node (lf 954848893111255172) (lf 918839888039215168) (lf 1098987168514900038) (lf 954848893111255172)) (node (lf 4362543129) (lf 117658348077086) (lf 4362543129) (lf 4362543129)) (node (lf 103971162662587912732344344) (lf 9298167937122211463254) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 210014640652382) (lf 1153051256106614792) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 2080563215) (lf 711652306692849688) (lf 2080563215) (lf 2080563215)) (node (lf 516143) (lf 123152819290152) (lf 516143) (lf 516143)) (node (lf 123709958095056) (lf 1130534357884059662) (lf 123709958095056) (lf 123709958095056)) (node (lf 3260741) (lf 7305793436785970806798) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1155205) (lf 878287699444989976) (lf 9002839860469435924516) (lf 1155205)) (node (lf 11068532857727317475340) (lf 1008892084880736284) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128106595131529) (lf 864790092018352180) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943819) (lf 1044943975603830854) (lf 16040943819) (lf 16040943819))) (node (node (lf 918828891447050372) (lf 954870333990141982) (lf 8707800052675719594040) (lf 918828891447050372)) (node (lf 16443220149) (lf 6641602572536254922782) (lf 16443220149) (lf 16443220149)) (node (lf 64327403610181) (lf 9298113881832055013440) (lf 64327403610181) (lf 64327403610181)) (node (lf 1135041811574325428) (lf 7305649318299359805448) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 100615582834835) (lf 954873085252239432) (lf 8781713142954398154832) (lf 100615582834835)) (node (lf 516147) (lf 11543085096) (lf 516147) (lf 516147)) (node (lf 1827019) (lf 891797947497889800) (lf 1827019) (lf 1827019)) (node (lf 3514795) (lf 828739303156154380) (lf 3514795) (lf 3514795))) (node (node (lf 794655) (lf 918817891967893528) (lf 794655) (lf 794655)) (node (lf 565315) (lf 109962706092076) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 936838892849070116) (lf 1990891) (lf 1990891)) (node (lf 3391829) (lf 1098956382189322254) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9597689991) (lf 963853888912908312) (lf 1044925280483475492) (lf 9597689991)) (node (lf 61026049777679) (lf 98966515908636) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162573) (lf 12080513076) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135037413930598604) (lf 1130537660848177232) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 5435940877) (lf 117653516083240) (lf 9076861034940148318264) (lf 5435940877)) (node (lf 105015777091751) (lf 6715425577628246376478) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106488855) (lf 9298167929425630068808) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986913369) (lf 8560117987306438590472) (lf 7986913369) (lf 7986913369))) (node (node (lf 7895918115861830975622) (lf 15033172035) (lf 140753863868504) (lf 7895918115861830975622)) (node (lf 1400987) (lf 12214255656) (lf 1400987) (lf 1400987)) (node (lf 6241820701) (lf 140754333794312) (lf 6241820701) (lf 6241820701)) (node (lf 3162407) (lf 9076734909961325903884) (lf 3162407) (lf 3162407))) (node (node (lf 55528894341157) (lf 98966247473176) (lf 55528894341157) (lf 55528894341157)) (node (lf 112713432342661) (lf 9298113870836938735660) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906709733) (lf 1130504672680280102) (lf 15906709733) (lf 15906709733)) (node (lf 3490139) (lf 7674584207470803320854) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4899151881) (lf 900805692213452828) (lf 9076626837863919976486) (lf 4899151881)) (node (lf 12886327468) (lf 109961632350236) (lf 12886327468) (lf 12886327468)) (node (lf 130306155323533) (lf 8265006136212335362102) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856913489) (lf 1130538761970434152) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12147957907) (lf 12080144436) (lf 1062957271447437380) (lf 12147957907)) (node (lf 9076653868811560468630) (lf 7379562407478526738462) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553853078) (lf 117661971955796) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056427) (lf 936823495189987336) (lf 2056427) (lf 2056427))) (node (node (lf 12416393367) (lf 1135030259721961539) (lf 12416393367) (lf 12416393367)) (node (lf 12953559213) (lf 1135017065582231592) (lf 12953559213) (lf 12953559213)) (node (lf 794719) (lf 1130537656284774412) (lf 794719) (lf 794719)) (node (lf 3359031) (lf 1153056753933271052) (lf 3359031) (lf 3359031))) (node (node (lf 100617059360903) (lf 918817894384107544) (lf 100617059360903) (lf 100617059360903)) (node (lf 1646665) (lf 9298023799943902789678) (lf 1646665) (lf 1646665)) (node (lf 7449927751) (lf 1130538757541249062) (lf 7449927751) (lf 7449927751)) (node (lf 3244397) (lf 9002902903167637831702) (lf 3244397) (lf 3244397)))))) (node (node (node (node (node (lf 548871) (lf 3441009) (lf 9076734915458884042774) (lf 548871)) (node (lf 1035927981061849222) (lf 10201464856) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933703852103) (lf 112161863598126) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040927463) (lf 1130517868027969592) (lf 16040927463) (lf 16040927463))) (node (node (lf 110511187370117) (lf 954848888547205148) (lf 8560181054193896308774) (lf 110511187370117)) (node (lf 1466419) (lf 112160655638556) (lf 1466419) (lf 1466419)) (node (lf 8117504253868195217548) (lf 7896107283534492270646) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1990771) (lf 1130537662727225452) (lf 1990771) (lf 1990771))) (node (node (lf 10537345157) (lf 1008905279020490804) (lf 9003056050843736145988) (lf 10537345157)) (node (lf 3825655861) (lf 8265006123018195828766) (lf 3825655861) (lf 3825655861)) (node (lf 48934106603545) (lf 14362214486) (lf 48934106603545) (lf 48934106603545)) (node (lf 1711436585126035516) (lf 1044909887320686600) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 253979) (lf 6420169582758764707864) (lf 253979) (lf 253979)) (node (lf 12684992669) (lf 1135019264605519912) (lf 12684992669) (lf 12684992669)) (node (lf 15101321431) (lf 1130494775464869902) (lf 15101321431) (lf 15101321431)) (node (lf 3359035) (lf 6789140487533087719438) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1089541) (lf 3473789) (lf 747687704002871332) (lf 1089541)) (node (lf 11611234443) (lf 86871887822876) (lf 11611234443) (lf 11611234443)) (node (lf 99135754527527676485877828) (lf 1135002771931398190) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807456308923179341512744) (lf 1044942876092203076) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5167620109) (lf 864777994370547742) (lf 8560172056890246201400) (lf 5167620109)) (node (lf 12416622771) (lf 783713199668396062) (lf 12416622771) (lf 12416622771)) (node (lf 15034097868) (lf 109964048269376) (lf 15034097868) (lf 15034097868)) (node (lf 139104664576213) (lf 6789041405042750504968) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1237015) (lf 954868679756505152) (lf 9003074066341757288518) (lf 1237015)) (node (lf 106115288719513) (lf 8265096195010743402526) (lf 106115288719513) (lf 106115288719513)) (node (lf 778323) (lf 1130481580922486792) (lf 778323) (lf 778323)) (node (lf 141304224555201) (lf 7305586270103599759372) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 999903581552459926) (lf 7526983234382605828120) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819292335) (lf 7379508371979579588652) (lf 12819292335) (lf 12819292335)) (node (lf 843843) (lf 1130512368188047382) (lf 843843) (lf 843843)) (node (lf 3293511) (lf 891790797451083790) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221798021) (lf 783715955561054232) (lf 7674737337554715590692) (lf 13221798021)) (node (lf 15906218155) (lf 94568469331996) (lf 15906218155) (lf 15906218155)) (node (lf 1044945627757707400) (lf 7896107282434980642868) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68727060930605) (lf 1130537660177088582) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3154370575) (lf 86868935335966) (lf 1062950674377670712) (lf 3154370575)) (node (lf 65424767508519) (lf 8264916051025648255006) (lf 65424767508519) (lf 65424767508519)) (node (lf 12544308438262509879364) (lf 9298077857433082495048) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7986667575) (lf 9002749773083725561864) (lf 7986667575) (lf 7986667575))) (node (node (lf 100615582834823) (lf 1135017070347386952) (lf 9076897076931306881104) (lf 100615582834823)) (node (lf 1564861) (lf 900815587817930792) (lf 1564861) (lf 1564861)) (node (lf 1728667) (lf 137997836812296) (lf 1728667) (lf 1728667)) (node (lf 3293449) (lf 9076626823570268815372) (lf 3293449) (lf 3293449))) (node (node (lf 794649) (lf 6715389545532692463640) (lf 794649) (lf 794649)) (node (lf 1630403) (lf 7896125292435443646508) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 1130531060825522212) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359063) (lf 9003056021156922195982) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11208351879) (lf 711654507528044572) (lf 9076861023945032040484) (lf 11208351879)) (node (lf 11142328850567594819598) (lf 9297969746852769595420) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 100344827939109294114947084) (lf 9298113875234985246772) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 129752774836312) (lf 1957999) (lf 1957999))) (node (node (lf 5435924489) (lf 819750800632234030) (lf 9076897063737167347768) (lf 5435924489)) (node (lf 100617327796375) (lf 7896017198347805163550) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215151126) (lf 13691125836) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852597337) (lf 1153022668803866632) (lf 7852597337) (lf 7852597337))) (node (node (lf 1253401) (lf 16912769148) (lf 9076870068527682142312) (lf 1253401)) (node (lf 4362575925) (lf 1135007169977434152) (lf 4362575925) (lf 4362575925)) (node (lf 15101305037) (lf 1130504670935449612) (lf 15101305037) (lf 15101305037)) (node (lf 3375405) (lf 1107962482066653196) (lf 3375405) (lf 3375405))) (node (node (lf 810742502000967812) (lf 105563317338136) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8412670172895966150788) (lf 1135001672419770412) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676933) (lf 91269867700262) (lf 15906676933) (lf 15906676933)) (node (lf 3473761) (lf 7305739397988488773654) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1204357) (lf 3375481) (lf 1107967979624792086) (lf 1204357)) (node (lf 57727112241189) (lf 8265105198911463276568) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933166964745) (lf 116559910174766) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577847527) (lf 1062950677531951160) (lf 16577847527) (lf 16577847527))) (node (node (lf 900803497552822404) (lf 89620667564060) (lf 1107976775717814310) (lf 900803497552822404)) (node (lf 16308936883) (lf 9298077833243826683932) (lf 16308936883) (lf 16308936883)) (node (lf 53331750395977) (lf 7896125297933001785398) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443662515) (lf 1099009161364930670) (lf 16443662515) (lf 16443662515))) (node (node (lf 14295441541) (lf 864791188510081078) (lf 936857580050448454) (lf 14295441541)) (node (lf 3825655849) (lf 112160789856286) (lf 3825655849) (lf 3825655849)) (node (lf 5973401625) (lf 16912449648) (lf 5973401625) (lf 5973401625)) (node (lf 141304224653501) (lf 140746615881736) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1269899) (lf 7526974227183351070744) (lf 1269899) (lf 1269899)) (node (lf 4362592311) (lf 16912449576) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 936833944174329870) (lf 1843297) (lf 1843297)) (node (lf 3408193) (lf 7231952417295469838350) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483134469) (lf 3383707) (lf 1153012775078117412) (lf 2483134469)) (node (lf 15771984011) (lf 711654510547943452) (lf 15771984011) (lf 15771984011)) (node (lf 128106595147973) (lf 7896026217641687826484) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108541542600) (lf 1130534361507938372) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 112710479093899) (lf 918821190502998046) (lf 891813887195267128) (lf 112710479093899)) (node (lf 16443154611) (lf 918821190502776862) (lf 16443154611) (lf 16443154611)) (node (lf 14430150867) (lf 9298077853035035983936) (lf 14430150867) (lf 14430150867)) (node (lf 139104664461493) (lf 9076437670186895654920) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 47830836371475) (lf 105560633008192) (lf 1071971067906162768) (lf 47830836371475)) (node (lf 101717040857240) (lf 963857189192777758) (lf 101717040857240) (lf 101717040857240)) (node (lf 12765570287955020955674) (lf 1130493675550572552) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 141304157438144) (lf 1153003977374351372) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 253981) (lf 8264852997332330070040) (lf 253981) (lf 253981)) (node (lf 1441187619047702584) (lf 8264952087519248678956) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990885) (lf 140754333909014) (lf 1990885) (lf 1990885)) (node (lf 3490121) (lf 9076689875064563744782) (lf 3490121) (lf 3490121)))) (node (node (node (lf 2617319431) (lf 864774695835664408) (lf 936838888352776228) (lf 2617319431)) (node (lf 12684992653) (lf 9297933718055750565916) (lf 12684992653) (lf 12684992653)) (node (lf 13758980235) (lf 7822338320538517733428) (lf 13758980235) (lf 13758980235)) (node (lf 110016382146554406048989228) (lf 138002668650576) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 86871016292486) (lf 94568939094056) (lf 8707908139066776682552) (lf 86871016292486)) (node (lf 93696104730989123407855654) (lf 6715398556030482104350) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16443416787) (lf 138551887888456) (lf 16443416787) (lf 16443416787)) (node (lf 135805928259798) (lf 747672310840082440) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 118208171532435) (lf 954875276826345539) (lf 1108013059601662040) (lf 118208171532435)) (node (lf 1564851) (lf 900818886352863272) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 1130533257969762312) (lf 1810525) (lf 1810525)) (node (lf 3277079) (lf 8560172032700990390284) (lf 3277079) (lf 3277079))) (node (node (lf 319523) (lf 8264916047727113371672) (lf 319523) (lf 319523)) (node (lf 46734412161093) (lf 117659287601196) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 1130534359360454692) (lf 7047258149) (lf 7047258149)) (node (lf 3539287) (lf 1153051256509267982) (lf 3539287) (lf 3539287)))) (node (node (node (lf 13356032135) (lf 783715955829489692) (lf 7305739406784581795878) (lf 13356032135)) (node (lf 11745419407) (lf 7896026204447548293148) (lf 11745419407) (lf 11745419407)) (node (lf 114912724082829) (lf 9298167918430513791028) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407344877742) (lf 138005084799064) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1237139) (lf 13087653934) (lf 8560181070686570725444) (lf 1237139)) (node (lf 135802505322663) (lf 7084369466302363254814) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116164759) (lf 954875278705459276) (lf 135804116164759) (lf 135804116164759)) (node (lf 1693418338862825560) (lf 8560172030501967134728) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 31337759301641) (lf 963886881576763476) (lf 1153056760107286632) (lf 31337759301641)) (node (lf 4094074925) (lf 105560632983592) (lf 4094074925) (lf 4094074925)) (node (lf 16980353237) (lf 85221547114508) (lf 16980353237) (lf 16980353237)) (node (lf 3359023) (lf 1153049057351761932) (lf 3359023) (lf 3359023))) (node (node (lf 8412526040113556504708) (lf 7822320290746845429784) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023060679) (lf 7896017207143898185774) (lf 127008023060679) (lf 127008023060679)) (node (lf 15369543845) (lf 1062940781927301158) (lf 15369543845) (lf 15369543845)) (node (lf 3195235) (lf 1153022669743390742) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1204359) (lf 3506553) (lf 9076843001849941131286) (lf 1204359)) (node (lf 31338833158153) (lf 1134990677303492632) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120437257) (lf 138550143057966) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 1130537659237564472) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476770955) (lf 774708756708950046) (lf 9003074048749571244070) (lf 11476770955)) (node (lf 1482805) (lf 10469900316) (lf 1482805) (lf 1482805)) (node (lf 6510223437) (lf 123157516910646) (lf 6510223437) (lf 6510223437)) (node (lf 9224480056519836713138) (lf 140754334629998) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14295670941) (lf 963877534855512118) (lf 1044943972181147718) (lf 14295670941)) (node (lf 31339638497305) (lf 918821192918990878) (lf 31339638497305) (lf 31339638497305)) (node (lf 5973385241) (lf 9298167936022699835476) (lf 5973385241) (lf 5973385241)) (node (lf 9445872513900345000124) (lf 9076842994153359736840) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14832345229) (lf 8264843990133075312664) (lf 14832345229) (lf 14832345229)) (node (lf 4228309023) (lf 1135023662652096552) (lf 4228309023) (lf 4228309023)) (node (lf 141302345490641) (lf 1130531059349127182) (lf 141302345490641) (lf 141302345490641)) (node (lf 3178821) (lf 9002839848374808018958) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1122437) (lf 3506559) (lf 8560118002699601379364) (lf 1122437)) (node (lf 59926403915789) (lf 918820090991149084) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147913) (lf 105565196386356) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040960235) (lf 1130517868967493702) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552966797) (lf 13087522846) (lf 9002902921859335503928) (lf 112711552966797)) (node (lf 134702591025317) (lf 1008893184392364062) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134419) (lf 12885819456) (lf 14430134419) (lf 14430134419)) (node (lf 1135041812513980596) (lf 1153003977105915912) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 84023517546404981246148614) (lf 13422362691) (lf 8781695128555888640080) (lf 84023517546404981246148614)) (node (lf 499763) (lf 810742494416699432) (lf 499763) (lf 499763)) (node (lf 2056413) (lf 1130504670667014152) (lf 2056413) (lf 2056413)) (node (lf 3416479) (lf 7231952416195958210572) (lf 3416479) (lf 3416479))) (node (node (lf 4362330137) (lf 819738698689347608) (lf 4362330137) (lf 4362330137)) (node (lf 17248559293) (lf 7896026213243641315372) (lf 17248559293) (lf 17248559293)) (node (lf 1990887) (lf 1130504672546062372) (lf 1990887) (lf 1990887)) (node (lf 3457357) (lf 9076734911060837531662) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2617434119) (lf 10201096216) (lf 9002947946860493013028) (lf 2617434119)) (node (lf 8707709974640019669132) (lf 783712104586002460) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551710733) (lf 116560312827956) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127590605) (lf 1130533262801600592) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 783713206178758790) (lf 1335336) (lf 1153049060304551992) (lf 783713206178758790)) (node (lf 101717107957927) (lf 7895990176750040891422) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098999269653364932) (lf 8265105225299742343240) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 135805122822326) (lf 1153012773199069192) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 118209782210711) (lf 14227767363) (lf 140753326932056) (lf 118209782210711)) (node (lf 1466539) (lf 1135006070465789992) (lf 1466539) (lf 1466539)) (node (lf 6510321693) (lf 1130537656016338952) (lf 6510321693) (lf 6510321693)) (node (lf 3178789) (lf 936825694213242892) (lf 3178789) (lf 3178789))) (node (node (lf 1400995) (lf 6715425574329711493144) (lf 1400995) (lf 1400995)) (node (lf 97926681115941660810297348) (lf 7896161321232462676012) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 140748495478820) (lf 7852564549) (lf 7852564549)) (node (lf 3391835) (lf 9076897040647423164430) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2751537157) (lf 878301993364799516) (lf 8707691956389057855526) (lf 2751537157)) (node (lf 131403384938639) (lf 8265006121918684200988) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323589) (lf 105565330604086) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407344877742) (lf 1130533264412213352) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14161207443) (lf 864790095440904244) (lf 8781587035567761784900) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 8264961087021922041886) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999917328870719638) (lf 1008918474234003532) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1693417238545760312) (lf 891787498916200456) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 5973155865) (lf 1135023667417153620) (lf 1153056760375722092) (lf 5973155865)) (node (lf 8389107757) (lf 963880277192015912) (lf 8389107757) (lf 8389107757)) (node (lf 16980353181) (lf 1062934733606715404) (lf 16980353181) (lf 16980353181)) (node (lf 3424565) (lf 1153051256375050252) (lf 3424565) (lf 3424565))) (node (node (lf 88859811084653856798556166) (lf 112160387203096) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035937878814244998) (lf 7896026214343152943150) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047274567) (lf 1098969578946330662) (lf 7047274567) (lf 7047274567)) (node (lf 3309929) (lf 7674737329858134196246) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1335435) (lf 3375485) (lf 1153056754604359702) (lf 1335435)) (node (lf 1400875) (lf 6715326497336932417564) (lf 1400875) (lf 1400875)) (node (lf 57730333810761) (lf 9298113871936450363438) (lf 57730333810761) (lf 57730333810761)) (node (lf 7584161865) (lf 1130512371275055172) (lf 7584161865) (lf 7584161865))) (node (node (lf 13624500363) (lf 810737553727979550) (lf 1153056755678101542) (lf 13624500363)) (node (lf 11363716799950966136882) (lf 963856089681149980) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 7583965257) (lf 8265105215404137693238) (lf 7583965257) (lf 7583965257)) (node (lf 8389566549) (lf 8707493781512778776584) (lf 8389566549) (lf 8389566549))) (node (node (lf 954862087519273106) (lf 12886237248) (lf 1107994367903858758) (lf 954862087519273106)) (node (lf 3825541145) (lf 123155906297886) (lf 3825541145) (lf 3825541145)) (node (lf 778333) (lf 1135030259722092640) (lf 778333) (lf 778333)) (node (lf 210014640652350) (lf 9076870015751124008968) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 86441664369572064459407374) (lf 6346391613663047041048) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 516127) (lf 1135030259721961512) (lf 516127) (lf 516127)) (node (lf 140752589668572) (lf 1130537656418992142) (lf 140752589668572) (lf 140752589668572)) (node (lf 3293509) (lf 882783598196326414) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11074117765) (lf 734173610880778264) (lf 9076626836764408348708) (lf 11074117765)) (node (lf 11068532865973856059404) (lf 85769423487004) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107132035209) (lf 9298023803242437673012) (lf 128107132035209) (lf 128107132035209)) (node (lf 15772246187) (lf 1130531063107223622) (lf 15772246187) (lf 15772246187))) (node (node (lf 918828892453707914) (lf 963857187447791646) (lf 8781587028970692018232) (lf 918828892453707914)) (node (lf 16443154597) (lf 7527046288075924013086) (lf 16443154597) (lf 16443154597)) (node (lf 102762974726248130400632900) (lf 9298122889031309770816) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023543) (lf 7674584199774221926408) (lf 2023543) (lf 2023543))) (node (node (lf 118207768879251) (lf 963880277192015939) (lf 9076861048134287851600) (lf 118207768879251)) (node (lf 516139) (lf 954857684640038952) (lf 516139) (lf 516139)) (node (lf 2056415) (lf 1130512367248523272) (lf 2056415) (lf 2056415)) (node (lf 3547567) (lf 8560117989505461846028) (lf 3547567) (lf 3547567))) (node (node (lf 237593) (lf 10200875032) (lf 237593) (lf 237593)) (node (lf 581699) (lf 8265042159511796252716) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 1130517866685792292) (lf 1925315) (lf 1925315)) (node (lf 3424597) (lf 1107963581578280974) (lf 3424597) (lf 3424597)))) (node (node (node (lf 10134560903) (lf 89620399128600) (lf 1107975676206186532) (lf 10134560903)) (node (lf 11142112669538808283150) (lf 7822230220953321111580) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 59928551661581) (lf 138550545711156) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413930598572) (lf 1130538760359821392) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 122889) (lf 10939662376) (lf 1153051259327840312) (lf 122889)) (node (lf 135802505339063) (lf 7084360459103108497438) (lf 135802505339063) (lf 135802505339063)) (node (lf 65426915254295) (lf 1135017065582559304) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986913337) (lf 8707691939896383438856) (lf 7986913337) (lf 7986913337))) (node (node (lf 7896026205551489900690) (lf 15033983072) (lf 140753998102616) (lf 7896026205551489900690)) (node (lf 2056363) (lf 954863182198259752) (lf 2056363) (lf 2056363)) (node (lf 8389369933) (lf 698136016963354636) (lf 8389369933) (lf 8389369933)) (node (lf 3211559) (lf 1153035863212032012) (lf 3211559) (lf 3211559))) (node (node (lf 88255274414894044227608610) (lf 8264952076524132401176) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 125908377247941) (lf 8265105209906579554348) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443580645) (lf 1130511269750145062) (lf 16443580645) (lf 16443580645)) (node (lf 3318163) (lf 8560027923010472411158) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4899282953) (lf 918841536836894748) (lf 1153022670817132582) (lf 4899282953)) (node (lf 1425580) (lf 7896107269240841109532) (lf 1425580) (lf 1425580)) (node (lf 130306960629957) (lf 864791191529979958) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129722695761) (lf 140754334580840) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14295441555) (lf 13087703092) (lf 1098986069003272260) (lf 14295441555)) (node (lf 1515577) (lf 7527136360068471586846) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 123159530176596) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 8560226073697495678984) (lf 2072701) (lf 2072701))) (node (node (lf 101715094462601) (lf 138546787516483) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953559197) (lf 13690830888) (lf 12953559197) (lf 12953559197)) (node (lf 6510338079) (lf 1130538755796418572) (lf 6510338079) (lf 6510338079)) (node (lf 3424567) (lf 7305586271203111387150) (lf 3424567) (lf 3424567))) (node (node (lf 127005875364007) (lf 9298077831044803428376) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453701) (lf 109962840309806) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927719) (lf 140748629696550) (lf 7449927719) (lf 7449927719)) (node (lf 3309933) (lf 1153030366324899862) (lf 3309933) (lf 3309933)))))))
set_option maxRecDepth 524288 in
private def p31191 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x782932c3730e05497637d925ca4c70aa41b15261877a173420a83d4a4bf091c1b1525d8d1a153292dc6b10e2d4966077811ca4af069c1d580d4818705142c581aa817f02fc00680c2a3530ea48d452558ada0f6424352538d5a1a9c2e345238d861c72234c3770c961c1a0d3c18b034d1196232852308d146362af864523191d4e8ca8752a4a326640da8a2ea49f071c0e181bd13011c6638c8997038227a238cc1bf038a29da092c5730e31047e08f800f0249024e0e980390bda0adc0f640918126002c048524d80be0242925c04507c118f631e8450a493026423780bc87f701b41fd5247a3061f821fdc3c709e618541fd52458b9e0782921c1d505c2081a268c4330c61132e26584d10a9949060ea860d040948fe2ef862aa47b0a4c1b1523b85160bd289dd13b217242ec37090c2a27748ec89586e5227548ee37686e3226548e600e815ca46f03bc0b04fc9a46e3f247df86ed1f3148de91b8fb90dc63e4a91bc6e50dc23e523c2c8010f0948d623b84a6a46712bc2a652318bce11fc1f3522f9b3a366c2a6522d8bde011c1f1522b8fbe1e7a914c81d0eb1489e34586d4a44b10cc911c60b2435488607883628143063c050521f84da09a41b147d390021f4a90ec09d019d0fd61e383f4a4370f1c1fb521983aa4862909c3c724254866103860d0c32111a90bc3811509485631b866ca42718641fb52118c2e081a907c0ef02b54836251859c8ea315ac3a8520b822a040c01240ff81fe043c01252098b7a1ada903c615240b0f1c1fd5203878e18641fd518183124602104c1d50c3208228bfc5670946121a406c18922fd1ff640687fca40315a42b58a8ea3ff1a2c35a51fd9a3e196c5f1477b8ace121a39fc73f0ef547ee37c8718a3f320743cc51f78c32081a8f9c7fd101a1e6a3e3c82f0f8d47a64118768a3b746243f147cd8fd61f328cac7390f9525060c48940a30315d48bfc37f03312bf62ba917e950716a48c08796928315dc4a047378f3220743fa46338316063c06741a98946165c2468afd0c6633342b381a90e4e03540d48bff0cd60e74667873715062ef48bf8a7d077218c45b991e3037e18844f690d123520c3c6414a838442191c8ca41a98e56329c8ed818b194e069c0d4806501a202544a08a23838229f24a0c38b03311cde06280c7231e2c32399c6a106e61c12319c4a30b2e159c51187270e6e1ccc541818922fe0dfc8eb819908de2f04541818919be25041dc8b7b0c6631240f383190d42076c81e8db70a9a133c34686b88c672dec5418633021227cc049831f00f63b6a399c5670946288c39387370e660dec1dc827b0c6229f45b98621021247a418f89ec8e67128c3998b730632310a399d1f30ace165c2518afd14461c9c39b83b7077209ec318873323eb18845b947339c1a382c8e091d523d229f470590c508a6475c0cc80fb03ce02bc23c8025206e429c024814703fa176c01983bd03063fa483a83d500c61e5c85887330c0a13743d083eca3d3382c53e91d70332024c23e91e8a3e7288c1db84a323e647d4615831916b147d61878b72a3e7128c39b8a7d0ace128c57e8a230e4e06248bf91d7033211f41dc863116e6188470690cf23aa079c81b8bbd0c8e076c62551e9a18a433c76e817523d227228f8d1b70d0147be390829f105a20bc3b951ed8c1218a28f5c5ab0da147a632389f48c672a0c084811713e6145c66946318c6216ac31951e78b6e16f433651b98b5616b433648218c1e1b4239bc4a314461c9c39b8379199d1d0641686210e82200c34147379446128c3938ccd091a09ec5b98621199e46e45de88210c8e1cdc4028684a3cb1a0c8dbc82d105e200a404c3750c8e209c340873b8e7620221bac375236d478e0d78b0ca3c30e648efc307235947768c1881ea38f20c48c4837186e2471a511cafd0946165c2b3872b144607046534a23994e47740c4818b1445477653e86f923820e2c0cc91d723aa11bc057854d01e600948e191db83762c328ecc35704f1475e05a8198a3ab075c0ec8362a3a703d401251d1889e15328e7c6f90712196c38d51cd8c421a0a8e5c2a70305472602e808d001a033a8e3c5630d421c128e2d1b3075d470e06581a88eeb208c3ba51c187920f2c2a651bf8a0a12b426151bd895a139a8c5d18b0d0946ee323823ea373333c5de91b78ac646d63238706944706ec51151b3a3121e3a8d8c7410f8e139a8d7c199070604828d6c28905a146ae2b18704a353062c0a181a68ebb17ac1f246758eae19ce40d875c81ab19cc2da867481a7034c00a80d495fb128c1d98afd234f06ec6534afd89462bf41d48b0c95fb128c57e8ccca34b20e45ddc3af0f271cfc3c94afd8946320c25183b315fa2eec1d58b0c97770e34653830b075e1e343a0882d071a2ffc5d3c66b0d8a1c7a3f6c7330fda16a257ec56709462bf453e836b194d2bf68bf8ba706d22bf41d58280974f45fc5dd81c506ce2e9a8d1c14703054686391919f84ca467641a877190161dc28cdc66b233316143914ba7a2fe27240848ba6a32f0e8c39551958d02464e13288030edf20bc3b7519181de00928c7c18b035146363408707231720148c4c8231041461e02e80cea30b20dc3aac7eb0ea9460e417882ca303206c3f6517f831202dc3a8c38703311cf639e8750a2fb16f42d6838b0aee042c38d81090d75) (ReplayFast.packedGroup 6 0xf540414481878e18246df8dbd004e00b401490430bc210bc1fc83e309d613c4239c48108e6153236bd04f009e05e49a680828ce304dc812804f20a61824827867102ea020c01690430bc218aa338c7470ce21f7c1619350826f18246df8dbd03aa04dc823904f040a081c9b582e305d20bc482190331fba0ef40168179009a020c3a2881d0f321b5c27e83d720ae12ec2ef868b0d6a0e1490f413783aa1824028820705860b8c17890331fba05bc9bd80830006413c26e81370e9e20043d29322a6f701443a493798f161ea4991d32320aa4dde2fe83eaa6eb052c0c1537380a24cfa92fc2e905de0d8a3f7c81d0fde16a2388c65d0cc21c4492f53718bba4dbe304862aa6db0754103536b8c164da621785e10c5d4d9e0ba904ea6cb135415c86baa6c74d743685361a66e0cc29afc7490f161ea494a535d8b5e18aa9adc60b26b317743155299839e013c3019298a6af18dc3305197a32e0d8a9aac2e3040d4d4e1de802d07ad4d463b19340a46f05f491b45a78d161c2435a43d58e8a20743cc85a7244610bc82183bd005a0f5c1ea84fd263e12ec22f905720b23ccc15c82cb007a3f740be92d0a63f0ef498f45a7809e073c3a28747103a1f7c3cc876303f2169c3019059244610bc821931f805a13f498f86d6a69b1d1440e87990e8e1f7c3b1804f0dca41649a882c3058a4d342798fdca6a3073c0fc81f50bfe096406a9054a69f08b41b1534d8c160f1c1fc86d5085e1a2c821934920ad4d2e821842f07ed4a0e9418798a69300b427e46d7805a0f5c27e84bb20ae177c36b534789b21b3a9a2c68b0d9d4d0e306862aa683073c30281f8a487183492146718c1218140e783bf0e8a1d243a3881d0f161f7c3f787a90ec60fb40fb84d904b219c2343c7a7266a07da338c6d50b7a1a1c33885a90c6a415299fc3bf0c02136c1f6532384e249023fcc2150bf205c404187490e8e1e2c3ef87f90ec6189c33c932320a94cf6127933b848a0d8a99cd1f90f454cde1dc905aa66b1f7c3b153338a7a1212991c1cf03f24c8c0fb82c320b209643078821266316f4337532fa4d61fca996c0ef005a410c1e28029004e36fc6de80df1f16025401281d903ae06541b181a104e64b220cac24f032a4bd2995c65f0b7a1ad227ec3bd0bae12f41eb44fb89f614ec27e532980de484a993c4af09f14c9634585eb0b8d1d761e2875ca6470b2c98a53218dda1b9c819931f8572415a014c02b00523cca099c3bf07da04cc98987a4a63b180427083eca637020c17dc7df0e8d0be617c834f05f54c662ef862ea62f1ad414786b8a62b073c98a5285839e08440fb928501054c562fc805703f14c4e400874ea62301a41fb530f8aca4c362c3859ca3ef01bc8fb530b828a162c27c530989461af20b1c0350112005405e415f82c6005c0af530783a600fc0f351af81de046a35ec5650b391ae635e85af0d71199600e80af235d198e33285ad0cc54c162af80a908d2192c11f9303904e1db6405876ca6031a843518cbca5ff281c24c89f6a5fb17bc0f752fb899a153297bd2f725f306fc0e38a94a5ef26440e18a04a5eb025405c52f38d161ada978c5690e554bbe16f82db06c52136977884d037620fa977c1b5038a2292976c3a705e54b9e2e28024a5cb4b9497352eb81de05728e9d1d306c508de85c8f3d046e3cfa974c5ab0b5a19ba973cf931f2a1b9c7cb52e5a5ca1bb43748fbca5cb3ee43758fc6a5c742ec85f867921794b860e592df838e279a96ed2dd036a071c56c52dd93aa06f44d052db838e4b660de89a8a5ab4b5450252d78942126467252d5836a2c7a960c0a915151da69608768a17342e47b286e91ec142e637686eb1ed908de3738f4483c342e489c912b0dd642ea017c1cd005e08dc0f050b9a5aa44c437490b8a5ab1bb437390c0a5a71a2c41052d181de0482967ccb5259b071450252cb812a0342964c09501994b1e04a80bca58b14fc1b146d78d161aea369c6d30b6e1b5a961c9cf036a2b1a960c82310614afe95f8a13037a26c295fc1b5038e2cc2928d251037e26640d789b0a57b06d458052bb8cd6463295cc66b256f12648c652b581a2089c04a825693d30f142b2856707cd169692789e88b47169429885a2a5670b44958c8330eff20543bf52af878a17ac26a83e693d327a44cb81af135d27a60da81bf1459269695789e9039606f44d249e9a55e26bc0dd89e8a55f06d40e381c5160d4ab636886cf05e213da955c2e509ed06660c48198a5530e8c33747198e32262e0e581c70386262a953c5890b39260695381c5037607044c052a7a54e262c0d789a4a54f06d40df8a20a54b025405d52a3831e062405d52a1812a033a94fc2a702354a760eb8227004935566aa86dd1a894a6e303866ca5330b1c0fc52978032171a94ac60507d54a4e13886130ce10fae1df83eaa5234a4437486e721994a4687386ed22b53d760758f5ca51f1844336528d877e016c1f6528b85160d8a944c6df0dba4312943c04502394a1633987428eb31d64941c81d0e894a0633987f2a4ff1e8440d8742905b20b441787baa4fb005c00e80cea4f712fc41287bf902a1efa93cc69506c549de2e386fb0d22153293acaa1035e2cc2939c6070c5549c61c883ae9027209437987398e72204a937c5550e0149b61de83d4a4d7206c3d052698a72152c2435267839a)) (q (ReplayFast.packedGroup 6 0x62c061463d879218f2092c6f9024948061e2924aa3ef0f14918475183121d428e9c56724011a5e37d86968463075c118420583aa0812101c1d5040511461e4845083df074c0f741ed83a607b20f4c1d303d107ae0e981ea8403075410043e1878a0f821f3c3c507cd190637e86408e2f1be438b47158df21c52389c6f90e250fe61e383f8852b076414a44b9879612e20f3c1d303cd06960c581a48357062c0d541a38316068a38dc6f90e3546ae1bc91aa87c70f141f147f980d61fe23c3c6150f0d473e0359242a0b7019c91c420980de082282cc3c52459415e2b991cea0ab11e41f1505386ae0d4417a504f84de0342823c4af09e9410e09d8024a06705fc9265025855e0d8a1ebc06103aa09bc1024029a3a600a40c083d69fbb185490d43338c22486a014d04f00521bb499090330666416a7c5c06101110ace2f382b29e6701843cc47658f161d92199c3b906650b7e10982de9d7f14cc27a4dbf889e12226dec2d706c5207630786ce90374a0431347f983aa0bc490847a1a65e189a1ebc0291d7e0f5c10a90251b7a1e823dec1d505c6185c10147a180523afc1eb8215204a0874819879920b21b84827420783aa081c10282d7243d19962ba86648f3307546df43d79d7e00a41eb8425209d1d1e3f1868790461ef21ebcebf0e8e40940278747204a0f5c8e98687209e3afc01486e10dce416482b905b09e61a2c7ee93211e66410c2e6802d0ff2414c2f287090d6d1d1e1eb91d323ee413a1ebd1d30d0e13648278ebf0052411c1df85f700a20fb43d187a1103a206c3cc87430dce415c01486e120b23ccc82185cd005a020c28b83d68d0f474c8278ebf00521b84373905920ae1a2c99b90250bf2013c3a38fdd05ca489c410861520aa411c3438f8b00ca48da3a3c0290dc241643739057266e409402781710e8e020c0168f3320851d1e0149337204a17e43a487470f161f7c3d48763262a0b0c9138615208e4a0e1df9282a66f185c1719226a3a7474c8275335a4ba153407b84b8a65b09bc965520380de480a98fc0f30a994bee99886ce89a7134c97d531d877a0f5a0fcc1cf03f10b7e0e785f905bd4b261c283628d0f073c9bb825d0d0d169e2f285a6a3a7474c01442e183aa0b828fbc02903aa47dc17186e120b14a0e26e83eca3a71bb481947cb8a5e1f2c40a87d885c30b848fb51cb81321532828c06924093cce34585eb26c936fe30b93549507185c36748018c7215323d2d28301051e1e1e3806d09e60fe21fbc3c700c60fda3a7c01d01ad00a6828802907ab0ff43184331905e1e1c1a2402980520cc40348f8b00c62a0a198c0290092414482383bf06620f5402f806100ba3f748128f8b0c0a060482784dd07da1e94400874f033a05b409c82c326c10f5682883d5005119c613580d287ab3afc1ea80650ce10f568238dbf204a18140e78331077e01247ee904f09ba0fb43d387df0ec60f5482c82cb03f6416c12c83b905050f5630483d49b7f3afc6dec0670ce12a0e06f8ebe8053414401483308f3f1a2c368474d878e182c21b83f68daf07548fb408f82f6023a014c0291d7e18be0c08481806e02221f2c3c507c90cc6819904f0dca1bac82c9057026f182491f407590361d32014d05100ea00a4305813685bf0b140fc42b3878a01042404029a6ce411c028807500e636fc6de80290dae4094108903301be03947c58f33012a0acc82c92c9026e3f742dc85bb20b60ee43188283050a474c22142b38b9201cc30493710c5e414c22185d120ae1a2c9b2427d84d60d8a09bc5c90c5500a6823805100ea172409b80292686409406f932d1f163f74964936f20b1068615982a706c504de0288083026e1d249bc9024826f01449af808280eb01d40d040778c6a193a03ac13700ee1b5c81281cf04fa182c9b5904300ea416430180df1f160254068904f20b209d482a862b077a177c2ee905720a61a2427e8635150501d609b827d26d6410c36b9025042240cc03a8073209e4c7c3cf87df0ec619c499b860b039e4b2c12c827304ea41542ff935d03f60b0c19583310daa0b7c27991ca84fb04dc36b9025042240cc03d807500e636fc6de904701be3e2c04a827d20b24b247ee905b077218c41ea82850506110c2dc85bb23a7093c12282730082474a964c605077e073c16584e1263a1e9c3d287df10021d8c3a781fb027209640cd92c884fb411c108827d20650f5631586310bc2110a16fcdbf1b7a0b6e99e828484fb18249b180951b7e36f416182db05be4cf413e83b506c609ac068427d8c1218141df81cf04fa09640fd87650f161ea49ae934707d904de09b804f00964cd481241a181ca3cca09bc1a1208e4d2c09b90590dae409430181cf209e05d404187470fbe1d8c0fc82c720660f549ad9052a697182c1e3802d26954cd67c5923984de4902300c5b90b7600920d0c051026e416436b9025266a3f74996813720b2014436b9025266a3f740e786011b7e36f406f80e51f163ccc04a93510106059c0b99033007a065407781a1269a1e9a0d0c3bf07da48e426c81a101a2058413582d906c54d460e78747269b1f7c3b181f704b2034291cc3bf07da136491c80cea66b0efc165931d26824c8e99a87a68daf4904137867181be3e2a09bc60926b204da240c48307c504de8298137204a013c3389047209e120436b903302ea) (ReplayFast.packedGroup 6 0x20a158c0e51ee9015602a82b11ee909ce2268640849f0a2c17b405580063c6c02a802700564e9c8334055a7561f7c124917100063c6c02a90990bfe093c3a1808307fa4e64894860b245a18b47e685e304ba419c98c81f6849f45c42ff827321ba1f7c1248673274a07dc80d825904ba09fc7e6824b049e019495a4055a09e4eac3ef824922e2000c78d905b1f9a0f54041874324d601549c947df80063c6c027804b2132416c7e64273807a4a0c3ef93ab0492000c78d8283050a02b490c8845108626e406f81bb03963f344ce89c3019609cc2c4802501de069a90cc0031e36092c833802b22aa05f493f901a8fbf413c8aa93ab0492000c78d87df02fa406c90c824b20ce00ac93fc0031e36013482793ab049245c4268863122520ff42fe808324fe016290cc28504fe4bd405c80bf07620c9c00a809708f218c490c82788fbf000c78d8e8b1d12260c3ef80df03823f344dc819525ea0ec499d53ab80063c6c9d4c17522a94c660018f1b00561d8c17d808307fa4e6498c9128a733000c78d9399080a0104886531980063c6c305922d27514a0612c9280a09f000c78d80eb227d0b5e305842f2631094e0018f1b004e00ac0f590668493000c78d8e8b1d120924005825322c60ac47ba803f20ce083410b909921ba183410383b5049e0a12158c00301ca3c6a129c00b001a000c78d821504364264833803f1eea000c78d80d9209e3f32124c25304923dd2152c619040909260018f1b1d163a2406c8fcd0492458c10a821d0436426486e906700ce09bc100820505ae0b742d581ed03d60ac412183628493000c78d8e8b1d12416c84c820d0422419c86e85e303da07ac1248243054a0d8c13983b105054e660018f1b07fa102c202939884a7000c78d825320ce083484c821b22c6000c78d905b2753037c7e6425380063c6c9d590dd04a6426410a93a8a757000c78d821d2753458c9d3c24b2739094e7458e8904a6092c0f593070b5616b41528207243e0054101823105ba0d8a129c2b104a54e9602b82c503f14e8e3df852ea74317b40f6539f8a6213e29cec5e303d545ce8b99154a73714ec2ce425384a6079a9ccd13f221a178441153978bde07b29c9c4d122514e4601d843b01194e362f781eaa717092c0f55283877245da4d6c03903cd000e00191548c5f48a418381e2800700dc001901b0267017c0bd80888007049c01b862f1f9a0674941913f271644a427d84dd0006458c21f9341012242640c090dd05f20b1457a932b0951000e9c5912909ba049c27d9283227e18bc7e6819d02da10342fb805902661e8c00191f9199210ec88685cd24da114c253932b271a26b29c5d283227e00dc03193908e9b018c3a652838c5e038c7e6462f80ba4a0c31790dca5074e2c02e8e8b1d124e4c83380392506458c109909907ae09bc2d5820103d607b4145824904860d8c1d480d2a50700e49cb843f0bc644fc0f5824b25054e5e02e9395806e02329c9c2190416458c82d9098a71f00ec21e808ca71700dc02e87f1271e458c82d9099011a10dc894915502f6406c27d84dd27160bfc17c82c516c14e4621a808ca71f455402e8089271b1bb49c5c18121b94e263769154a50703a47ba51738dce45ca92dc5f9042a07da13bc27724b51cde39b92ac80b3016494141b9940606e458e538789ba3f629b9c63b26e54e1628c850914054e0e30b8204a70308b42e3537f86f60b029bec6c314054dee38686b8a6f313541f353778b6a19729b9c0970461284628c850914214dae8dc9272a6cf181c90a526188b249829b2c25904fd4d861dc8284a6bf0b640b042df80ae0b7a9aec2b909ad4d6e30892048f430fac33e87a0a6ab159c24252ad80624ab29a8c03b0bc20f8a9a6c3a503454d2e16292fca68f1b0c81f534180c2023299cc60926894cde01a808ca66b4ce41f6532f8a7a1672995c58903494c9682590490dda40c2991c4d50eb94c8603183f4a49b018c926426d834609b41d48200a623113c0504db99b7236ec2a647378e6e4c162e68626a5fb484497dd32324714ab622d9260a5034a04908529f8bce0f8a94ac05f011920768f3881ca5130ea4942c589231d4a063d4876503ed09c6138925b8c2608121fcc61907f1493630583f88e2317943885245a3824cd28ebc617255904ce02c8132a387013c94251bb8c1e4bea8bec3772609415637e917c905f0ddc8dd4823878a415240ac0670119202e01a80888fe3017404447eb8c0e18b23f4c3c526491f7e078929e8fbb1b6c94441cd839a49123edc6f924b5148e2c085228fb315d48eb41df839a077a0f2c1cd03c9078e0e681e2832706140c943d1877a0f421e9c3bd07a5067e0c3819e83f7073c0fd41f5839e07d21f6c3bf07d907de0e781f68f2b0eac8e147838f2a1e0a3c4c7eb0f111f0e3f587e88f731fac3e147af8fd61ee23c5c7eb0f5d1d263c5874880131f7c00447a78fbe1e9a3dbc80b0f6d1eb640587ac8e97202c3a547ab902a1eaa3bbc8150eed1cd64118734868b208c1a247b390461eca3eac82f0fa91df6417877c8b531fc42d4452f8fb214ba3ebc7db0a5d1f563ea852e8f131f7429747358fae14ba1a2c7890689002639a8008a4971c242f2932a80ab01549bb52438ad64a9a91cc05b268148c62079372a45b0f1c988522783a64bf2017c5d5005d484602d92948187))) (q (q (ReplayFast.packedGroup 6 0x46648f888350c8e1ceca214a7fa3121dd48c28c0114fe0dfc0858cd10212311c1b7828916ee1c9c9e28cd896ef0dbc1d183bb05fe2ddc0ed829aa8972c3440a8bbd0442031c1cf82650ee220d48cc51858b0a0e7c3649184a8930dec19483baa88f019c10051698c4245a2a22c6a10de53f0e809819d1f855016a028824a3330e7c8cc5443891a06a43408649198d5106310866b0d0550fea0386f6a3370e6c8cd42a386de076c18c82a2a87b1ecc34384670a5a5072a1dc667231950e62f481eaa86f1c9c38b91fb264717949918660a86b1c9c8fd54338abe1c1aa18c693049150be37993b90e4146160988725230a067aa16c9ed036a2c32a15c6a122f550a62f481e884bf07cc12f54278aca4eba11dc1db047650961a1829ca8470dfc1dd54118c8e0ddc1ba80a5282150862a885130b29507e0f485ed0bd21c6a3b5c2410ed60a8aa0ec5130985506e110823ea8330e2c8fd54178abe11a2a0ac36928161e3c1d7833f067a08fc14f876b8eee1daaa05d1e90eea502aa09c7c3099211642ca5411a6060902a07c33d053d5036256850509cd502e11f8343053d50262f29356a80f1cfc40c4815902a2c32a02c7bf0985500e0fe92eca8030e4c9f1c58127c54f361c98720900b47c43408529279a20129ffc57d27654ff636286f2902b20548d3482d895a141436184c3105a1c829fdc39f27c50c4e18983aea7f319ac39153f78a7a12229fac5e707c91e263c48828a38b0db48e28704a7e715a454253f18b0a4eca9d5c55b0de64eac38247af8f5e11829f7c6210de94fb63a8803d015a03ec01253eb85124f761b993dc8c27184c10153e98fde1e8a9f3c6c50e424ee437853e58f72205a9f1c6c30e414f862f481eca7bb0a7c3bb93cf904a1c128f2c6210d0933168c58700980725042bb825123f52a0624c93ce902b09ec9ee88150b0a0e7c0d781bd15022de46018afd0c4219ac6628723093247929efc4af09ed4f7640a8f20a28307cc1674f21837a336a4c6c2890d8a07cc167877f10664eca40ac81513193b8e0d78a8499bf4cbc244498d835e29f240ac8151319330e31086f0980b19ac8f84beb8b5e4d8240ac1092322041c57e810b04f6092c40a89f3894a168a4e8cc4919be334c3528b7b0c621ae499d916d21d241ac10d81811e41205639383b90c621ae44e88cd316f64cec6028cdf0d3e434c81e80c70436083c7cb8ee3102a41ea4e8c7270d7227444f5c6b9189633545be83190d46188486949d18b0a0e7c4e880c70cd61c8c418883523121dc4132833913d627be34f86a1188927ae38187050c8a156c66149d197d62d1c31086a10632434a4c6c37d036a27cc13d89d1035e06f41cd898d13e22bf48c8856b13d609442c2866b22821c9c39189f51062157c322918913dd45064f989eb093247ec4fa8645094a45024f7c7330e02276c34f811713dd1e063b88780a7b720a43e18594a7b34eec9d953d7a7661a7c418918924dd4f562ad8732a7a70ae435c53d180da483a9e7c64523e347c439153cd8f66119a9e5c58923514f2692e86baa78f20c48c48732a78b156c34f8704a7871a7c8d553c18d8a45e29dfc64b15494ef68ee8704a7771bcc9dcc73910654ede3df84bea76b1b2439053b387321b1439053b18a76135a9d7c5870b3d4eb62b2859ea7571ce441247cd8f9a20da9d4c61507ed1ebe3d78828a74f17b40f453a1904a1ce437b53999f720674805539388a2153294fc045253d4e262f286b726c316f432e533b96f60c6462452c98086079a926c5e303d146462b5880ca2e715ac0cc516380da0fd2894c3a1064e0eea84cc3a71b7a09e2833c5e31f9b00e40f54f1b886e49323a7c533099e49120cbc03d024606240cb854c898f01948c842b18d761ad414592c884ef1f543dd84c6849303c414a405580ca1d3c0b2400380aa3f3413a8fcd049201a40018f1b01a202541584249a2c6000c78d917320ce00ac12482770eae499c119805526763f3213bd12900aa3f3413b90990c0a000c78d804f049219cc0fb825901a9458e8b990670b9e458c02a85c924e54cee13a827ea66300b40bc92238f4a13f28b9c05524461d248b9427780ce09da911d22322c54cb614b81e2a64716f435d5319858a067455552838b6e4cc293fc5ef008e07aa89fc3b306c53f3689f8fcc832b17bc0ca52238bc649ca3acc75903c53dd60218f74a433162c8c751778d1e0a528b8c04107c145562f7804707cd437601680829d1716f42d686ba80ab000c78d805505611d2602182bf2741094e15b81ec832b011c1f2405580aa458c0018f1b032a10948aa419580063c6c0ca804b1f9a013c84c8049265906569d5805522c6065483382530492000c78d80830e8a48a40e6823322ee4d849c490dc832b1d24894913f1f9a00fc1e381d300d2025401280f11d163a2495080d10756065413e513f8006037c78d510d84ba496a129c0031e3600ac0169067221a17bc12582528e9300f48b880031e36014402a91630bea0fac90c913f00063c6c02882490f521d2491193a90105488e02a916300063c6c015802d20ce44342f7847907ce13548b9521980063c6c028917100aa458c12487a10b92173c9c590668f4317d43d0504f8bc210e4411501b808a4c8a411c04110453dd62f189b9856a07b2421c299108521160369222908717640f147df82ea) (ReplayFast.packedGroup 6 0x4d249188e8526723a223efc0df1b3201943194675a71e38aca0c8dc90066014c1fe80c11caa10cc7338e75043619d43ef94191b92030472a8053086639d410d938f1c56176c01983fd06c2152c0c685410a8e1d148fc9229263a49b40f181cd09760a5c0cb80a91aed19d6024804b0ce95066a0c80391a9a00fc0728d76a8331d240608e5500a6506473a843f1a9a10cc720938f1c56399c2f183fd1d0a4d243cb926b24624dbc74454199cce5064a288d4d1cce024c9125451a71e38ac2e6861b03a6014c1fe818d0312063c01694651c820f1c59e80251cce518c024806d1b5a05c4041874523f24c749a484bb28a23a12a32d38f00e6186c02983e9088d094e2f68252a71f01140608e5500a610e473a8e67271e50663738e84a71f030472a8053087239d4733818d0312135409182b9244b1bb4707405380a650649128d9900d201749c75225a44a38ac0608e5528ca036c6bb538f9c824e3c6a6522583161de49128d4d0836399a912c05300c639042008e669d03082c199c2c51555014e9128e7500a638aca0c84191ccd014e0298d4d0666023233ac6331b310cce01d8d4d00a7014c6bb863301b23662029d2251cea030472a818b28ca38ac02980351a9a10743bc4053a44a39d40608e5528ce39041998e810bea0f1ca328e2b0b9a06340c4818f0c0202e459e8025245a08cc6f781d31b323724029825d0066083c33a5467a44a39d40c594670ef151960209464a8cf030472a841108063534715803528cb11e49515281880a0faa912c0c11caa4a046a692251c82062c3bc938f881e399a9c6c27904fd4a062a58539266e4e3c24584a4818303040718d98967b06340c781d500de009246fc035017503060608dc9167a35dc246854b0a72063c0c5938d04664a0403488df019a38ac242825904ea09bc01985db25463a046f780350bfe3534106804f0ceb19d4933528181823724319805d1a9a019c6f7820d25014da613a80d2a5033904302805b0c6601746a6840b03164a0406948df967a35dc02083c5018237240c6818f031601a406680250c0209d41378e811bde4da473a820f0cfa237a9c6c54b031214e40c780bf0172010424240c1967a35dc246824b007e152c0c48539031e03049c68484a8bf182c3154b3d967a039c6a640d784de035a59ec0dd28be3662055cb7f147202ac59e54639bde085473a54618b96085431340d7831e062c03380d6a8bf0174319545d8ac60de438342a580de0a92170c06f0c320b84902879909f118b62ee862ca8b32bd40638bf69c3b3874a2c8403083238e270ece1d1c4e10347115459a8b238f2a2dc5b10b660092a25c5e7007610eca2554598802398aa2bc18d031e0f1401d8024a413482432f46758cea07da357c0430d5d515602291aea8a701441f65451857e048aa27c3c5078e111a9aec18d031214e42a3811d26ba046aa26c2e30da14b9e0c6818f0b864b9aa25c47707c5510e028821702f2020a300c18d031e1802a1ac2c7169950b636281f8a833062c3bc4dd18dba37423edc56f070a1f6a510c1cb144107a615b81e8a827179c2f284d6a7f715c404e80950a9a0d340cc53f3807a25020aac14f02aa0092357c2bf199d1aa635486af0b8d4cee1d4858b02ae069a90bc5b70b561aea8f7c44b0886182c90251e38752050c0d151d38b1605140d251a78b1605140d342418752054c0d1423d84820ce411e4a21838606f4510517d8d4245d2790c38b0e2d3b8e2bb941899b33b1483082152055334e4128777054533462a987b92825333e2f681ee88d3154c9ed84689913160c9fd4c85835212923c4c7890e0d30060a4818297770d9c18a8bba97831b0ca064b0d8f9246249e147798ef2469c5864bbd8716250423e812484771a841bb86470e06209441387770eda08ea4f5c72b0b3d274635086a319a91de63bc837f199d1de63bc8cce8ee71df43b948158ad250d23bcc815161a50b44f58f21021615ac8c881070212079c3bc83b9180227423bcc56b0212041c0f391910146042c5e08b7b2676334c624836f0d46076c151903d0ef21ae43b68bbd2869080e30b8202988715543994a6b844245f24f5cb0d13d629aa615c3a304fd2ef63218240950b076c18c8621077240da535c1bd199527ae40a8b0d285a2ef453589eb0c8e0ddc667810b2322028c08489ef0e06209c3b6824116e6076c62149eb94f627ac7714a7b87021c9c89449eb864e0dfc085912902121c9c31889ea94d72c3440a942d177a29ec0d78a6b06fe042c2b59191190a028c0848c2b150a30046444c47818e506c132876f0ecd30063938b7714fe50da542c36f0c8e156c38388270eda09040ed8b5894f729ec40a8bbd0c8e0ddc5868585285a4ecc4189189278a1c0c3508ccf021604246224a7b961a29ec0d78c0094f72054586942d177a2a1453d8815285a1b146238ccfa3c629f2623c72716ee0e0438b85e50216464408486bb286e16dc345847d0c52452433e916e950b16141cf81af150a042c66a810918960dbc14486c5060e1a8c8f74a7f88fa168a53dc815161a50b45de944b14fe29ea600c56b27e52dde1c091fa94ff2ef42c2839f035e038c8f886430c8e19248e98a7f06fe485a53fd435199d29ee0d78a7b1062466253dd18914fe161c5bb854f0ad6159c2b48a8508d229ea5bbc585073e167c2ce8727091a)) (q (ReplayFast.packedGroup 6 0x4d760a483f109f54d46299854309154d2622f90a2a67314c49fb42298dfa08a41b142c985920982821c14120850b3e02e808c84b70d0c12d82cea503032c94053358d3e145c9d5531ba31e025479051f3a3e6193a973c10102260092735c56d1cd54a5e0aa81a6a5230d5c1a582c0a503032401252698582010c0f552678c8e2f2292dc28d0049489e0808024a44b08ac13c510da21a0662909d1d527020d8a8dac28706ae0b3c0f88278a31700fc9ce518780d2111a886c03d01793e060cc803d258d3c860d3918f00ca0342749c04107cd3a3e00e81609d131a442e34e8580c2080273ac34304c139ae1ec84848463026c1184e6797262d042ad91b49adf15c46b74e55845209ca720c3a906c5387601f938a9c1f191424c918b1bff1914a194dfb84ae08941414c05873a30123a7c5430e9d37de1cc93e685ab100c16a4def8bf251826f5c18927f5379e20794429bc71544a0e4ddb8afa4f5a3d0c4090f411cde20a87368ccb00343324dd7873a4fe26e9c051250108ee18c823a98070e246014dd1809e44326e2c0f526bd35962c28d649ac30e646b041e98bda07a26e0c41b269136e61d292849b634a4436d86e30dc2432a3ecc1890fb11e560c5879484ab17a412a4d55855e35526a6c5eb1a9920561c088149b5b15dc79043f9887a4d42037c06f07f1362602392269b0b0e948d34d83a84a08e26b9c5890b3d35c60cc93f3017935be0cc8095241535961cf87209ac316049da47239ae235bc2a642c9a3061c8c38f852b05920cc26afc14307520bca6acd18f0ef1196e1b693c488ff136c7c044718cb6049212ac03f04aa07ba19ec47108fe153216ac02d0b9a17dc16a80830e8a1d0c8fc926b263a1414a2942d58bee00b42e685170a1e4cd498e42d385aa0cf416947d786761f5a6aac0f122ed3546027925a9a9b01149bc4d3180be03bc0bd81609a53146c28c850f19ad348614b86b89037206c0fb4b3d8066176c93348c180364a5a33ad31b0eb5152e2e6926c86a710b416bc47720b1035e01f8e0e8183014c06080d705ae37241a988c10a9619d4384860387721caa2a5d37105ae37241a9854b0c0608346fb86dd1bf5180e6e88dd28a97379c1068dc086a74dc42a586671b92093402c800b06ba0d4c319938c8a974d9c6e482d70bba37cc6a68e6b1d2608441268e1303d21b7474742d78bba4d0c06082d71a5234c46a285dd0a820d4c1ac854726de13e417e8d590596137c64a42d7818234c416b8d2d11810b5e2ee818d0a82151c0c5936f02fa0b5c9ae800b02ba517c27a42d7818217749b78d591aaa03042ee936f1ab2180c6a285410a8e0b5c31893671a7a13d41fe8d5100b6136c99f87a91a0e19ac3b286c503f50f5e023805881af014c69683d7018218b42a58d4901822cf406b8d24967b03046a28b3d0f321b846ac4b3d8016357c300c0db1a41152e060862d0c02152c0058067167a03646af8d728a97030431686010312152c59e80d901c235cc72888a984a211f405f46018436030431683d70c0222a400580411ac203642a58d829153086c060862d07ae18041e281d5031a063c0128067167a03646af8d608c03086c6e084250c5a15042a382e10316111c3bc43d7818234b430083d71151180669a86011a9134b60218058918323046968d31041634d26afc189031e39026a6cdf3041a373233acdd7041a37fa316c6750c5a352259ecd950436360a460c8c1042e08446d848c19bb608346da48a99c16086c6da43d7843a0f5a3efc0df01ca357a33ac6751bd608346e24675842a086c6d8462d9a62083c69646018432087469643d79a92085c6e240c1831603043bc83d70c020754030945724263872300c60d0c590f5e0608d651aee353445486311bdd03066b28d771a9a150429c83d7115237bc21f859d0c02082c014815b010a18cc06046018a7215042ce8de302b6021431980e31b090f5e2a0853907ae0f1c21a8b3d0b3a021c0ad43d787ae36222a5c18f031609bc06643d780c206242a0853903160f5c01a808724a216942ce843f0c6618846d643d79aee359403081d528ae152c0c681890a8214e42a3818f0fbe4b9c3008675004a0f5c102827b01721984934843f23ae13d44608dad043237046dc84db1ba5362603081d5031a06240c7818b130221ec04380249acb35340c7818b1aca461c6c44d659a9a06240c780db1aca00d4720c251017138ae9b382789c1f17a412a81ea90f706240c5887a9bdf37141058dea915322a410c82131b6122a66da820f1bb521ee43d88a9038221a243dc1af037621ea460c189031623040d7888a9b9318349ac4dad9ae6036c6ca488d911a06bc4614d99886202326a6c1811a9935de01c80589a9b06242a085390316056c2cf83b913011f7e0c6818f28b519d60c6818f0b7e1704012415b8312062c2d240c181c6360a02cc24d2871014e02980c11caa19d46a684351c8210fc73a85f71cce0ff40c6818b0fbe1e5c93580590dc236b474486ed00be383c172817f02b51f7e02980c11caa19d46a6843f1cea399c9c78e2b283237242ed803307fa06340c4931d097600dc08e8181244919d673386751c820144039938f1c5650646e4803300a60ff42a08547088e1f7c6d684f702e235dc041820d1bde416c06f8d989aef014c0398675271e111c7208e2b07fa1d143a191f924d6) (ReplayFast.packedGroup 6 0xddcaa995550592555e0848bf0aaab0424618555386ee2954164941194e206bc57b53a7aa86342c3238ecb052e09fc1d183bb06fe4cd40ed93a728220c0c53855439d964b541d0912928920dfcaa1955195d2553e0d78a62aa874b54894837f1a163b2c11d9335947a06bc55b4a5595b206bc52a4ecba5aa342c1d28d8528924cd476586d32a862f946378ca5173e1b140ed862120da49348b7554385fe53645d78bdf0b02530e35094c2a9b3550c62d4ecba66a4b541d2944907760dfcaa78be518de3b2c6528b9f03b65362aa7c3a507760dfc99a92d528923614685954f186231a45d7954d14c5553e68583a5266a4b54a248bd10c8e325c5c581db06064e9a8e3d1c723795536a298374a66b4b541939129069252dc13f52d5a66a4b52aa5c1312411552657481b513bd551e4e181b5156d551650a81b51665275656c81b513a9279657b81b513c94cd6aa0837f28d25514aa38d0d17a20bfc1bb8c9718b6281408b933519fd551e1918c5aaa8b342c5e88d0d2a8708ec5c55541952a06fc502553f938606fc51e476793be06fc53142c98cd6191c11082c90ece200ca0d80e90d0154f652a81bf13a954ee53881bf13c954e60a4805d030554de181839d13194a5e2c59296a9b30c0ca6c51e78c42383a872d1e7052904d68728135103d54d65ce81db17c554ce34f8c62a85330ac1dd53a7a1be50a48204715a74e50a438a553184de478aa92c6472a4954be1b3829eaa5b316c1808c96aa574fcc940452b84a20a0209ac373230604d429593b2a4ef185493b55298de64ee438e552784420dbc1a255258d421c0aa91cc0305015486006801d024116362c6854ca95b4fcc0905267a4ce33e45f286491a3d499ea56864524cd52b6a568be288e30e24238551f87120d8aa89c56d0916544c244551d8bd21972a8dc01f00320332a8cc6c70a0a1bcaa8bd4e906c5545600e801701a1544e1ec84a8aa2316b435b550f8d46345aa77c03d02350dc61b88a1498fb1a5425b8294987731f4a778c3a98fb0c541838c7c853b0a2414e550d873204e4364812d2565542e8d386d28cdb16ec2e0866caa13007400780baaa0f007405d47258b02341212dc699054104e62c08724826b0a2412d40058272001409a550586e637faa81cc130cd6342aa80c12d241153fe14882f6a9fb17e40fc54fb873a1c8438f85810cd6346a12dc6c504b553e66128ca5174e347a8f3d1e704f153de18a8b06a9eb190c34c871aa9e7190c5bb54f18c16171aa77c30b1861055e1d48156a9db1a2c90b86d09517190c3248125151553ae1ce839917f153a625984b1052948261cc86c925663582768c5e52411357e8f181431da2357aa73c5e303d943961b88ae884cf19ac872426384ce0cfc13154e586e2538e8ee93e2a9c3177c31585b70d6d3e3610b8f8ca9bf00dc08d54dd8b561adaa6dc13b052953667a4930720814e5e0239396a9af177c35b54d5801e005c04454d3886a13daa68c3dd095151863629460a99f460c9e6423f86d208faa66c00b0239532e1c294870e35532602182c0a98f4b5c68554c5802a002c05e54c397c62ee4a5f8b40a9830e14358856f0e3552fe3108df6a97b00d49a051fda3fa2b1c5dc8b410b0a1884a5dc30f1bed52d61d594b4a973127c66554b7a3c609bc6af54b58902032c02f81a2a9671614310869f1bed52c62db862aa95f018c04652258b72183c9128024a95b192c67b53d7a7ae2812a55c22b015e4c42a54c2350e05529e2f2865e90331e0c40c54a58c2e1b52a51c3770c8e20bc9818702a9430174950549f8bd2197a392c6c90e494d3e37e934ea93b12bc2b683d909ad526e2ee862b293316d432f549782a6053401252338ada48caa4ac00b01a14b069608a4b014e2f22a49c2b91b5952469f18a0ea5830294960548f8d361fb2a46c68b23d61ad2a45c7cd09c5489e08b8383031204243ec8665244d522640f93c4a66b1b1499a4e4185163902a43c2c10bd249a2a42c0a90c9608f23b7c561014e2012164c39d0ede0b2212dc39523061df412d8330a907162c0d5519f8cd60e748cf8dd6a9030e743358264a8ff0e948c7547d8ada12120abc58b02ae06aaa3dc6150da1139e36384ad0a0a04c427354518c2e1b42768d45105ed3b2e5f280a515453ae67658eb904323b42a3cd45f27060bdaa3bc5270d0e130a402c499073a19ac40254758aee0ae438d54738aee2504128871aa8e32fe44ea8c1b0a2e4ff2a37c0a10a6a1c6aa36c14728052e9e1ca8ba6a8d716e42df866ca8d30e941dd5467814e3d229b1c60926c5519629e80ad0141518e36290eaa8c31b0c64f545f85160bcaa2dc49908cd515e0d38065231d514e40f8ea9a3063582753d2cb03453a967528ea704323aa2a28c61700ce0812a21c6090da150e602e808d001a0332a19c05d2595509625c854ca83b0e749f154198e5251229d5c66b0c8a12648f8918d0d0215e419c8803231e1dbc9d553fb85560d8a817c28d06c53b5e83f8ed7042e40ba9fcc05f02c14fde3bf82d2a7e301849c153e780c24db29ebc07b171546f62c08dd68413141c8de420384060824100806b09f54ed614682c0a7174e2c65253ab818a09929c0d38116c5096e12d871ea73b190c11f538f893233ca9c6c35104ad4e2e5cf81f318494e069f88ab6a6f314cc27b53678c3e1a129afc22b06c5)))) (q (q (q (ReplayFast.packedGroup 6 0x257c5e8826506d20dc2357c80704c1184e966826082730e64364813925624502132c0fb2a56478a130ccb5024b04d41c08d0b04c244a4092827b29d60994601827b070244a452a9411266a19ac3628ba7106620d43bf8771059307cc1878e752281099609a838104c244a4092827b29d611c468586f903160e946c28c030776512417f82650c86091c1b1828705921b1430991770e2e14c42b781a7024e0b443bf877d1066203ca7d8b4b1836330c3518bf08c27007400b813b01a2068a164cbf914e21dbc648426587020e941dd8b770a6205f40d34125826a0e0413091291a161bfc09281890aee36b4771810b27e6250408486990bca333c6aa82c904ca0e8c9a783bb0cc2485c35d82ff030247f4241847d08ea1e7c315844b24ba1de42bc849f0052184c61894bf16a9184e0ed91490d8a2d8a132c135024a25046d6838104c244a46aa8ee303121be49b98363076204d41c08261225253ac09282c91282028c77186431b5a04240858d0b0c26485c3cf86af175e09945f846af860e518a309cbb917f230c457b866b04420dbc62342c99b5a0e048948d5503121be41d2946904fe0d8c0be826b0345049609a838104c244a468582c92822184c09286af0746512499a87152aa2076c362862120ca41b49b890688d5f0e0430981252252504452a8265844219ac1cc8264824b190c5458649024a06bc58a4613949606bc56342c9826a0e0413091291a160e946c283bb05fe1c9416485730e2e1a645c594bf192d0b2696080bf298e129c7af4261826a0984601954084c304d468582c905fe55046d68ee31282524c34c8643014609fc30992c32a920984aa34613a92636b4a5a86af18b62f445c593d703b63b22130c1db04c10b261c083bb071a0e941d083a313aa16944f2866b1dc6300c32192c3044209965d388350ee21cec13280e30d0109861b7876a826b343413082ff1a1604d40e081c507260db41d7878f231237fc5028a9519ca2bf408494d917a1098668682610ece04d2130c2610592062c3c082250756469c09a836d100e0e1c57e94c7094e39841b1861303160eac73091d523c60a44083895f2501201e0e08a948f03098406a9503026a070454a8afd298e129c8a24135826a32d2130c13504c232d43b3c1bb163d0b3616681c1037628b2166ca77035e2c1a130c13505920b341d591a704c232d40e0836d152a184e08483718726325c682952d234a3582130c2cd026a0b248f191a9019214c465a81c1152a257ca5b8349221a076413042cd826a0a02164c135259d099e8d9927084c30d2414887d9250104d668582c906fa09ec13382ff026a30941ce8261166655142c29129065232945cf898d18dd098613d8c25073a19ac17f83a5173e0dc4652938b04c20b3450a83291b0a31bc68e8581131909866128343174a0982166c39d2a1a0b3468e437185fe0c9c99d8a151a3a143c8de86c30c421e0209ac267059209ec68583710ece53ac09a8afd0c260ca440383732aaa2fc48ce8b54900f2a8c63189970cd607cc95b8e671629184e4ea86130cd612642af8645100a4adc34080db0672464a09ac2ff0b4a2954a0883290cd64cd4aa881f31cce04d45164767864e0c8c4ea85a50cd60e7457e86130932191495b91f106e616145744613962a06d44fd43719a16099c164827b074a0dc4a75861315fa1d9c1948d8502161ae44038bf127563142403c6d306e62a8c362942a8ecf2bf4a7583a505fe1d9c4d78bf11696302c08b84990c8a306c8f2869f28e21ce440349af874a0bfc9d589fb18a232445c1811719da145c3628621174e1e069dc86f48ecf2bf41b987671816540c95b476795fa4eac6724613a9d60bfc3b383291b0a1b4c3c08c3116aa2fc436281f30cd6427c30991788f031e045fc8b4b1842160431086a11bed1e06369866b0f021b1406a91788f0329c48e38c9e8ecf0e9417f953b2a7a54fc33581f30ece0d0c1308771106a2e9a3b3c767059b162c0d3918f024e0314166878104c51d9e50281bf2a1a2a721b8c3a505fe0c9c99d832306e22bf43b38bf118a20e749d5476786e6318c3b38997a3ce302a3b3c66b073a4eac4fd8cf30d4226ba1b8c7672a7a19ac1ce86a106e2265c54e89af8a1e1604361952886e306fc1b891dd2921099e164827b06fa342c1dd83a50742099c5998c25271619ac733426786fa0eec1d083a5071a09ec4d78a8104ce55547659557233b19ac0f98e6702122ba2765c10916a9099e99a8a5528220c3c1334e67818e46648ce8262950309ec1be83bb071a0e941d089af06e62a0457e810b15460a24631830304ce306c2ad86a527b9318e5a592b917052a8e5fc92b919212a0699a8a5528220c0c133c1f304cd26be4ea95470b4a279433581f315fa099c18689af13f61614540426784ce184c83f42c99a164b5476582c905fe0c9c1948c6316662e7c6528c6f035e16143108aa31bee042ca874c6398c62b1c5d785852985318e1bb93a70216399c11d8c3115d252cc6314e67a702477473353a7a66a08ecaa842c99d964b5468582c917ca2ccc0d7839f15460dfc89483bb074630943358221018e09945d2c771106a53e2164cecb25aa342c1648ac7035e1614525837f02160eec5ec83a3174a375c418918927aa04245d742c99d964b546859543274e0b241d1944907762ba41bf954e8593) (ReplayFast.packedGroup 6 0x152429b83d72836122230ec61d29e2556c714853f078e074c29b86fd0a920d842f792771cfa39943a486dd1cf51876aad84251c4a18743fdc6db29d6193e4ea8e6e8c3b14fc1e381d30a6e1bf42a483610bde16a693b8e7086a71b8c36d8e0313aa38c2129c6350cf2193a003d4f11a961874a788d4b2a92094caad8d3b299a14fc1e381d30a6e1bf42a483610bde49dc6ad91c71a660ff42f994f11a96527c3fd86730c4a001ca16425383a6556c69d85ef238e34cc0e794cd0c22354c29f83c70a6e1bf42a4836124ee356c2f983fd008e53c46a595471a860d4ca4f8d4f0ffa18d42d486891aae094c3718d36a93f53343088d5320b2114c93f823329e2352c1a98d4f293e01daaadd55b083a0ff420c8c911a8d55763748e06aab753c4aac8d4b07fa3242a78c1d30bc653c2aacc41b1cc954b6a9695579c2e1b9c7045261805a49828e3c6fd0df60f1c8e355558dca3992aa9c6fb0c2e0bc436c4a838df62a0aaa8cde9078e1bf42a483610a7e14dc0e986e11bfa49dc2f686e71bf151ee37d947aaa9f27546ab55499a86551e20f8d46aa8b38c43738e24aa87391c3738e3a93ab1bec37c89d4aa831bec37c8e490db6391c4eac2b713a954fe37d86cf0da2136416192faaa7b1b0c74e52fba5f64a32a78c6fd0df60f1ca78553b88a654d601f824b258d54ce37e854906c214fc29b8e331c3e0f1c93b47a58f4a4d4aa96c6ed2a571ba4737552988be49b2126c6fd0df20932a8dc6fd251d527e37e86f90cf2353c126c24d293d437620e90dcaa1f104420e8e1eaa1b39942088d46aa031b0c5fb54fb9c6a10146ae49178d86245aa21c6fb288553e6704840d1c09288672f86e31c0d0b3651082cca967386c3718e9ca92b52cca4a8e08a9ef53dc201840d1c4953de71d84191c3d53ce3768e3aa9d71b8c3708e08a9b316ac36754cd8dfa1bec0e983c50bde171a1e8c5d1097a11641e854c78dd23a1aa61c5f70bf23782a59c6ed0dc23862a4ac6e31ce1524671f8e29080a352aa39c19509464552400c38110014eae2b293aa98df018463743eb823a5124091400187fe11642e983eb000249b2a38c2b5260d206e2fc881aa8c7069c3bc54378b120e940d3542b89ba001276bc02d0ba64c72047c05f006e023a764ced70422082c764542580ba022aa0dc24b24fd462e125918aa51b181494641e580660792636d53518d93b361058ecca8270dfc4cb4bdb97b6192c6775411838628baa05c58727bd50268fe93369d8b50247628edf04163b4aa04d409042e08448155409a072083483b54058ada135a9eec06104094f5e86f90690416426a9e6c01729994ee61bd91a507752d163248b44a757135c29d859ea52f0e9494b48018e4e1c5a25fd4130cba1bf440044558512540219dc5130d3e157c256857b28421f843f18687231212fc3828701067611543ea53a78e761f9a9c5c367062a2c1a139c65104e54e0632b86ad0e351d9e9ea86a528091c563b38714a6e70e24a3944e78b06139a16ac05105a9379e0158de68ccb06243324b4b872e2d2a392c57d0e494dc61bf9468a69315946b953358ad250da6c1c36f1b051e261b68788905b160441652d586de502a20aceed082a3c1a967d01b05814b361bb8704a5871b3c17c4a378aa628da960d3ff15e94ae62f583e69d5f03ac0718eaea5633c1406f8fb6a4b701ac97551fd802a002c05c51c78c32171a65fccbd0a0232fa652c577057e4702241c48319491fe63fc84f4a0433f2c77690211e0d47061c2871aa36715f49e651a5869e0d1c160519d803a003c05e51498aee1c6a8a0c09b06c543b620e90f29c83062c7204fcb9f9643ec2029116a0eb3f2c776902188063bda7e5c411083a43b27e0c5530aa232aa7cdc5530aa230227c6c14b28bd35c62bb8941012a35c2765d2690b6e1ad2761c5df0bc60b023dcc1c70386260a3c8c7b90f213ae63628a6e9d4b14242898b249d27070c0de8a189d1f0e14354871a851f071c0de899c851b0a341ad828f2849286e0538a1a9d13044408c8088946b072c0e18a349ceb4d2485e4e67a21e44ac2088efc9a3b35341604ca58bce3a4a505c519141532460318c6f80720232512c0a9014a2892505c5090a26282a628c17b034d311e6238c6318a2083c10d8eb898c7311c10e82131d71314675d82152041311e6238c510416085c75c4c51a0ea083476e4c47a06e40a41088ec298630194033945e87070e0c0c491d524b60d8a5fcc5b70b561ad25f8c5190a2626aa5dcc39522812ebe2aa85530aa233c25d2c58f13492e0e00a8e8e96ab005c00581229697160c098819e960f0e4c8d293e29547170c2d886ba8ed3506c3b48dd68ee71dcc14f4a9d9b5a50247714a8b8d4637da540c53929e6030253bc56f24a61c5a516cdd723ba37fa50ac14703fa0be24fdc2e9243d279608586ba93ab17b435b49af935e543c63749af8d4254ca4cbc571033126367e08fcb0dda3e6a066d51b019a171a309c2eb0c25201e00694948f03003400580ce8edf00e4044476ba3823a242a640cd9182008406647679d4a08747c647159f0e3e5410d8ea48d5f188481b461381ea0dc6349829484c30c1c8744135894e3d62092c1350d5e300c09a86af1282028c3098ee30c8636b434c810904c206ec092828106e22b1c57494f728290dc6084838b03121be41d591d5234e)) (q (ReplayFast.packedGroup 6 0xf542f180310cee0b5400386fd0df6074c72b803f1cb617f431a83d30b8e18243068e5f1bca175c8c58d6c8baf073c2e983bf0c0a1e5c93587ed0d824a321e9c03105aa395c33b85e303f638746b6845f129500fe37e929a80631bf4018929b006219dc01f845908b6000416a81fb0dfa13f49498e771af237c41258213260e0ad4708403f806219dc16a81fb007e13f473b942d1bda174c00391b9242238743d18d7523f2181201fc2d503f6339c018942d05aa07ec27e80010df219fc6f88e8d0426180c708403180620b5433b81fb007e39e42f184fd1d06174c0038e1d1af618143cb926b0bc638746bd85490a7e14dc2a283d301ba48ba1e9c5e3000e416c6fa805b1cda4cfc9b78e94807f19dc01882d503f613f474184590cfe339a018c2d50cee07ec018879909fa39dc33e8ce705aa07ec33b83e90062001c3cc84fd1cee19f4666844508b635e401f94c680631bf437d81d30bc600c42e3894b08b2116c37e86f90cba1872018c5e3000e1bf437d86f90c1a19743cc8df124221e8c8fc8e1d1af200c422d83d324da12ec2eb86b51d0d1e6622c876f8cf6339a33bc2d503f61bf437c86771c52178c3b7865d1c591dbe33b8e2905aa388437e876f0cf64a6c717476f8cee38a42f182d51c4207ec3d48ce68cef0b5471080010cee362c1a98e3301ba35a470e85ed1c621ba4701876f289a34ec10a8dde8edf024caa24677800214fc33b8e03043a084c69d8ddf00ba09bc3b78e852352034a33bc61b00020b541f480d71a7608546ef80670f32359a06bc03900ba110404640598cee38ba000c00100b235a406b8e2d00860b540fd824b28b22ce202cc00100860b5471081fb00b238b422e8b7e9acf0d4c71947a988ba38746b440018e92151429b84d70e920b540fd83e9000e1be40008e5d1ace54746b687a9088a543a3d4c7491cba1be4a9487a91cad54a62f183d4aa3b0b5406b8b391cad543e5ba869f16f92ce616a81fb07d2001c37c8e1d0496178c2228b7d16e2192c59c4d678002010c16a81fb1ace35b4a63c24b28b3079c0b18109017d359e00082d503f613f472b87491cba1be43d4c45f170e1a7c5c04605806254a227ec6fd0df25472000c00108b2116c30284fc8c3b38746bc46058086178c70e80591af113f622d84590e9213f4302874901ae3844a638e768c0b359c6be86e91ae913f63a482d507d2001c37c8dd3056a17a474384fd29f1000616a81fb07d2001c5b88b8100023dd427ed4eb0889000616a81fb0df22e1c34f82d503f61be400387490dfa13f473d80012a3a3a1a000c5cd0bee19fc31387f50fe647e4935800089fb385c46a86fd0df60d541ad81d30bc6171c306860905ea37e474c82c716b50b563a487a92a8a18742a2853709ae1ea430284fd07d2001c16a94592a1e2dd4a758446aa1f12f4a758d56a8b3543c3d449d18dce51623d4c6050c3a13f41f480070a7e14dc2a28e290e92135c73d84bd16ea111caa384f71b5613745c8460589fa5524714861d07d21ea422380070a6e1be42a2874909ae39ec4e886eb097a181462255498f5218741f486fb0a7e151437386e10e92355c74c821523ae37e23d4c7490c3a13f429b854509ae1ea473d94eb0dd63832aa3c05f02f61dba3d4c61d0a8a14dc26b87a92a19543e3d494590c395436a7594598dda385a3d4c6e70c3b51643d4861d0dd23822a15c5490a7e14dc2a2824d2855513637d861728995166a2c83e90df614fc2a28e711ba616ac36792ab0da153e65be8b750d4a2d3aa75c039056a0604a6a8120a85739a470e942aa8b31874a2c864f8db6193aa4fc6f90e515166a75861ca85b1bf494953e9849a353a6e9c04313711ea63a48e6e8ecb06a4394461d9cca13f62f1824d0c5618243a484fd1d0e39a436e800289fb178c3a4861d24e618ac30484fd0be64d0c1df86350eca38c47128ddf1c6617440e792310d124fa23b2c6350bc618ac30485f326860efc37c85d30eca39bc7388e731bd21a2439581cf0fde0ee43af92991c111d962f1862b0c1217cc9a18dd31d3237e49188f750f52385c3b2929984224a626e9cdc10f2e49ac6e944fd800e38bc7368e95005a48c43d191f909fa1d24748542b88be1c8a5a3cb7b0cd62d1a30ec61d1b4f10fc318461d8bc61d246ab862b0c12351c36e8d5a87ab1bf437c865c800f0f5400344878a9214dc126918b091507ee2a48537090e035c24240078c3a07ec00387859a9638fc207950c8c3b001c0fd861d1a7e10346a3461d8822109471d44ffaa1e34fc2018d3a83f7001c01c81fb29ce4e5c27f94f71c7d13fe00381fb272e00e4a7381e70c3a017412584ff0806365c06d8d7489ff53dc7144321891241620fdc3fd0122001c0fd832107aa38fa190c61d00be001c6d380611bc20d541ad84ff05fe084c16282f316b907ee30e8167052e0d5402e853f00be06ac030835b03f6103427f82ff05e637a46d482c504260b7c55587610f0a06ec19044ff800e0ad4a7c41fb8c3a017402f80610092001c1ea8d971bda36ac27f825903f6181615a8e0c83f718140b382c503f61d84989819d2856399227fcdab1bda365c1aa853f03561bf41ad8545285a19bc141860f06520bf473e84ff1c1a13841639458a85b36ac6f68d9706aa14fc0d58e7904ba0674569461d80720ff4046400787fa187464880068913) (ReplayFast.packedGroup 6 0x16ac6c58dd100b1012e00094f1007201cc018848d03f6001c2258b70807f00c40f4867f000200e4003926123f21fd46f79550800300c424681fb000200fc27e8e42807f000470f803f1c7e1734018848d007201cc22283bd03f6001c37e86f908b24984663893316e21e5c10e82151c0a37844ea92931c8e391431a85f5291d00fe243803980720004a788d3f20ce08cc70f85e3006212340fd80070dfa074c27e8e1d1c8635ac2e984590c0a1e6c3fe803f0cf60b5201fc6fd0df601dc722860712a6171a01cc031000200fc69f803901d235aa01cc039006212340fd94c6807f00fc0258031091a07ec3a480930dce13f47434093878e1bf42a483610a7e14dc0e98e691cde17a436d85a8809700fc018848d03f613f473b403f878e00c424681fb0dfa1bec29b854503a600fc02580931c5239e422c86110b8e17b473d8e6509ae12f4732848d0a7e14dc2ce859319d9024e0498e2f03a61bec37e83c70c22171c2f695448127018c0e98093238e17b413883528127024c018848d03f6038c0748d9d2a6a35ea049c03108b219fc1e3848d03f61bf437d81d30c22171c2f680931bf214dc2a284d71bd212f46774093806212340fd809304262e12049c1d30df61bf41e386110b8e17b429b854509ae024c373950c812753ac704404b807e0f1c37e86fb03a6352c6a986110096171a01fc0310c6a19ec01f8d4b1a76172c2fa84590126348c39b92ad0f2e1e6c3fe864d01ba349c06b8d3304de0a9206bcd3b077a073c10987ed1a6e1a6caa740939c3a012e2f68d570dce351a01fc04b007e17b4aa2803f0bda151429b84d70062116424681fb009619ec37c8cfb19de024c34f8e6e812700c424681fb0a8a14dc26b8cef097a543201fc04b007207ac125800103a600fc01c81eb046614fc1e381d30a6e1bf42a4836124ee172c018845904a61ffc91592ad1afe1b843fd404b807200c433d8635000e38a42e98459009607ac70e823307a635d2025c5ed1cf600c471484590ba60ef431a848d03f6001c29b85451cca135c25e83d1129a1e5c02587ed0bfe17ec3758ded1cfa3ccc706404b897a1be434d8cf08063000401880930096097471f80d71a9509762f194f11a7e10fc3f5825d1c89012e0498001009638fc243cf750002381471d84870c121b947244487800238142f181e90dfa1bec0e985c70a96178c0008e1f090e387446a845f1ad5152e2f180010422378482d8e1d1b1a03646b5404b812653c4025854b1c1a08446f694f1054a09bc06f8d968a9753c40498e7f049b1be4301404b812653c4714803103d2001c02589d51cf638a429b86f90a8a399426b84bd16ea2e5c73f83b9172a1cbc32284a31701012ea7880071c1a012c6f6804f1cca4cc43a48e7a809753c4706800703a60a948e3826f0bda365c73d804b26623992049c0010126093470f951b1c5d09360498031049a00042a585d729e638122ebc6fd0bad152e37e854b0baf035c9478d52849b024c000824d1c8a00b400080070dfa50b46f094c30a9638143718e490c1e19bc12c91c302f238ea2a5c00113aa550a126c093049a2754a8d83539d221b9c73642e1842a013c40d424d8126546c73686ed1c29024e018824d05c2024c2fa81e90cf20d4c2eb91f90bfa07a42e58001000e074c30e821d0c4e1fcc3fb867305f6152c71885ed238e54cc94c8dde8a97172c003802d0c0a152c3278e6f0bda50aa327c007005a152c229821d02f2437402587491afa54d46cf461d8e92385a2fec03103d20b84126809306a6175c8fc86e91c06370470445d78bea19e42e5800703a61fd43138def043a37748e385ed2aad0d4e69b86ed1a8d0936170809303d219e42e580070bfa1fd43f991f90ce609342eb8d3b0c0a0d4c69145d7a3f207a42e580070bae37446ef860506a6358a2ebc1e90cce47e430e85f50c6a172c003864f039e085402781f90586175a327cddf1b0e181403492cb1ac518762e5800706be0d5412c82791aa2377c302802d1ac654ec2a545d7a3f207a42e580070bae2754a3d8e331d320ef476b869d0fdd17f64ea81e9000e175c2fe86e71ce251346f48def1a8d17f66ab8e991bde51346fc45d78dc2193a170c09303d219e42e58001000e387c69f82e10bae47e43fa8def1bc25134aa045d7800e18146b58353849651c2170c02d0bea19e42e580071c0a087498287f50fee47e417d86050a9635ac22995351b1a012c0b990dc8127000406b8e3b01261bb470240938002024c3738e4684bb00e4333800706be0d5463782cf1bc2363413c825d17fd093629f854505c107a600081e9049a390a16ad29b1c8907a6a7881e9049a39da0f4c24d1cd21b9c3a48e8681af10d4648403f86a654ca018c0011c6e53c47298031000238dca788e53078e1bf42a483610a7e14dc0e985ed24ee275451040319cba1b9c727400185aa07ec0008677006200fc72981e91cba13f406b92c9056a557206bc2330cee0b54018803f1ca617340038e5701ae396c31a8679049635b422f83d3a3e6181206bc03105aa035c1258d6c81af00c416a803f1ca600041f486fd2526379410a8d4301ae036c6c841e98b9a001c37e85ed09fa387472b8d6d08be18143cd87fd03d208cc1298e5b2526379410a821307a507a62f681eb03d200e4703821d1a850f4e6a180931c0d00fe16a81fb0bc6))) (q (q (ReplayFast.packedGroup 6 0x1e5c34442d58046257c16a86770b72170c6c286ce85ab004c011895f04f61b04011895f0b7216c431582d5061218843d44309a8d619ac8b342d58046257c0e18890849f11149ff41eb838e070c41e40218646093a009c01b0042004c04485fb0612513c01184a8804316e400d802103d61a6c10241eb804236142dc85c303d61b3c3cb41eb8042361434485b90b861b6400985b103d6008c4af83c505aa042c3d481c311161d9428490cc8f53070c43642d585aa257a3cdd3ff078f491ca1042d585aa1a242dc85c30db2433482f908f0416236a1e2c5fb004616e42d883c7078a18ac2548181088d0b5628982d48f333c3406f8fbe8f2f0c9c0a182f88d3716e400d953126d900862fd848d0046257c3b7810b00420424244869b0aaa1e5c96688290f8606f445e857d28411e5e0de889a8edf008c33b895e8ecb0c3c43b402182160dfc2fd8013004225042bb8109017a11f4551871a8e6f1ccc28493da8e5f15f4602464f8aaa4f6c12e417f82fe13ea2fdc64f0bf51c5642c8023038e257a383d1dd282d1b8e22d8f6a8d83070c439469d8b72170c36885bfa2da45ec370915c891316fc244469b837a2332344c6c5122d13fe27f94908cef070c0de88688c9f16e42d883c7078a18ac220464d8d4243a231ac3230775187635b917c8c231a8c8df46078632188486844659bfe191441387b708c9181639881248c03031c38a45fd861e07cc83e45bf8d3e16fa2fac28b06460e8417945bf8d42240a222d2470b290fae2a0859e87a70f4c75080df1e490f4e07280db1d590f2e06d80df1d3d0f2675580e51e450c4e31987df0c023492011c023061316c42dc862a8097161c27a40238bf6008c1e383c50882012c4b28923094625ac1c9836d038a07044a5888510b237fc084882b11fe236c3c983128097008c2b486f907920f2c491887b037615342c488b6804717d4011801300960c242c483a526e2167c2b283ea8613012c18484450ad215ac2d183d30c0e006c01080cf12d6004c01080bb0bfa191445881af10fd1116010804b0b3e006c2d185f50612033c2bc848d0b7e16c422288150702190c33083bb04f60e344c6860523e219ac47746059192031c47944458612012c2fa84448bfb3ddc06d8fce888b16fc2d8865d0c0a437c8b286ed22ad0c2602585a3094617ea025c445078e0f14025856703524a9c220877880971c9c2fa84450b7e16c41e385c3078a197402584411286251c49a86450ef24a9c2b286b5127a1a7c86d91610dda454a025c7270b7e16c432e804b0612062c0c480530bfa181e46481af1121012e39385f50b7e16c432e804b0c0b25942fec94b0c8a25aa025ce69009639da2fac3c7078a17ec22381810be917ee22289388beb0f1c00d8013078a022422345f38512552a2f4c58709ed11ee1d2921887a716fc2d8847b07a5175e2c485d18ad6167a2e5c3ab234d16a62708f28888b004c00d83fd011a0f141e384450a960ff42dc85b10c51152e7e5840f084a106c87744fd88021034777448992ee1a8c4864445878a0f1c1fe85b90b62111483a86291e0d11162d885b907fa0f1c2448401088912262d885b907fa0f1477683c71dd210343148eee890f106477c4445883218a477c43d788fa094405e43d38ad219721a9c6ff0e510c86361800286130f241e585970b321532170c3251f190b762b187af28b90b5e1d581a685ab14244b742b785ba36f2152c5ab0b6a1982138c5cf0c4d09761bb86470aaa1c1a129c37f1add07ee9e5950a83d3179438492f2839f189430f8ab8806300c45ce861f16f100c6310862519b5001e2b48800800300c40038e4f000253349cb81e91c0e0adc72e86e70dba073a0f4c6e50dda073e72f86091ca5038626e8dae81bb06a42cf40479c361bb473f40078e9200042f78dd30002001c0ca8439007354b402340078002001c21c80392aae383201cc001000e10e401c80d78dd2274473740779ab6351c26d8d3e807300e473d400780024e5c088800720b201dc02380d7292a024400380dd043a26ec0bc952a81bb0004a6686170c1e001c69993e91aa6084c33c8b7a81af1be43b28e1a80ef00049cb811124fe0b5c04894cd0be6001ca7886070c12183403b8d371c0a38447048e151c3237741df86352462073c3d18e170ba21a243f7407786b60d54304860d05ea037403b80d716b226ec5a3830904f62da206ec53f0a8a13d46998d5b1a7e351c16384db190d035e3068609042237a43728dfc808f39ec70680398dd63992018c001008e00c401c83d7012739a4025c6ed1c2100fe2189320806300fc01c8001006210f402540598dca39f2025c3d71ced00fe01c800128360f5c6a780e71af100e601f848d00025334190941b091200e421e86071a46354c22e876e8073123429f85370b3a0004246848928361be4394804b007100fe039848d00025334190804700b219ec03b84490c2200fa03bc6070c123a5473686e51c290166000848d0912506c29f85370b3a00e2023c0010bde011c4dc404b8cfe39fa01fc67f0cf639e201cc6f90e52360422e8ce68063123419080018062123401c8073000253c401f844b265100fe01f800129e200e4018848d03f603840738d972a6a35d201fc1e9007200c424681fb000e1bf433f85cb007e377c10a8def05c21fcc12c8673009611746b48e1d2a6a) (ReplayFast.packedGroup 6 0x94e00982528d13004c94b467780263a3a1c1c013070518be0098a768c1b004c97345fb8026525a2e3c0132085099600982648b87004c91345b980264a022d8c013242513fe0098d6e85f7004c9f641558026055207fc01301fd0bde00986a885e3004c90542e580264a7216fc01324a50b2e00985c6804b004c01241f98bf2013c10b802b059607e416f831101050b7e2e7862f0e890b2e02785cf042e00ac3af876324520bec0f1831b010509c63948124839b2d8c0de8aaa82f312b4070c55b0ecd024e9c182f7040101be00084d909b613746ea95531b49011e023806f01c2024c06bc6fb0a7e15148eb949481274ca4023c06f01c20b2c02380d702f2024c0e68d471aae106480d8d3a839b109420e8e6f203638920bcce09084a34da06bcd33084a37a2049c00106b60d3434c82c105e20d540498d2f1a8e0a6420682711a7e1e1c1798d2b058a2d32049c00106b60d3434c82c105e210942088dc31c7600ac1728843039a1d5c3c3867305be36a2023c0470df21ca403780e100020b2c1788b7b0df22df402386fd069a14fc29b835b0b3a06a45b886450126197494f85e50582035c0bc42f1800213fc1788db689ff000410c82131b650bf69d484f6859701bc07082fd011e13fc17886fd0a9214fc1aa85370df20d6c2a282f30b6238246f48da9058a0b7c3af92292036389459e8233294e39a40178723034e1de416594f7033a018c9508d928b631bb429f83552036380c20c946289ff00046db86ed1b850bf6070952d00dd0bc610c820f1bb90b9670482991cdd07361ad835505ea38246f481cd1ce10b1e16382e5175219145d842e58c96191c62942c798aa2ecc3248c7084e3356c0008d2f1a6e0d541ad8d3305ea0736105943480df18c403741798a8a14dc26b86f91c2e53e47048e03083634da037c0011b8e0384706835506b609c46a5821700de37b40bc8785039a39f417a82c716b9073637d835506b61e1c30a82f30da105e60708e0d04e200046e38d4b042e2dca037c53f06aa01bca318d4b0f0a05e4aac8e2882f3073472984211cc901be706806f0f0e555473e406f80d607540008dc71a9600ac70682170df238fc028878502f2059c041874523f248a44218e7b203638a42ed806f26a505e63c28d4b05ca00046e38e0d069a0d6c80d82c11cf60a644ed81791cc90b960098d4b0a7e0d5427f80ef01ca35d401e8025012a3562138c09101c209c4031939485972be43238afa84e305ec7328e3f0002371c706834d0a7e0d541ad85451b5613dca3184dd006e10049a08e2905e637b480d82c5058239ec14c8c2e839b037c0728d971aea48b42d5882281c30934023406f83c612ec690404d982219ac68340478b62038473f804d008e14fc2a2806f28864aac0b8406f809a14fc2a284f5009a392c5b981cd1d3a09c47398daf1d3a0d541ad867700dd09c65b980e11cfe01347258047239e380436292390ebe48a4739840f0bf635720e6c0e11cfe1364a9e81718df6182436740e19ce616e402380011bb20384107821b1c023ccc6ae40e1809a392c739840d008e5134700953f0b5605c436982c305ca038497d4171809a392c0e68e971ce610340008dd90bee011c29f854509b213dc946903302e200ac6ae41cd809a392c73986fb0a7e15140e68e0123ae16e473941cd8b7200046ec820f081a170a0b8c0011bb21bf437c87a30f4e48a43fb81cd04e208cc33c865f1d1901be70082fd05962d82026ce73009a3a7429f835506b615140b88e3505e236bc27c84df00de380417e82cb190e106420d8e7f1e363572178c04d1d3a1b844228e7e82e301340b8860b05e116e63708e9c85e30bc474e4171809a3a740b882f18dc239fa0b8c6fd0df61784460921a809b14fc1aa878728c6013473f8e730c2a3f7437e86fb00c623046ae85e1083638d2026c615009a0fdc6ae404d8f0e36bc0238e7300023764015821b009a05c421280830e8619cca26947b1c020b0ca7e404785e2386c02394431d3a1b9473942f185e2011e0238e7285e31a240ea82f11c96471c70d80011bb216e46ae82170056177c2f08e9b1c6a210c3ad922b1b8239ca178c0130d12075437e86fb05e239fc306869b0b8d0bc61f486890df614fc1aa835b0a8a0bc48eb82f685e31a2417894b28d130b0c70d80011bb216e46ae821706aa0d6c70082f505e61e1c72592390d121d8a34dce1b000237642dc8d5d042e0d341ad85df0bc23b0c74d94fb05322d3a344c2fb1bce39ca33bc01303aa1bf437d840d080239fc71a860d0bc2171a2fdc0011bb2101c20684011cc239fc71a904f289636040178e8c8b7316e470085b11c3614fc1aa835b272a017402f8da31b5e0bcc0d593188b87183ca9f45b1800237642d88e1b042e082c6ae8e010b7300dc9a045b1800237642d88d5d043618c473f45b18302024222fc4af09ad08f60ed823c8047008c22f8f5708b23d3222fc45d08be43ca011d12d1ec6116c87e40138046004a24dc69f22e9004e4af81cb002512263df87b4878b1a7c2ad882c8613126c2228dd68027004c49141eb8a6e14fc2d0401b8d3e20b2009c01b0e2a042c0848aa300264dcc0118aa300260df42dc85b109121ca4894862b0d39006e011895f003607aa010c3a100410b56191923a840b15f46eb401b802609ec16a85b9003608143b786bf1b0a)) (q (ReplayFast.packedGroup 6 0xb7e00882de859700441654025802200921e5c1db1b050e0e1ce91a083cb15ac98641d7a34a31420eaccd903aa42441068f1083ab086c1078ed283a70e1435d40cfa0763b841069078819b0884a4040539d9241fc820820d1dcd013e2aa93db27a9007e32d881f2306500200cd3bd191100464b080110a56259a008c52b00a61cac029887f0a56014c00882330b8216cc0eb81d303120e1c57e865d04ae006409281cb024a24743228e8d1096475200cc5b30b82197400f836d0146075400c81d3019a0a5c084880b10a6191424c8e0f08ca41a484d8f1d041e00cc0f281c5009e107433a40cd803e15ac0668645037635cc45640cd8b66171435b9175038a2004085883c803f16cc2e2891d0c8a033408b801e819b16cc2e289250d6a126a008c0530a560a0406680cf079616ec47086470b66170432f85c51d1a004400fc61d11ed004600881d70032007c0848847070516ee2dd86470376175c44b45bb8b66170432f85c51d1a06ec0e285bb0d6e45d44009349103516ee00881d70032007c0848383075620fa1e5c0cf00a604940e5891e819f014c295872a819b21fc029c05306fa0dfc1db83b50a5617042d9865f0022007c05c81d503a6033443593d6819b233c3ff86471eed014e42680cd23aa14fc02980cf003e3c8444e8895116e0ee445240cd8b8a16cc2e080530b76062c06680cf109a0f2c1dc88451b410f2e0c58895116e2272029c0cf0a5617042d9827b0cbe19b40c583cb00a519b629585b30b8209ec32f884d03aa475433688d710ca21ae32388e290cb22f46f8820b1c2119b629585b30b8209ec32f83b9114a3a3432388ce819f2194426819b0032007c06781d503ae19b2432c19b109a17042dd85b30b8a033447585c10b7619bc06381af10ca47540c4886f1b3521963358d9c909b17142dd83a3074221ac1d98865109922962dd85b303aa3804452820f0c5639fa45bc5c10b7607540e9866f0cd622dc8ea8e131be6082c6e648b7916e38541058df491ab0c548e247f98dae1fe2469c5730e350bb617682e706c51d6603692048bb316f4330402b8bb200ac6f38299042e1d62468d2a7019d18f604c846f0c79204e2aa86a110261cca466c4a328f923262b78848918b0e2c8a448498bbe177438947a5864e1b4a3a7c02d0f4913f6016841b2445003e007800b02c1115620784fc87a3104c1e84305860a115238ac53b0e9d07660ec8714826700dc099469d90921a7216ac3a105a9117e2b2845e87ab17741ea44c78ae64e020f2c5db03c911d623a84c68cab195472a48c3800236ca45ec0011b9522e60008dba916f00046e748b38002370a458c0011ba922960008dd885930e54164489f8c2e489244dc34f236922461c09334851b0d64146488f86de54923a7c5470e9d223617f8c628d2f0a4c34b4885852204f497648818df2547a43dc12705124822435c5c10b764aa2432c5c10b7619bc2d981d50b8a074c368862b10ca1b14836909f041e45ba432c8e70cd645a2426c8d111a619ac36893c090972134447452b8a56212c48f484d925a12841d5884c8a5714ac0e5895a90bf0c04144952e909714ac435885f109221941d1838d0aee0e042d985c5037a071c44e88c5107e15f433584a1021604248f88643109521961d9812490bf21ac295888d10d6070c0de8864909b23a4397892c90971aec38d452b9136220442488850a560eb4423c3ab109914ae442889b0a56071442f452b910222444a085c5071616ec42483a90da2226c442884b0b8219bc1d6889f108e21ec33590e30a5651d4196489f838a226a448c89b075a2134442c89b075a22044248891110a0eac9b98280910b226c44283ad050522164408849074e226c44081090216227c44281bb1171227e0dd889e910b226c4408109110a0e2c44885690e36190c4a080a30d4606eca0a9373112d226e44d8727123d226e4408dad1122226c42488a50756548a452c84d1137220442483a3180609fa448c5b30b8a04244f24881912222cc0d78880912321fc435c18b0df221aa447c88f114a072c461488f837a06ec495486f90de19ac447487f90fe247a445c569254d212e18e830b1095221618a830b11e921fe0e08880892312443bc43eb8a720faa43dc6c5109521de35e8565276121ce8c48c4290db191c662481b8d42227a400c81b0d422002435c3a50702475211fc82710561db43c9823f067e0eba429c91d038a214a434c56719bd218e09392088797191c44b43c987960f222cdc4a30b35216625185a28cdb19b413c484983121be41c591d4908b22cc06388ea907b212435088629037242c351897490031a7c48047ff919e029443547fd8ffa431c36e90da8ffb1b7c37291528ff7129c254843909151fde2508a068feb281c24a89f68fdf13f477447ed802a002c05d439782620c1c363839723591fae14594028f53118c29684c084e70eac942422d845a09ca3d1cafd05011e5e1d587228f0f1a8c4164785a7aa476ca10476f86fe1d948b944ffa31e515c27f47678d46130a3b2d4370d8236e23a2d45509ad1c8e2c492850026069a38ac6090d260b2a36cc087010a0092360c095007a004a354d18f068e066234ec589071645cc9f99285034e025400943f580d20fd234dceaf256118e62c390468907010424183e70bd61c6a263c63901321142009c013098d) (q (ReplayFast.packedGroup 6 0x1ec4285850f10a11ec61df884b116913a62b08185035a0efc4a288cb0a16212c32d44278ac20614a1b812709d2158c2c484268f231e440d683c30782160432d84e90e6a142c0938831286e1eae64488aa8f2309dc0db81ad123624a4285865a89d30f0c1e085810f9613a232dc3c3077e0f042c0881a89cb1604272456184ee2562244c72708e1118e23184890981109e43a896884ef161c0d683bd077e196c3c8856b0b3a1234445861d10ea1de42b0895512a222bc0c385850c3e09dc4a78117021623ec42a831b0d42146c37b84270f171e2c40b4561a322028c30e848d077a0f0c1e089690abe118c3d887ab0ac2231a3d5c3c1077a157c23187b70f6a1eac0d6877907860efc23287d70c3e109c2c28846911706dc49048878a2a238243ac5690e4e167a32dc65b0f2322540db8921116a361444181bf10ad196e2c38963036e196c49085670b3a167c30e80dd15fa06dc1de88a711321c9c8c888cb08f211f4423864721f9196e2c385670b3e16740db85851242061c0c481ad008e159c2c38727232211bc2a684af12d209dc4ab44e587860efc27241b7836e070444141b7836e252432d888715fa1e4408488748f2314541de839311ca23f41b483150d460ebc3c884c4910f21d4085895690eb071442b40dd8ace03742ce48718b0e4c9a3d6c0470a9910a63d6842890d7142c415485b8a16146c42e483b89ee1e2630a922c8cbf1d4405680b30cbd06de0db89628d4b0ef41e193d50d4a49ea32dc1ad126d10a61de83bf00fa10a22b0c1870b0a1f52248d3a3098106de42d84910ac215640db883a8923216c0c385850f1225a41de83c307821f543d8849108c6028c4a0865a8923216c0cd81ad09211e261e183c10f11219601d80630115218632186991189216e0e08883116a114c0d684a52485211e28d85151082042c45d465b8362220a16ed30d25e2168a0d6c96311b206b4251848d05ba0ef41e089490382196c44189690d3a25041d483ab0146244c4768ba710621ecc2318559038a20ee44e88568f5f00443a8465b86da157c3d741ad835a22d40d6865b10b6222c4659243112520ae1e183bf0d864f8c2c0948a8f5f0ef41e084990c8a1ebc6ff465b8cb6159495388d88cb7211c16e836d035a216c43088652486221c41d865b234e4f2c41583ab10ea1e4c438830b24e121960f2886690c30b740d68865248622fc43088ba90cb222444388618a0a219242dc1c105b9211e0e282dc89cb20fc3e484e485bb216c423892110c20b740d688cb0b1222b216ec84710b6248443081ad12aa25fc24c82dc90c3235c0c2837911b2162446d88ad116e1604430886b129121864bc88e11b0a145c43048e18ac60ef41e193c30d3e49ea46dc8d90b121af4456894f10d625ca46cc1ad1169235e0d688b5119f1874441486b877a0f0424c886a917b16242b585a0908f24840d68846914b1f1c3dd485b835a123425182dd1242211e45a852f8e4e15a46b942dd92420ef41e089691292258c45a86450c3a0b7444144e987860efc36184e8835b211c0d689630a5e06d442b452f8b0a15a40dd892114f61c9c29789130b3e23b42c3866b230a2562423c585035a031c4b188ed036a215c29781bb124114be1c08a7b0e4e001c1d183bb12261a6417f94bf11b111861e183bf0d9213a20d6c9690b0a14bc42d81ad0ad60eb4230884712b111862c3930d115a123423041ad835a220a423c3bf0a1e212c423485b8a5e06dc4904847830e0f0c1e085830a1e1cd43e488468b37159c2cd452f92d206ec2978187117a159c25188ad261a15e44528191119e216c44e8277877a0f0c1e0855b0d3e09da42dc85d0a0a216a467cafd115a14f4251811707b239ac7688876914b061c1e183c11106158c3ea8735103e20c445291aa917b161423089490932258a230c949030e0ef41e183c10abe1f543d8846108c61914051892f232222523c4c55f0c8a1e2245bc3c30782156c3ea9488915b159c90648a58dba359244ec89d12ad14be2978968913f0b14842452f8a5e215a44ec10b1105225e2a6844f01fd14be297810b112b06bc441452f830e14bc4ab487f8c8a5172437c18712da14be2c2852e90d7191416e4865877a0f0c34f855b24f6196a425c84b1079206e39a881a8a5f156c29748538b060f0c1df884d8d86138c425d19510663222297c3bd07860f0434f93b70a5d211e1e183bf0256139240dc7c9103521162c593de8a430dec94544c5898a1484264474f982a031c59043958bb6106c3a7425f872a097a41fc3c107861cd241ec5210a3e206e36184e290171a0c8db919890030c2c188830713b11ffe01e950702391fa62c485c1034d1e5e2aa93c727fd1dbe1c58d708ed73c7c871821121391d9688d84e120191c8e11580a08db31b6476d820d20691b6610582111d811b06813821720e51ade02283e48d6b009408d8121015a265a344c04329cd19de1c381988ceb0d3c8ec401180221b02336c0110db1197e00887968cbb0044391462f80221d9227fc01109fd1876008876e8027004400942538022094a306c0110d1117ee00886768b8f00443b545c5802218ba2e1c0110c19170600885fa8b7700442e34265802209922dcc011113d16ce00885c28a5700442dc41558022055207fc01101fd0bde00882f685e3004417842fb80220bea24dc0110fd1) (ReplayFast.packedGroup 6 0x70465984bb01022a4c40b810907264f2c08585e70ab633f22f3c845238a179c1858c2e87970c641e544bb84e2070c549879b075a070c0de84bb01021e2c41f48458d421a7c630478b81021e6c1d684bb10a60e8c13d84a728321e44964878b005120fe5158ab502162c9434f8555165e09ec250862110da2b123cdcd05039632ca25dccb31a0a070c54981bd0102042c42d84bb15ae2b14592837704424f1441f8827230204243b680a315ce08e40ed8ab48977216c04084bb2302041c08480af01f616ec05a934d00ba215c193818289770dfc08584bb235221148f144bb89762f1c24b879a89770ddc25d864b14d630646ed8bf6897733ac25d8c8e8f372f5c5db857d0f35219e05a918090bb125c322872e90b72bf43c884a70e520354026914490af31643cb8c9490ab127c9b34853a302041c05780fb0b7610aa428c6c5176d213e9cb848a8f9f1f3c58e484d8d8a5402423c6c5191d21162988f809083210405480a7149121065e380a5151120fe56b8b1314d62b1241ec4a1271d20ae3228647178d02060408a0290371bec91e481783762c723e5c49f199102060e287ca8013020400447d5818a049c99547cb94061f2c3ea47e98c8a516a3eac1bf15251a063358645093246343408339066a464a3e5c7cb0fa91f5e21c84d68fab06d458e47cf818e30423e5c7c90c3a32ca3e4cd05038e280a3d8c52b29551eae8c087d9020602bc2e0842a8f23128424b8cf48f172f3c5c481db18b11e0e2508d068d531b1457a46a5851652da32dc69f1989179e35088d48b8b0a2c6af4561a88e0804035934c8abb18841518319287d140ea55802489ff008492d82d489d30eac13981a7027614aa272d173007a0ea43f4809525091306008894089774f148ee93fe8923462444743dd81f625049f9842b015e16ea0c2c3dd23dd020604081c3030911861c085c4885308ac2e041c98d8a477a040c081039225721dfc3a50b160efc23d41ab8b1605540d541c98392220a1e1c60907830d0431543bd810a250405ac0af016a00921a0c5df0bba23120e4c1c9068214244ac43418682042c0e485130682072c4938d85037a22ea1a0c1c90a32215a08ac58b095e040c08a83411bd6055401283f110890d062c584af0ae206240d2918f0d5205541aa91ca856708841c141c98682220c0c281c912b2071c42b81bd0566361408581cb124e10a408488f88567042c45d8429021222820e4c34112b20acc0c28883039225a421381bd038e21020e4c2b3030a24840e48856856711840c28883068225642be810b07820acc6c2892085670ef41e188bb0aa2130434387e3056616521e0c10b0afa061c1e0895688c3072c0c244278b1611ec1d28941077f00440d3426784ce505a1a0c883084e0efc4b484610aaa0d02230c08112fa020408489070852042c4b8442b875614ac0d144298ab61a921dfc3bf084d0f061de83c30782154424843bf821604241df83411056214c2a88399073a10a21dfc081077a0efc4b889070d4610ac41e88a5098910a648a88bb04ca23c2213c857038e06121c6c6c30f610ace25088c684ef0dfc1d284fe836f01146a683e70bce23120d6c5c11a6106164ae808181020ef41e1856104ee06142ae81b70f760acc25d8581107e1f244458081035a22aca1b812709ca1184283891127962142159c1ad03361de413b8561010215740c285030cb509de44182b30ac2160413b8427111602040d683bd0786187427488ab0a060e34260884108521f02274c2b30ac202040d683bd0786061c0db87bb0982140c49b44bb8a061302159c0810ab6156413b8427111606b41de89691292220c0038bbd203643e213bc88b010209dc0d68727097613a4159893e89d312ec4458727010206b4274887d1126140c2ad834089d302042ae842a8977222c30e878309d2020425d8277035a24fc45f851510dd1e0e04084e90ab610aa274c88b0e4e09dc0d687cb12f5109e445808104ee06b4274855d0ab6109c393889312f618743e544e9884e222c3938081097609dc0d68783127e25ec28a888710de13a23c1c081085714141a0c65b068220aa213c48d0b450e364458081077a0f0c1df837f225213043dd87c7036e138c0c386c911450ace444888712f506de1e183c10b021f52040c277035a0ef40db87ab071a24fc4b6810b022e217442d890506360acc4bd86a111ba0ef41df80810c4a10ac3c586f68567464439388150566440a1c6c1b70f560e342138783035a1f3c49d879111751f3e0d6810b022e1f3c3bc850b07860efc361886b09c60e7c3e388411142203c18d94448f9f46440d683bd0f961c9c40a82b32206142c3bc47cb928a1e4446547ab871a109c13b81ad10fa22244338791873e21aa1c6c427119e06de2138277036e06b41e183bf1236249c49488790a16160436184e30f8e203c3c888a7022e23e43d5838d07321a74487893127961a8442787b186361bca3d5c1b704ee24a40d6886b12351e4613b81b7125216041e183bf035a246c285884c8f0709dc2c0858509d3222430e88be884f06dc49081ad0ac2109c3c8878309d11e462c0818507860f042b1865b0e6a142c41887aa8f07109c2b086c30b0206140d683c3077e1c9c00387910d321ec453d87790a16138c3e787c70f06203c3da8973118e24643ed839712111ed630f86ee8f63)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xeac112918f034e032426081550166044c33b80430a6e095c1b18beb04911c6629380e084c30204130858b084e0e940d3814f08f636142c787b90f2a1c623dcc3a528ae0e1c068800d0d691e562c583a5034e053ca2b818b02260b9498d880d0a6e068238cc72926e119661028a068c0f02b405085350ced09860e5826125bd11d6034802484c302040e5810908ea474c99d80c50216162c2c7826088eb4cec303426195fa1cc423a86b90cb21c6498082608e332fcc63f8c750d02320232ccc35187a30fc3408be88c0f04241954475831615dc4a08ee31b5a11d432c93c8810302041d591a70b1e09ec38c43dd8d8a4acc9ff425f838609560e58a72810302044c591d3018a28d499d81cb038629a452886c527fe0c3c41988350efe1dc45dc834304bd020699d858b1b0a0e940d381270386071c3dc898713121b1404093fe83731e6c01387271a0a03c40e18a9281e3009c12a8dad0f3615dc5bb81b90216042407883dd0c0e1e4641593228c0f009c12a8c0287bb042c1c091290c0e049212ac1b9004e1e6c07d8577101a042408580f103121be4393883d064e213412a80b5065f051ca018a1505261b3c25c92170f22231212ac0270f360e0407881b9021615dc084880d0e4e0cbc41e83a1064e4fcc12a80fb0146062437c910d07ba025c04c881b097215342bc87951a3631a45cc8bdf1a2233cc18c81db0d46192481c870920791e560de8795165e2ad45628ea515ce2c94589859506321a8c32492d50fc52136197827e907b009c3cd87270372042408580f10c0e346c6348b99165a327c68883070c42161454547c9a21a025c347c3630bb3355412488c50b5e1762303c57d037a2cbc9608b250c0312841e3432f804e1e6c39381b901f64fcc2bb880d0212042c07881890df202b4012832f07420c9c13d814726e6094499e824b242e4154347866f11821b3c1a082f900ce018430381bd184218045cc4607965e2ad456b8ae70cd6181a197c0270f3606e4393810901e209ec1978c6918422e645968c9f0b0a54da197c57d037a2ad457a8ad72a6e2b9a0dcc0270aee1e6c4068381107a1f245bb8dad0bca50a4a49832f04fe06e4092882b0aee062437c876f221a198404b8637213106e607881b8907b009c60187c9804e1e6c07887270372283c0da8b2c8f2311d42c64783802e002c09043dd907a1e4468d40f1804e15dc3cd861d101a4fcc3c187c9021603ec07883dd08ca099421594c5094e06dc369817d02f647bc318913a81e303c413f4255999e095446240f18f36009c37c8577074a4fcc3e480fb021604244068189015a300c2dd80f1269a0ee49b9933d00ce485c8bb868f2585211e5058d04902f3eec06f8f088f931e6c30e87c881e3009407780f11d4e089444047838f0634123cdc79b102e32ca422ceb91ef91e6e42380270f3621143e58280908b2114423ccb303822a4a422c0270f362bf44a080ad196607149b98c030b12062c2b486f90e12280c82a80fb08a249742a6810b097120ae5de85a29017128c1ec84429013145435186f68f970eac34e400980121d8a3cac5510aa633aa3c5c0b300491bc631091e529ea1bc207bc69101ee12e23bec6590ca60b2a39ec6c518f51c0e3628ca08cd306f40e18a2a8bcf1b145b0424f8afa093a25dd25f0d265292232c3ab044a041c07d842b0a5616eca32918e83230ee4835408183e60c3c9fb8832804f34240138703109a02040c881110f1606bc5628ab504762b9a0c9c5670b2e128c3d64191832620a439e81908393017c0b241938efa4f0c689419186f2158c0c981af1011009e68380810976179c0e485891b7203243ca80ff097607242f380810b12009c45687cb0e0650dc8b1827b074636e4064879504d618c42c488ad008e159ca1b85bb027636e406293cb031635cc06e88d1076e0d8c0868845052a46ac34a8825104e153439c874b08d6152c07680a517ae21444054027810212ec2f38703039250dc6dc80c90b76009c9e583a30322059c0fd884d017e198c68381911082031412c8379105651747bb8003104e0ee413a826f108e1d2c7a08f711e6a383c24c846501da19a420e91c2909b179c13d81c98e0607243bb4809814a2b123bbc1af1639072625d87770e0616240e48d07115a01343e58809179d202e28a87b48efb4f0c1ba8bd68393020425d85e70eee16244568047286e049c9e58db9074a1c0c1be8853109a21148d5881f0efa202c6118ca118d60e740e4484da79616240c585671e42027404d95170a99202e42291ab103e209c8c1877d0e76202c5fb8bef109a4782405c66b10162e9c8e6849f190d214e2c485671b7204441be83a503163c8404e809b051a0d8a405cb9116c24f0c8ee8ba68eef1c0c405878b0eee12640d78b129017179c25d8081074a36e49e581fb1016308c65086c5288e2e6c18781f3213e20fe1dc907c90171c0c1bc804d256e338a3c5c1af165d1dde1bc81af15ae4aec589470381021e2c549810b02122bf4422870318d6344c5f08b9b06e6334c9e24703908a2f3c1bb86470e0620943bb8c5905462e223c5c5e70f16202c5448a9f04f6292451d837723cd202e2f3878b0102042413d8c59179e341c11d8b888f9f19ac405478b8976179c3c58a930102042c08486b90212042c42280d30f9e03540268fd08f17187454945e79966) (ReplayFast.packedGroup 6 0x6a060c9f70a5e1c9c40a80c1040e49442f2827b1232034c06a8fd501b609447bd45e5840e001c35388150e4e0a9405f891b0d9e4df47be42078e4e300c8c88007102a1794393856907021be488682a526ae025c103827e855326ac0d78992818314bc31b92510e4e001c40a83810df20aa413d80d50f5e0e842f28643048e198406088e1056119864c181af13390aa600388150bca1c9c1c082a50cc222442de86cf0f260e8c1dd82a9269e2a044df46378e4e300c8c88189000e20542f287270ad20e0437c910d054a198444880970c6e148410387af140d16862b487270b411c1e3838dfe8f5f1b4c48c892522f11e4e06a8a0712324df48bc4707903e460c4d48c8914050cde5048a031352157c1cf8c89066e20c44e686871255130e1cf8336867312b426143378e0e4f8a11fc9e7140a08fc503892906720cdc1d589d2867324a41c882d1066e0ea44f143378b124a140d387af12590b461858ba710721e4c41a877110661dfc362927106720cdca4087d505a124be64486c30a1620cc39c87b4847f28144948a0713ce27dc49789cb06da37fc413873b0eda191424c86850152521411f8219137d24be50489e705021f2c496c1c1132124ae34f91be9253279c0dd89a8924f15643c341558b160552402c55f0c8a1a0406d8804859320d43b888330efe0b22492c9e30d92280a491c34b04564432490c81504a24642103c18907460eeca628f81040e09e2378c833106a1ce439d86f0923f43d4895841b1dfd1fbe810854b0fdd2476225860b0885246e05480a71309246633589d2922f1b1c40949158146244e323825d260608f2358c56f0d62532a38ec6c30e3918d61bd8634922308ac48244298852390214dc3430535243e9ce88c4921b460ca0e490392061f9a484d3f325a123fe48488fe9217070c4c74909892e4b6c0e389090b1e129c0408a07039602a40e1864913ce26442138663077e3d62484c0811395241e564864b166924161d3928a92071cec8f24901892a19248f248ff838e27da47ec1bd038e269a47dc58f257d23e60e389d291ef06f44cf48f58386266a38ec57d088a1c72479c649277d23c60548a1a8c7f18fc22848cd8c8a19245654865814e02a4523463f8c7e0d8a1eec39907b91fa62af87e890a30aec42845218742148238ac3d9119911a6218886486d3151438a423f86d208fa133c57d282e099c234881f0dca533a0aac155034d23be1b4927084cf0db413348ed82aa0692475c66b196d23a66d8914c91cf0e8431a48e5917e1202467c8cf09f5238e46d862a91c30e8440d48d183fe234246ec6a31655236e1f7860909f52366298933291af14cc29884f691ab16bc8f548d18d9a0be2467c4b50da1232e01b88bf0115231e30a879e9183089c05048bf80be018c9ef4895896a225245dc497189922de99493a905f12256365869689f313ec25a882086e30d8c44a837109f122d66a68446913b00a436cc6d91db2083483846d9842e3b32360c89d0db21b02457c03b257122ae01488ab0432082c84448aba176083c83848a78b564dda452c5471129228e0c69220914315542a989fe913b1b64767489980be120244ac54518fa0d8a303c2270c0d224e000837d048644fa426c42508323baa359c6b31099222e25784f500da4c9a397c4a10e5d22262a88a908bf715cc2fd4887892e2a1a41dc1450b1620ec9854883893a1284666487da67629a243cc065241d21b60638c0e827f052409f886c8ca7194c74588c4900302742284315862a200443c431590020c520a8c15902a2009218ec3f1088d0c5618e831513ad21e64f0831b185121be9808c3f0d3e30e2436c78b128121ae14a85b726d92186299939e90b716ac30483e7088d213e9f0884e90af539c9cb844689871a7c26148538942125c673485180024fea415c0ad105521361ef9404907b19ac673482b8166055233bc1490ced1e2e056878a905314642898a008f7311442de85b50da11e163988dac85cb0d44a2b82e4829f162c1d5918f034e053c2954601892e32a21e3c5510aa62c42164c6c5059102062c78081078e0b3413d83c70102070c0de8a1d145e1284102866b106a1cec341862114310f1e04083c70c0209ec5d243538b1e0d4a300c3c704f606f40e5810b15fa02045848b0315fe128428986011616250408480a315be1a8c2a8858f0afa1cc4a108ee30fc6190ca1e4677827e0092300c4950aa61a7c322926f104a20a43df87c30b2a149c6f144c9a7fe1b1418393ba878f2bf4040858f038e06f41e38117021226844d389ab092e2fc495f84c91366250405187b910c21cba264c58f10ba4afa1e3c1bd038e02044d481bd0cee2bf4040810b020e1e144a080ad078e2b445888b170afa180410243c7821606f424b83c716522b543358205106a1cec341862115650f1e24b81bd16421324566857d078e0812264c553092e03ec0de882b0a261a8c2be94210fc21f8c8c1868727fe132456783cf064e1e543bc482b9282028c28986a30f73154c2be8805040a334441b478595fa042c5d781bd01021e1456d8b191656144c24b857d0b2a1f848c1820516691e1608581bd15fa02043c28ae1162215f4289804f09422c5a3c2c081037a042c24b857d16361e145714795804a19b46004677810209860de81cb160102060c5858b267602041c38afd04c2)) (q (ReplayFast.packedGroup 6 0xd4e4a38a5284830a24181920882270d4c2ab85510aa618d412081130a96045c0e381bd1355152e1a985570aa2154c31a82410226493a120c1c7131e045c4fc41138c6a0d4c2ab8113022e06ae0e38990822718d41a985910cc24b84281829712da0404089842b048206ac9fc80f10196152a330c5510aae071c4c9463582220d4c08483308a3300d46234429864a1a921a9c2850a3225841a9837b129203c414b896d022e163c2148729130a25ca214c11706f6252450580f1052e25b4a5a86f927e60404215852b0852152e36986c30f3114661a9829712da25840c583a306f6163c414851905160c8c4c286350cc21be42a58911120a25bc2e0826b12ea00f48c7870b0a7a1fd424594d126711fd62c781c70fea242c253891b1ead14660e3896703861462414c29706a625b44b0933b029e071c41489678fee093c0e1898892c34b6c1a9c37b065225844b3835328d1259e08481bd12cd2586084832906f60a5c4b083a50b66469ca3481b90d4a14244c3c987193220f41274987838612841278a6c92c306f44b481bd12c204440e18a2892c309fc37c8329037a5044289837b12fe070c25089609307260ca10498587461ca431a49038c921254481859493074e9c342494d907a253454b48f191e2289455f46178dae185c9b6497f851651b4488833692fb47fc9344911831e24424bdc0c901960cda4bcc2bd20491fbe8c7822b2589199636b93e70c2f185c27d45fb8b5616b42fd454b8a1206e2281c6650b85121e13781fd0a05115681087ef0a961154243497789522362205c40b222d25d61ab834b299125ce26c86d30d86282c8af4971a0021384887496f85160dec90f85f4919f233c27b4829823220a20d5c3ab0202044c29594ab035525b62d992da92d715ec25084452379239e1bd88e69007460c4014969838628c24b3c1c3144d25962898b2892c719ac5904961849e287a4afc5b3037a2b4a47cc8f90386287247cc1b314a51866192814b0d9a0be430c84fa8127024c2fa45b38b6623e45f681c30212294a47cc5b311f12576284824e92a716dca6e49518cd60aca2d9c5b304fe25444a9839d0afa1b0c390883503861cec5328a33094251024a9c081038629824a8c95304fe072c2d98081186e256c07d80f115fa042c08380d50b1e129c4ae89410f1601a403380ad035a13040db8c0312a2317433590f7200a3c0c84591130772092c20290bf113a4d2a4aecafd021622ec62f8c4d0676315a4adc1070c0e16ec9a6464f8af6290c5328a670a12128432749598d2a0a524abc39d0789255634f8a5e92a716cc0e389dc8f074b443c18ea692a3128462e41ad835a50cc9a6494d948e193c54c494b8c461a0a444c30f27dd20f60e188188f87070c548473d8d861cf22d9c5b30396070c41e8109074a51246c281b90222507441b87c30af6142440c88890b2920f60848a728b67070c0e581c725be252c2d9857d13321cbc10284a10c8620dca6087c32842264a2d9c58f022e109c50580f10fee03542d984a7225e20f42a9894c8b67045c2d9824113c628042a8824e929f0c449fe494ba5be0dec0e3894b11fe25144c8494b929626424a6c57d283a20dc3e187f50b29252e08b8027073a28041e28a089293251447f4241874a0c8c6188240928f081454b49458aea0efc0cc494395fa09fa38ec5090e3924fe57e8bac90071f844018595239a28da28cc5190a1226522e2c3a90b891c0e3618702927b15ec501493b952614045484939844e4c4249bc4a1182920662508a968663155c444429d85120dbc3c783310eea0a723c6c39710325462198c78d0f1e0cc48c494a8926b04f4a7f421b84363b1c8318215205910562098414843724d4107821b1da924d684a820d1e29213642689350432082c8484935a0c2084c815484da19e40e410790768827104c426891e8827104c20f84211ddd24ce77f8e67081a3bd220ac4151df91ede56387b715d124c607792869257024c17947d582ce1f52492c00b0235246615c818280d701ac0c14809a80e2022476c58b11d922461529358908f0c8c1458ec30c564d0c30482d4904b0e7c49347e98cd6304a3eac50f108d1ede0ed8ab68b8b0c942e245fb8cae17ea3a9c38b0aee507a273c4e70ea62d2a3d7c6c3277650723c9d21726891c1e3ba878f11dd0b2633582c9174d19863849486893704dc24d90a6866f03f40868024847f04240858ee3264636b200dca05047e27dc00d83370c6e187499d8a09140e19144c8945d014e207c41389e307321b148c187b70e4214a43f44337866e179231bc58710e90cde4fb801b0c6e509c98781170e4e12345048a070c8a277419b95048c6f006c31b872725fe281c5008a090ab21a7c3228701066f209c39d83368c6f161c2e845e5932206bc4d4401b803627da060c39f0789006e50380c100362824322899110fe209c39d8499066f47944df401b8182006c50481170c3a1c1c1b989dc85531a841b98018840f16043618b0d2819006e060801b004e0aa41039437024e16043618a09132221fc40f87c7281a2802154ca0d1332494450b8581095a141434f86c3235650dc40f81272361081e15485590a0a1b0c10386450d3e1c0441287390dde18843304207936606bc4cd401b8c3a0304013801b1412081c13d8336840f20144e9401b9362283450b839f0ab2) (ReplayFast.packedGroup 6 0x1e5407884ad0c221b0c41687bb0f821f14343833f23061f1c3b6873f102208e429184e307961bbc0ee87a086871a8ca1087e323d21dd41e58ab8849f06f42508113005609840e782550ea60c244a080a30aa2144c35188130aba03c42be824f08ce03ec5558aaf064e052c1de818284b708e4321834304b62312184cc5d094206f428980fb12824fcc2a8857d049e508456e87e10fce0c9c8c1873b052a2aa424a80b5077a121c50a83c3188d073e0158779037a044c0e7849d00562b8c28882a31576013e38c804e839f06f413082550226127428885510056162c2be85950aa214444a080a306a60a8c55786a30fca1ce407d8941093a02d412781cf15722aac3778309064e1afc50a8aa68b172504051835301f61274288855115d62b8430f857d0612093c05a89830b2a257c56e86430fca07f41938147118a1ce417c86990d7e1ed22bfc72922b909560e181bd04a915b60ed83192081155e0de89688a5b06f4a08449595d62aa44808ae0861315f4184877888cf154c3248495120616543f187b30d0e119c2968767156514a618c81db0c4240f492690d28a4f0c1c2f9426180560982263c1bd1601123e0de8afe85471a8c18c862510120a8a1e7c6a3060e1e321b3c553079e2b7c5828b09160612541b3942088c706f458143dd837a2c2a1e7c57b0afe2c1214dc29b04710d4e2a9848f079e14441a987e30b2a14a4293846286a71ecc34387a8866312e42c6429995da076c55d42678056099a14acaeb040a257a061c18f0185099e0898ae284bf00ac56042558056289a118c123031a4c7a0d1c14329b5030e2b688968057099c01580c30346042c6c280bf004e06e4420838122521b4c0e188448347099c085825e818700ac13380c31b0a009c0dc827f052a0e040be94688187099c01581130b1e1e6c8e980c3019612bc2c5814509ee20ec03480d1293a113c04a8ed12a25030e257858b028a13dc1d580c300d21bca065c4af0b16051427b93270c2a062c37c9233089a0b7ca4e940510760cf4a41834711a500ae133810b038600ac429858f094e02fc54b8a4704aa044c543864901523d647af86630e120ee47ad8f3b14ba0a641a9402b84ce042c0e1827f0056099c53680cb23c500ae0e1827f022600ac0d18267052a00ac11884d90586163c39486d302fa0f7418186c721d508c6089864e83471a943cc402b84fe044c01586990346099c118829581964d32118c113058600ac34c81a30702099c2ab800d028203fa0d1c7990d9235841838509277500ae37c84d905861b4c133856d0316044c0d185b300561f0c1d28381269a1b240d3871b2a2a14ec328823106c60a542db905109ae0f6423b888303df401c89984dd222900ae37c82c309b21b4c2b6818b024e0cc41d28381098e1c6c08781ef0b761b24015853b29d245048c7402b8ada05ec0be84d707b211dc44191631e0a44cc0149147218600ac88a41a387561a3c0d180cb81961bce06480fe8d1f0eac37c82c30316049c0a0813b06620e04087852b0b7608ac330c36310d6439213ec27d231d0cc619887988aaf0eac0c5813b0b7614ac8bb87ee87bb19845204331860e0a241ee43018f1e507209cc3030271099e19885570de616cc38383010afa099c6c280f1175e1d1c39b8d0284cf155c38383010d1e1d1c5e68ce11a06099c658468f8aae1bcc60743018e0e0cc40c581130df24fcc4a0876f071602f48f1809706020e9434743018662155c37987070ede478c2d9894101460c02383c6f30b66155c1988707181e340c1ce87971886324c40f933b23064f8c078478f90e620c2383c331020e1bcc2ab8941015e16ec3834301979a32c4607830119251c1e2be81cb179a32c46078221269a3404062919e8de7155c19881130b961ec42be80f10de62ebc62b87070e6e1d1e24b8ce08e0f155c19881131a061bce3d8878e8aaf0cc441e86f30b66155c38380f11b0a217a383c5b30e0e125c3a38c068e0f14042be85510b2a013c3f0890d182d155e198883d0ede474c078850123c61bcc2d98839092e301c2ab8c8a8de720f419885cb01e2140447788bb0de6125c6748b7f0d861c1a379c5010afa15442ca804f0fca1ce43618b8f0d460c6437948bb8a0215f42a88113117616543f087e3230646249f18335278a317a477c331107a044c3c7485f8226163c35c872d0a261a8c8ae483d86621ec441e80f11b0a0a0241ec7b10b66154441c8829126d20e628088138afa154440947b1820e20e409d87b10b7520e607d842a90270d9c2ca478f8756062c37c857704ca0e2c886822b0d1d1d1e1ce8ce929c64f52383c31910250d9e3a38610860308841b383010e0e23bc42f878f0d3247a448746618a121982414c39d0f0d1f0e9c58a7286a74b2401443318662070c1a9470b89422a921a9c7c306a6361449d870a8feb5454091470b86a6361438581b9004e2a7c1c084a12252093c537470b86a615ec4c3883d0b2a1f9c39d894d022609fc1938381235214c40a191e31b0a52dc137829305f21b3c90b871b0c862a5c8f28a388d4b1e5c38543538d4a1e6c2e583528f33072c52d470b839629e2352c5010afa20f42ca87e123061b0c8d98a728cc30c1c48b46359bae20d43b880cd179916466eb8d0e8aaf1a8c18387ae82f314040bc454b8a02013a1a9ca730b660e4c1a98bbb1071))) (q (q (ReplayFast.packedGroup 6 0x252c07682630d06067c03c9315025e0022081c0c709cd020665a802b8396070c01581ab005607e40408367038e06f457e811313ba06f48c080a306fe1f640bc87f70dfe0a64013854b039e081434781030856049c11c89c50482326211cc25d1226207c75489b6840b283448989c0839f0dfc3ec8afd139a26d43478103138e179c21541bd837a09ec2bf41bd82f2163c25387f70dfe0a64013837f296a0e8c0c4829706e6152c13d92c9005228042b8941304ee248c8868f81298a14fc9a683631706371417386d904f22714a1d89bc82f3071c14788fb037a05e457e9181122a155a0dec27b0add05e637f8254810300ac0fc8367038e274c04092d90dfe0a641808026810306f40e7402b8056081413d820503f205e440c802b0472155437f8081004e121c2d9417983f21bfc0158081004e042c57e82950d4a16cc0bc87470aaa1bfc01580810ad90a56102864f00562bf40fc81bd099206f40158afd02161bfc0408027052a2c442a5810915c10a560de810b052a2b5442e8b28852b00ac37f80810676009a102c1f914e61bfc0158081004e042c57e820508ca118c24781bd092e0a52102c02b15fa042c37f8081004e131c2d9860104090a562a58650840b152c65841f9838e07e414a88f514f200ac13d8a410e162a9452c82050cd61d0214ac1c7141215f4015810b15fa02045d780f1052a193c4298d030a0216543f083c72306164461343c792d6305a14ac02b010203c457e810b175e33041ee8cbf0d4a25ac5fe41f9838e0d9c0fc8991005608e413d802b010216cc14a847120ae06e434c8a530a121ebc18c8a38852b00ac040857d110e0a5452b8a9f151a5074284855308890a560158081152615f42848a53040a19ac4014239805614b411c827b11f108e6250866b040a20d439d91cd1d2507e61b38295038e0f1c96d829901e212740fc81130ea64fcc2bd81030d1e14ac21586d30d8634c434d8bbd077227744e59385047226fa2bdc3a302260e0437c8909295a19a49a6449d878e0e8c0fc81130aee4fcc4a0818907021be40de81c70afa163c2c58f81298a467449180f106c61764240849d0856129c17584d58d861a6a24ec8fb11fa1634284899d0aa6240a1e3c1f902264fcc4a081c7078e02bc96d83a5053206b4790857b05e212744e981c7140e071c32c88350e761fdc2c7866b0e5e1a0c321861b118a13542238976893b01a4036934c878f071c0de81cf03f215dc4a0818907021be42c5910d01e2025c1e383a506c6035414389d30b1e129c0e392ff0cb220c424e839d0cd63964a9389ca83f309ec04080f1128202b457e93f3038e0f1c60181ad01aa274c2c784a7038e4bfc32c88350ee21cec0fc849d93fa154c24e41f98cd61cbc78186830c86037c30d824b0772098c971861f03f200a21e3c1c725fe06f447d88fd134219ac2a9871c852b00ac13d802b010203c44a080fb0f16164c08581b7015a04249f9829512b6300c0d685b310a603540338069078e3e6c379883912ba2fd2379c02b128203ec3c5895b00ce4fcc05685bb02121b1e085832705f21e4c9b943c78b1e129c42983c70a12204c68043c7840a19ac41a8f0321ee444c845873b080a092c1dc8683005207e485f42958056020407881bd0afa13241e38ea50b2a1f848c18295283a204c56a436794e6071c4f381bd0056042c0848afd010203c41b386a51f8232dc658850112d62fea1b3c02b01020d9c57f438d871a203c40891830eea503c39046a588ca00aa347c37f0f5519a613588a28ca3119413d810915bd0f1e08583c68c9f09ec01545e7860621ea14ccd85053115ee1d2837f23021f643c1454b8af6152a2c9cafd00551636015899e8b1723fc040802a8aff044c4ee456f8056044c0de89a28aaf00ac47b425591fe155c12a92ff0adb121c0134557837a26ca2a8cc17018e2c8a289c1b30ce914463618eb88a073edc7d884db1f49138e02f815c8993128424b8b16897716ec0d2449d838e4bfc47f8a11073a23fc0e3893d0b2a1f848c1937d0e41073e0e785b3134512564758bfa890f15ec39b44678d86179a09cc2890271030e06180fe87970c944bf435386f6211a19cc55b067106ce54181b2868714b493a4309822e140a14cc37f1291099e2c08bc084c30dfc4a242559142006a0e7c29712d903e607c8958816302c449c41b386ae12ea027c61510b500ae0e7802b009e06cc560404f839e013c0858a46839f06f40158261009e042c296826702263a4c11d8557070215bca0f81cf0c6209542b683b3053209fa12ac04f04c2099c085802b0a5a3a4c11d85570702044c2b7941f039e076c193825506120ee431888c902fa238a184c6690f4a1424363905e853315bca0f86f91d260c640ed82391b6a164c28480290cd2369c21c84af0306135c087814b0cee35549af425f8cda468c01242558386287a127c7fd0005073e31081ce8473076c18c9034839f076c5429064809f06f412f804f005606f458d419198ce076c5cb404f837a073c01581130b1e1ae40c8869f009e25942bf404f805606440898ae30942144c0274191839e044c35c826100562cd457686a315da4b2455d8299032214a20eec96315a5073e0e782610056044c12a875327e6250407d8309049e06f41b780a30aa22594351857d099232641938343092e2c5c05a80af0092) (ReplayFast.packedGroup 6 0x6440c3810b0c3a01e40d581bd15c6072c0e6c39f078a315a0e5c2c718e231543108499191246dc34241bd95522cdc5ab84c316a106ae004827b032301e4066856b03561cac6b981908357033400480790f9606460e78c3682f3162427440e182f60bca060c189124653147c0866080f301e40858009019a061c30e80c102f20dcc35080e103560c1c9f581910a3e2ca4a5f8ab2835732645af823b04f62ed20c8c289060e1dcc1cb417982f22cd45958abb15f616043518621063237da0bccc8910661dfc39c839719322d9c64e862106321a8c28286f68183042c0c386b90c3a09ec19380c102f21a840708b29158614a45594179966a2cac55d81791595061e0858727102a001c13d87908183061c07d81072322042c53d827b064e03041b986a101c232241cf88310eea462493281ab10ce51b414382a1068a0a7c11a8319167d03060518c89106247a43ba80c117ba2e5c1b7819106320a6a060cc8910661ce44188687073e1b0c2c186a30a0a20b426286ef285e212c2ac831908062df40de8b8680f31b0c26c80790da6030437f872b0d4245ec08586b881834e2c03c86c3019a002465c87cb02160304581821515dd030629380fb021631e464c8c89073e1a8c282883110661e1c497884b0d0e1ce42ac8c7307d213143778c75079a186c1de844680f34e2c066810b00f21bfc395886f279603040708b028183072c0608cba83974f2c49782a90ef2156c2af8859195501e69c5810b00f20a120dec0af04bd01e606693cb0ad6002417d8afd037a2c241cf8078837b2bf40de8b0315fe2ab436186a30ab20c6466193e50c2106f61c38afd037a32f46558b6d09321b0c64483190de106f657e86a30a0a06f44128cae837b160c26c8189074e0e1c112881b26e6485c3678a1505fe072a066c1c3005607e40de8009019a0e8c08582050f62460405181d10446073413842238056136400c8af7164e085618386a30a0a16049ec41cd8056073464d8b93063217ca0e6c36f09b200646b2883123d21dd40e681db04b608f20e6c3cf0399074601581d1158d0816015812501db527c076872883f3002413d80cc837b03340de86ff06fe1ca489441bd80560334004832704f6042c0de81f904ca2cc45638b2702f22ada0fcc0cd01f62504193857706fe44a4004949f021613640c4819b03f20cbc43341f9819a042c004837f04f644a40cd894101f615dca4f84d90312248c88688e101320cc20e8c02b0b062d045ec86a30a0a0c640e5c6c3073e50ba0dec02b173e2f9468f89af0d7214a20bcc6a30a0a1572081c373075e4714292829c819b4e2c040401f9d7a0b3c7c44009801204245f681bd0012007c081810b0c3a04241ce93e3078a20d45728c650ee2031c34080cd127e313a081c009037a007c0bc810b0c3a04240e58aed1866040c63341cb803e072c0de8007102a042c08489432645072e0de8921003d05e60848a7b18bd007e0de8109001207449e581790396042c1b6801f160e0c2c6164179850200240848c5f037a0bec0e885890ea202b4a2b8355002e042c57e84d90ad604240c4865302f1072e00481ca83a300240e581090012073e0dd8ae28397042461b41c7a8a61c120e1c02b18b506f6004802b0212316a0d5cbdb0c8e19145e2419f80ba02d2033c02b192d00269c5800900ce4f2c30e86c309b21b4c14b81ab0f46067a0d5c72b26921ae4437917a833f002430e828101f62504085856b0df213642c482970312194c056817988a2153425c868d26e504be0158d0c822700ac302406780120a5c26c806704fd020e1fe808281db25041c5857703121f22033c02b024a09c406a950301f64fcc4a0873115fa02b43c5895b094e16ec0d680670d8e1b4c00c8f1f01d6450a004d38b001103062ad82a8809300ac0638c12803300aca30400981da002400c810b01c22b5200cc00901da042c024801901da042c1cf80e117464f8c8ee888e8033006407640498182307200ccafd02160dcc07080191811002607680090216044c024810b01da16046eb80e1106212445614049821603b4024811392ae2ca2024cafd01da042c1b98581073a28b41e28b108013044c097810b01da00240708d00801303b4004810b018e160c07086348013042c1b98afd0012038467780198d42157c00c400985f601248c880ad15fa03ec08380a30216031c2c1837301c219ac516918500123234193825e825f03b4140839b021604bc1e28cba825f2bf408580e1100a32aa089c02b01da1bfc13840e1895a141407040ed92860a0c08580ed022604bc60f8adb104a3032097c28301da044c0858d03073a1414351882d0f5e156418c8b8682271c9c601823e81db00ac0858581022633e468f8b33184a345c2ac866b0932061c1cf80c7095a46643e791f1106220d439a874b0ee2115c0768263042a2e7a089c02b021603ec0898c0b15b2209460d411380560e740898b15124e2c9a089c0c7025e00ac2c08179022633dc4a88bc882f300ac68a895117b104be01580c7073a2504051878b009204bc6768cf70cd600248cd85050d460f3c3c383fd106a1ebc425877106324bf4131412f873a249c0158d1509321f3c3108b92822715644144009818e19ac8c2800880f332b44938cba8013031c1cf8581233619ac41a883707061de43a587710e761d540e88223093e)) (q (ReplayFast.packedGroup 6 0x76c05283991ac237dc0e18f4710661a643bf82c1007a04d444d430184f6004c17586210602094a182c187035e0cbc0ed832a860304941d1810901da0024083894101f602bc07887950ef218c424f82ff895242ea175c30f00cd0b9e0df82b500220bca15ac1b500f10ab6488828b0312170c4b7921f00be311a054c01304f602a4964427d84d20bb2130c31d035e0cc2054c0a9037904d60c5826b205e14aa054cd2d06f609ec93f83a3194a02a4180834105420d0c0df80a504fa0db425380bf08ae10a479d830f053902a6652826108a602fc1a2849908a61924054813484c349fc13083c704fb062c00085fb0ae6234c70e848b055a14f413e4261994a094e17981af00f1082638a853d261106b60da801a833316aca4c4155948a191c547412f919a2afc3238b1881cf241c58b40b7949a23cc54640b38a2e1a7c31093a10e010046008847b0c3a02cc05b8037025e183205bc01104c2109c30e80e707ba198c1df84a708ae02dc0728f58825f032415440e78166187413d82a8816f3a7c0748f008167004423d80c5084e098430e83c7025e1a0417d40118c3a03c4004829b074a02cc07880090022039c5c18f210af2049c30e80b700cd054e15a92c881cf187407880090536004403380f1025a0e940d385790c3a02de36483051ac220cc8ca820905ce045c0e140b3802203c4004861d296a02cc14d806701d61b24186807b0da63b92059c61d00270ee409240118c3a02cc57e834500224d341d281a7002618740158579018a0acc154401380224d341d281a70a62203404a803d0a5609ac00940b3802218741d281a706fe4d342988f8101662032008c0f10012054c240837f074a03c4004815303120044a3f853f0a62203401e85c1012e0d8c6e282eb05da05343c588670036187405b82a5242a09e401586c31e3e05cc87140b7829a054c433861d01e20024008837f28fe14c4406878b0a7e00f42e080971c82062417683a506c63714253801b016e0f743a988c5255e47bc69486c10c6206ac17f40b786fe0e940788189002251fc29f8531101a00f42e0809706c60bac190401182a6094c26080f100120534433801b0c3a0dfc00881990a6e055407380b70856170a073c3230faa0ffc35c84811e163d940739130816f1f5496883ff0d7200dc05b415582a60534433861d094d02de78581732195004e1d280b728fe004c0d340b7874a0dfc29f88a2816702dc09280ad074a02cc0aa81b90012006c2538457035a0ee4231c27b01aa00ac85f41ad874a05540b9827b01aa00ac0d68f0288af4b5c17d444595fa1692215c09b1c81105e21e803b07c900ae0159502882b00ac3f4401b8056006a018c02b0061104e0158c6c87ff00ac4d743dd8056499a1e7c02b139d0f1e0158ce4878700ac28e43bd805629c21d7c02b19ad0e6e0158d1a872f00ac58a438780562bda1c1c02b16610dbe01589de86db00ac5094367805627c21a2c02b17a10d060158be2867700ac4e1433180562ada197c02b14950cae0158a62863b00ac51e430180562e7217fc02b16f10bee0158d0a85e700ac54a42e7805633fa154c02b18250a860158aa0853f00ac68a429d8056328a14dc02b14090a660158b32852b00ac66e42718056336a132c02b177d097612e826504e2083c7f484dd21610a3e10c821320590a1e84a90630416434a13bcdab1cca137471f4271a0de13747f14265a18a083c839425da06a4e1c818425b80ba461a12ac0c90b81090604a88de847f04240e6423d906a46f211cc587115908d637d86fd0595088e04e84d2842b00aca5c4205805629520fcc1f915ca1a7c57641f98d4223720e8c1cf11d236c486986e522d5073e34c87dd1b62453c37590d4839b01c41424125805604920e5c47922e106ae20a84130356247c20b90fa8357108c876418780561eda075c02b171503360158cca80e3033413d80cd020e2bf400480f11b0a03ac2b5930d05f601c4252413f827e2e5c3508b52827f1a7c3518b5680e300240788149002e00549ae83f1010a1e54069807081d706f4015818701d60334083800901e2042c09f89410ca60f0c01880fb015a00940d594ed26e506ae0158d85064e1b34a9c866f0395061e07580cd020e2bf400480f10216061c46a83e7035606f60158270835725041e180fb015a1e2c336831c830f041c1c38327225203ec3ca81870e5103ae0668107001203c46c280fb037a00ac06680eb02161ae44d7800901e24d740838afd001203c46c2810b035503ae0158afd001203c409f894101f61e2c9ae84ab09f600c431880632a06035478980eb226d072ea818079202a06747e241bd804a034c30341ab80560f8425580310c6244e4883877907fe105c89194af1e2901c63de80708323431424d84012161033606681910ad60024078858713d5064600480f1019a0bec1c3856b020e2bf40858751261a161c24186530df2005400480f103121294228935d07e2021402784470682171a0c3c0ad12810336015810b019a1ae44d7800901e2020439681bb00f24cec61d832b21d1033600480f1010203340dd8078819b1e1407d89410f16042c09f933b23a653b403484fa80f300ac58f40098212002406680790322187408591910146061c0d58afd037a2bb45758abd15ca0f1434f833f294506f60c3810b039a317a0d5c009019a) (q (ReplayFast.packedGroup 6 0x9c0f98c83020629f41bc8563040216241cc93e329ca071c4189189040a31244f7887f0d7a06a4620420586520e940fd8631039d08060818a7d1b0a07cc64182fb040255341d74201803209920f9c0cd03d34f2c3bc41c38e4e2ef42d0410381ba1de40088ca681bb03343bc858903864f2c64181030ad207a406e930c83d303343bc81c32796320c0f48a7d06160dac1d682fe81bb037425241e9875a08fc0e1c1c513d9040e0f481c3038229f4084810283d3288c3bc8589020604240e280dd0035040e1d681cd020607144ed41c3838a0d9a081c38f0616071400d89f515fa1a8408189c882870c44362894f285e204428f9476826b16fc09a86db0dce457a09ad16f0dba4542075c53d0b3d019e09a826b1c82003a018c195259d0066075836d004204941be80311b0a06e400c8067064e09ec8d491e30026031417d802b028607c413187710479050e8f188072a2a097c00a8143030614ec17c81f3256a07a40e141f3868207b20e1c0870a62048c26b83d9246a0fe422b88aa80cf09ec03380310ac2070c1818013024a07cc1dc802b06c9006600c81c38042070a00cc03100320c9c13d91e301aa00ac40382cf05f612a410a863108c63c0c10e9136803300c40928d8500ce0c0c009825903e615843698019107d00c61b68252804303ac17d836d065209ec0188021082a03541298d850ac205043698019269a01743b5402180620db413d85c5028e004c13085f500420bec0f886bf073a19ac38f88350ee21cec13180e3239900c61b6827b00621714129409385160e84049403186da09ec1008d8504c2081401882c905f508063698019002609ec100832900ce17f4075436d821201c21b2c0d520f10cae1958c5c85cf0b9c00d4049809201e217fcb070f350bae04f836285cf071404041a784b2004a0a6c3a91c82069c0a682e485a70b4c17582e705fe3bda1a3c6c30d510d0e3518a9a868316bca6c432f92a64d12195c6a10d463462190c2350b610c7618e8321168a2e1a190c6470c8a2cea18ecce71686192c5d04319808a117a186cebf0b3d0c16315891d0c610c06971830121b219fc8684301a5c60c0433e90ce860319ec97142ff85d6102478342eb85a60b9c20f84071df10b9e211842108150b4e4998e67084a103c888426d84da339a168c2d102ee05ac80642d1a19205b47f542ad8a664e6a154c4db09ba405a151d0570e550a8683d820f050d0a7e1a3938c853b42a485e845b1e8109b63358c06845b4fd41f0875d11a5082629a932e83fb218498641db8b563b2a054c0a927c5076625784b70241067e21a83f68323168c978859c830f0e44168415b87723b72076c61f23e9030627787b90a9902a63e6826680ff09ec5ea827b02b602a41db83a301da188403f91910ad6042c00480fb0d72061c01390d31c2e161c9868631115a369c9ba80c081db09ec5e9407f82b60e8c03f8bd50d422eaa03fc621033e18840ec90d31c1a382c76886b912a6433c07690c504121de403f850b1dba009c1fb85870c7248cc226819083b318c49b594e121c20764a4d90da83b303b433d84a32181067e8d381fb03721b0c87394e121a9056e18c8baa815309ec1d1942307760d94054862102b62ecc527831921ae18c442c80bf28ce2f2a0adc0a90c42383c0ad86b9030e45b48748631063221645d441878d421a7c5d6415b81521884a13815b17560c64326415b92a64d1491f90d722a21b948b740a997ce3174350831921d21ae49a480a880d74f9c035936c81db04bc0d78a4f0c8a2912054ca4d035e2b22018c387035e0ef2009c1bd05520b9c07580ed0062004c09283b70df20c641e581c2802700c407681250df20edc00980a904f60c641b783530516061c0ad86b1243e4f34240888c806303b409283b7002602a413d826d00620a6a0c3c353055900c609286f9076e004c054827b07460f2c0c381db04e207640cf91e304de14ac62380870062085417f41d98152004c37c8125076e0f2c13d863103b2021c0c18143060a3aec0728f3083b3049431883a300260edc37c8271015209ec0fe825f0456049437c83cb0746063c1b1936b0cea14ac04e829f0ae60a84116865703b20be40a5829c85431fec6df429f88ae129c182802883fb09bc6e4934304d207f42ef946f004909c60c6888513f624d20edc1250152004c37c83b70796061c13d8271024a18c413d80bf0ae61be41db80130746076c01e80b9031e08ac227829f1b4e10f42428dc91c550a7e0c182ed26d609e20edc27b03b50a760dc8305268d09c60cf91e304de146497a419f8c420c1481b4187802602a413d8011001203ec078814b11a20f0435781870c423fa40cf819d1f29067e4a0826f0ede067c623426d8df20d041b683cb08263174136801102160024083894101f60e0c14f839b0546052c3bc8fd90f2a067404a8f8684db0d041508343014a478c79881db807a4bd2076c125002602a413d83a303b60d0414e836d061e1b141cc80ed0022172c39282a103721b4c39080a5207e20cc7a384130efe1ce48fe8271041e0b4c83e812704de09b2138c1110dea141414f40ed86820d0c08480ed02160024083894101f63174057829f07361e54151827083b70a6c31080a904f6004c09282eb0df20edc1d183010022172c0dc86d3003243549b5903f0c420d1417980670e4a) (ReplayFast.packedGroup 6 0x32a2007c08b1196003a247d1050dc644d21dec39f077a339a245c0b7035e039a243cfbf0dbe3ef2241c0e7035e06d405b810b003511fe948852088fb16643d644759f6a0674802436b9c9a0dac7314263835617741314471833a3ff222bc32505160284391835102f651e206cc457019a03647d04343875e2c6a175c34314cd0a962c386d70ff217a214ec2eb0a99099e90081aa83a716dc2d582a503a5094e46a84ef09e6099a102c29d04a608120aac5ad07be114205bc0b7148e19240aa41579076055a130c4710ace11ec2b28475267626041d0837b0646480404883bb0b32098223dc47102960c94202818288e311d417981af08e10dd6298853306e911d62ba856b0212006c0da8471a67601e21bad2ab09e9050e28b8142845316f41248228829b0a6c098814d286e179219fd3650025053614d8a0308ea0cfc4e5814d103e460c13d941d13a505362978a0906fa04c44c885630b1236e400d873327862774500930904f6011c238880702990cfe2978a09026226445038375026226440528a070a5e282440f882723061db4417833f27c511d609885e488e3057c5c183a50b123c82232c5671ae5118e23584d288bb071411f801a83df07bc4b884df09b63fda22dc45b08ba137c2708fa688bb11fc7bf445b9f5e3efc26e8f8488af03341b78f4e88ab3c641df8ef2871b0e3422a8fb3070e3ea222ac367071e3e921c6cfb11f4e0e347dc445388a63e7c7d383791f71114e2298f9d077e3ea2229c377071e3e82225cfc9291a4b92224c4490dca1b747cb44499fae1bac7cc443188623d847a983771e9d10c62188f4d06f23d42218c38f077e3d2a215cfad1f8e0de47d1442997f20742004c00901e10fe61f6835901da06bc51f4041808211e495241bb83760fe2112c22b044a02e2213c427071e0ddc8844427a29e0de488044259e8a3d943768f6c83e7159425793df03e61532211cefb1e1a0ddc7784095812a4a840a780d08843034c0688065286d08ee6738ce904762dfa20fc34112f910761d892628837106c80781691e19106e0ba816d1d690cee0da813086630cc40da833a883328e40d78ab0878f15ac00493af01e107de1bd83292851016e06a825900b617dc0fb87630f4e0f1c26c881c882f128c92a441386fa44a2208c4fb086a07f2207c72713e5103643093ae831b063c0c6866c88170d049b744099bf60a12151c2a30509101e9d784058a6621849d485e88807161c2d1859f086a4de2200c587272210c415684f687ff137c79341b181da06c451f43fda20e45341bb912283630ff40d883ec87fb0d640768b6e85fb161c15682fd03f903ae29a80ea837706ec0d78a7287f32c040e08a2687db0d640768ab887c3432c8558377216d0f761fe862687870ff41e143d787fa4c721e7c3fd24d90f1e1fe83ec819b106c06643c58c4603321e0c41d01990efe20c80cc877b124c06643af8a2a03321cfc49f01990e7621080cc8737143406643998a1603321c9c41101990e4620780cc871f1034066438d881203321c3c40701990e0e20280cc86f3100c0664377880203321b7c42501990dae21180cc86cf107c06643598c4a0332183c3590a250aa61548306825f141409740938646024a1b2c2251245088611094ca83d304240f440a9872602a20d9c359036503de27780f68673178420b4311844247020c2c00b03090c3611a85c6802f005c49241d3a3f6074c389430b83721e6c5bb8026861312bc44580c285530aa480584e1229d0c1e7fd911709be4492182c1c509290c0e31f854c85ff111c10a84a31a9908f655880c71691070e2c3830c82b3198c18e83c880fb01f40664131940e464400d813108fa205425180cd02b22bf400889a9139628242c28647276646dc42a4131940e006c2b58131047a033424f856b0262006c11e80cd0b0e070c9878a0715fa272c5048a010c3e191c2ad865a8263056407886c900220b0c0af86d3135204c48038d61106e1d540718b4a82b3281c8c8801b015e00f405189e302b2282440a872707ae168a0acc01113520e7c2c2801b15fa272c1bb86470ed2274c4df823b13ba045c184832314021fac1e2815901e104be1e283390d3e156c19a87bf279d039e09780e685a704440ed429593d24c32144c6d303a1057602f93f925120572133c0cd09ea47b422a426584ca05d40b68eb284cb40340b48f0884c70c140d5c1ab08960332130c0cd0c6206aa129c45d1ce908f6251930c844315a4010421f8a8612dc4608024843b14440e0873c842b112416980cc840b0a7479b84591e75080622a80cc80430084100811300224bda100c021134a16940d392dd05f6080410282af26e5081617d83850df20812100c079036a031c1e78221040108160c4812507660d8c10f8079018e08062c2919e8043008400981128043044c12c802104fd07ce04e847483d320340e640dd8a36033606e80cd194d071e18d850f0d8616041c6410386f2040a0a1c3990285040e34f81c6819b040c53e81bf019a27b20d4d50929dd03360668d850ef103360d481e9019a320c144830703521de4297943710c6009a066c779035203340818a7d074a14bca1b93492892009c0938c45040e312a0d4c125019b06a439380cc835307cc64187791b0a009c0d482950b1250dc0938d61106646541338cd5190a1af20d4c7791b0a))))) (q (q (q (ReplayFast.packedGroup 6 0x56a05ec07f0042023c02d81310ad601ec00881b50c62161c1f6859f1e0e0ee40bb8edc80ff008402d81310ad601ec008807f04f602f409085870b3e03540ee83b905a2226408541218026009c05e8021232201fc122827b00b604c401e807b06fe00440c4812f07720ec42e8853f03424cf445186b50242054c16c815e82a7174429f85a30022077406980d500260dfc0c4826500c610fc21d93ab1aaa4bbc0cf845b055218843a740bd8042016c19d407f8042016c09881b5004202f4009807f004e016c0989191007a01ec1bf801104fe054c0d38163022e05720b1c163033d069e7c584810fe204cc17c9403103a0c1a0b1c1a702c6128c10481b082c7198c0b141b187b2098c38a41a796361ae40fc85071e15058e0738ae3062e3b7a0a9c0210ad60624008837f0026464402d813100fe02f413f8027007a0c8c1dc8153033e21642e88663258e058c1b280e70a7e426415b91b924e607520aec4ff0516107a097c0d501a6077416880ef02ba042e78481771dc103f6096812b15f604bc57940bd80fe016c008815f0026009c0108131232200f436981a702c612043f884a300c6116c07181ee80ff008402d8131232200f42b5807b06fe00440c4930d0b0e08e4924859f258e02f4a6283b30772025c03f80fd0a9a0d8c90784b51aaa09fc30b82792372208493981d080ff058c038cd4702ee34da02dc021232200f42b5801306fe00440c4836d078e04240858009261a03ec1d983b90b0e492405782390f2a4b1c04b81b100e2052c208843f087610d4a69854502961ae444a866307720ecc13f930711a217c419089fb0cea01fc00c831d212e458402d912680ff09fc33183b9027e0cac03f884d058e192411d41b1801200f402788a502af05eca6940af8d72161c1dc83b308fa002c0e588a5012e19dc01281832a72018c6d3815680f7004c0de807b02620f1c1dc80ae809f1ae49248189221a198c2528097009d02be03d813100e600242b5930d078e01c42cb9191007a0db4085810900260dfc0c481830cee02bc04b86630d7200f49248073094a0ecc027c8a50a9a0d6c000804f09ea10cc1f7842d0be208d2027c8d5009e08d436886910531069e361841a80f701ec00881b51561067e5548abb024b0dcc35081c681fb161c8c8803d0ad606242a6828503b101c6004832726e900860de801380260494771894114fe004c4a080210aee1be41bf81890ede443454e809700e20e84a11909904fd01c60098941004215dc1bf910d012e1c5c37c81891aaa30ac1b14049836a0772010cc0300271c9c0d3872705f600840088049082a0ad4038801300f21614159407180e2006c0388444815f46043ec80af01de4b440128149001102d625b85e8816742e479f402b805602cc05a872b0016052c1d08183033e0214043809312560a4413f8071024502d6193872a81671ca4015c00b0296049414183270806060a00cc2a1051e0a1a005c02b0032011c00581b102964f2c2c385990166060445b93df0bd200dc07e8543096e08c417981e90396129431880b52a72055e0ab83ed04c204fc1e2832a84c30984215838f08e1055e0ab83fd03f21bac9cc415787c23fa47ca819d03f102ce00584a50032052c0c1832703620a8a00cc303095e055ca13801901650c0e005814b060612a41e393af081a060c1ba847b0d9a2d5490d43038296101c166c0190225098687f911d06f24532116c36f019a442a110c4551e1d002e00581558b460492005c14b001605540c1832706ea4c3408941eda1620ce4850415582aa0064089815582960bf2005c14b0016060445b400b82964ca400582f9064e07f4398400b808e052c36684f109d6486c00a800b0c6206ac0f68183064e055419e847310d2044a0aad20107c6055426941ed83da0884728836f1a8108861ce83671a9107b61b58d44836300ac0d88a7b033e07b20d8c22103621caa0f6c02b008e052c13086b8836300ac11f85870442052c2b487090e1a167425281b103da08b41668303242e0fdc2f4422d807608b2181c4b7059a4d4401a812283db052c48c863120362d5490b921b040106c601585870ad21674252823f2796011c0a584af10e204449ef86a70d5a030c366878927524ca41658629001611340f692330c5a06c46a480df1b290b3601580470296098618f891880570b340a580b3002601e417d84a904b20e7c069802b01aa11d2110c125284e088419283030d7108869ba814b080d03f613093af029603f42c38325116e13dc2a1810d066213ec365861905164f742fa872b06221df41104331864a0a2ca368025266e0b3c22b431f8296161c19288b709ee150c27d84070c320af42d383cb064a03549f882f7a8be17d41a8872b0c820bda181c569275d067e987858702960c9ca059327030618540cf40a590ca2f0c0528a86801f017c00742f38e4e08fa159c2b306890b36089801105e606fc99d814d0033006419f40b381660b340e689a4816702cc16642a1854240f2173c28b06460dec68e4299853a0c0a142c18906f60e841458521267a025c88640b382120b9c08b8021050a0cc400d81b5072e2c6c14c855f05f6191418f80b285cf0a140848afd067e2692142c2e700220a12040d2430102004411f81c505350206008808085cf004457e849106da0b9a248c0110cbe0a0a045ca870382) (ReplayFast.packedGroup 6 0x4482148c75f2452078c42182970d76448a117c3d5086a13ec0ab8181052208bc16790af20de083c37390b70b4e47fc96990b305e6093485a867908090b3e1b984b509f6208410c86ed22360a545b286e90cf244742d39118852b227c7fc422f87aa10d405a866d06e612d42a285430a6613ec0d3801f031a055c0c082c30d9a0c34117829503da169c15886bb05ee0e9c06a42958b9e42848578fe720de00cc10793150dce1d7c85b9229265a1aea148c435016a19b41b984b50a8a13ec0c68157030219949f882ef04560ac40f68367215d07b63768448839710d421f81812649055e0d38211095e22fc01b81570119007e0d3801f042222fc9c8401f8076007c2f782910529007e19c81a7088a00ec0c080730396412c81881ed00161084167808d003e19dc25d80611fb6408c199c19d04260cca0f6c1a7088a0ce40e5904b20920be445786e72099072e0d38445079a06041e390af03da072c17c88af06cf1b9c85b41cb879a11140c081ed215e00ec16783671f2242b40e580db1e710f1e19c81a7088a00ec22a83c700161084167808d0cee12ec7d480611ff606747409086878f02140bd83c688ab1bb419c84450076445c0bd8373055a10ec3ae84498dd24472222c03b00c6366216dc2db0e4510ae05c80bf01320d12214c4fb0c1210960d388ce8843003400a808c883f42941c790a0882f43ec85286e921fd10567b48f490dda3dba208c5e10529101e22484871f25100602c818f23a107f66548499196d075e00c80ab0849053e131806f00b201ec1318211080205540f281ab02f607f42d3840703ae35dc0a7440f8dce3cf2206c6eb0dd243ea203c2ad034e05ec27b81fd0c2a098c02c806f0cc609ec01588d526c21b420ebc1e50375053e0bd8181034e00dc0a781a503ae1fd2202cb6f038228fa201c4f303a1100602291f687fb0554192843311ad0fde17d88c705410fb63ae81d087d7185421440afa2960de488d4079815e01e205ac0b500f10bce179807887c311f403c42a5854a01e21eac40300f10f1e2008078873f101403c439d878e01e21cdd40b00f10e5e2088078872b103403c43738bd201e21b5c41700f107ce0f9807886cb103c03c436188ca01e21afc42100f10d6e244807885ff0bfc03c4239847201e2098c13100f10bf617e807886ab1dec03c4345a6aa01e2075c0eb00f10cfe1f58078867b166c03c41c3838601e218cc31900f107960f28078867714bc03c41fd83fa01e2198c63700f10a5614a8078855b0ab403c4209841201e2195d3ad00f106460c88078864b4ebc03c417982f201e20c3c18700f10c7e3e580788327064c03c431789ca01e2188c8bd00f10c0e43a807885bb0b7403c42fb90e201e217cc8ad00f10b464348078859b21dc03c42c78c7201e215bc69d00f10ad632e8078856718bc03c42a990b201e2139c27300f10a8e2eb807883d707ac03c42a188be01e20fdc1fb00f10a6ea1b8078800f001c03c4291a8e601e2147d3ab00f10a166dc807884ef4d2403c4263a61a01e2130ca7b00f1093640a8078848b464403c423ba84e01e211ad3cb00f1085e995807884234c3c03c4201a61201e20eac9e900f106f6953807883631af403c41a9a2fe01e20d3c58700f1067e2b2807882e7162403c41718e4e01e20b5c4a300f1058e2cf807882b7167403c40d78b3201e203bc59700f101c62b5807880df15a403c40598ace01e2025c04b00f100e62d583e4800301e429f85370b3e15241b0854508fa000403f80790df214fc29b89ea800301e429f83610a92151429b859f08fa064c000835f0df61be403881670e5600e421f843907aa10cc126818301de035c1a9814b29ae054c0dc8171049e048c03b8059007a01bc12b831c81af14fc2a2936309ea06e403b805900de119c73888b11c9238cc2828051072901be10b8211117222cc03788c280b3382470284db1c3100e603c86f90a7e14dc2cf83610a92151423e872b0326016406b8073077222d401c40d780f2016437c853f0a6e167c1b085490a8a11f439581930772056c06b8e6501ae383437d853f06aa0d6c2a286eb0dca39ec73e91d702c5035e1aa835b2a5a525406b816381c21be4a4688d502224bca0adc8b51a8e27446a5405980f214fc1b085490a8a14dc2cf847d086a09340c183fb292a399402c8e0c82a7535c3eb407180f214fc1b085490a8a14dc2cf847d02a601c421a843f02b601e401b853f0a6e167c1aa854502663e2c27b945f03721b4ca4a827682b701e429f8537049a167a038c0790a920d842a2853f0a6e167c0c9801b0df2056c301807082b701e42a483610a8a14fc29b859f0326006c0ba8173049a38220a9c0790a920d842a2853f0a6e167c0c9801b00020d7c37c815b0352047c25f82570df206fc0a980b702ea39a20adc0790a920d842a2853f0a6e167c0c9815a82bb06fc05b415b80f2006c29f853700020d7c1b083550df215140d4811f29be00dc25f801d04ae19740da88f101ce35e20a9c6f9016e198c6a741138f16044a097c06326b50486223820082271d4403c410b901601e203dc8a726b101e603c82cd053501e60da80790226004497c40218042016c09881b500fe008402d80bd0262004c013839b00f60044048863107da3c1a05ec07f0042016c098807b002202f4048863106760fb47588f1902d6)) (q (ReplayFast.packedGroup 6 0x7740d78a6d297628e20fac27b01a507c61378272807300e491641ed884e447a0f4c1e91df60e3c78b41e987220dbc8924129932a04a453741e7844208b48a883c12205078e1f08162825304b40948a2a83bf3c348a78393223d075e1cc914e83ab1b0c2139124839719ac5c6419d834e232a0bfc2a307520adc39540b582222fe2059c1af03b902560e08a90811b00141f481a705f2007c01b839b058e011c019407582f6008e03a8157016602340c0827b074600bc6c281a706060be40438085000a0fa41cb80b5119e1994a4688d50b723f3402d809503ae008c374840e81670634043800507d2052c02d80b506e6048c2a2896e80eb00bc043800507d2069c15684f7029601d2046c17b02ae06340438085000a0fa40d383d5016a0dcc06b866d0a861514115808d0c2e148402d8230811b06040ab8087011a016c107408d800a0fa405a866d04560e5c0ab818104f60e8c0178d85034e0c0c17c8087010a0234a4688d504f23f3404a805b0166008e33188f10156008c42640b78746035c13c921d076e00042a64075834e056c156844103aa235427a402f800a0fa40d3843f055a13dc27a814b26c5007e0c0817b003e01d400581a7060600141f484fb291a0dcc25a945111aa0bf425288cf0c62361401780b702fe0664a04935082ff09ec06983f908a6036c2a8823d21720c3c70e8c930d3e0a1a03cc6eb2295007e00f8075034e0c0c00283e906e6151c2a182fd016a0e7c6c2810903d20dfc01b8078816f02dc8628377214d02de1f48379083d007e00f8154811b13e41b94075830208fc21081bb0b96474ca9c80d08067069c33b84ef080100be01d83e50eba0ce4005800507d223540bf81d08053084411d84af094a11ac0c94023835e02da00fc32500b21292002c01f03960234002802f272a01d430d84410b9a069c0ad806f0a7214dc0a7815502ae060489d81e109e61ae48ff8297066e17b410c8029052200cc45581e30eb648ac1e78023012e25e41d982dc80eb08240a7834500ea079414a808b952e06bc59040758c4212645bf40578932022a017c0050396023400f81ed0302015c043818101c603a403a802f012a1bb47cf40759e6e02547c74057a1461bb4879402380461bb4102402f8dda3d32002c1cb011a082400f814f068a079c0f890ef21ea0ef40a79105042641142ea8181214e069c0ad806f0a6e05540f2815709b2059c043822f09e63fcc20691070d72086414b82912106082c16280050eae077c017823308563d3a002c0570ce601d40fa800504b2066c0ce80d31f410a4633283cb27e108be87d8181214e1b9488442138302429c3a4840d220d07c63a681a70396023415681f083cf069c0e5808d003e0ab40f681e7086e07c60bd84f683cf07c40f3844107de069c0ad853902aa05ec1cb821305061b4446a869311263f32109c1f1010e07940bc8213135a09ec0dd4213834e056c03785390a6e055419b82bb055608ac8cb41e7810e069c0ad806f0a6e00ac0c8827b03ce0aec1e541f188820fbc04381a702b601bc29c8537029e07940ab818103e2052c0158397074e1b2c0c8820f05d2084c23f82bd0795084e0aa86b90be20edc190420f874e2214170812283e3053c0f88441010e069c0ad806f04120d14156818109b2059c152820f09e60a4414a822f042612f41e187d123f20f5c1e8803320c1084e1048345034e056c03782ad054a0a44862905d211a082c1094295834e36140c84291a26a42ec455908920060b145b28b5b0c8a2d9a117c291042608bc42690291fbe11641628c8a8523433c869845925a60c04673422f8426082c426828708b24b4c673867b2125084e5bf8459091e404c04a8fc315560b14848420f834e056c0bd886083e3176c2e9906083db4e540e5c01f02ae060402f953900c6021403091d30016072c21484531ff6445c0ce83428397186c22981cb03da0efc7f88333210107b67fc9085052a06741098aaa839742841df90ae811b00dc0bd808d087e10d40c081cb0e9207b48578367216107b60f682f7222d072e046843f086a0604992801f011a072c14885ab07aa10d427d8157030208bc0f890af20de083c37390b70b4e42cc3cf906f0bf23f9c2e482c3262a46e433990b50fe60ac2148c435016a19b41b9854507aa13ec0d382f9087e06340ab866527e208ac92f82190be21c3c331827b0e55086615e937a83e310d40f882190dda421210cc3d5086a02d433683730a8a13ec0c681570cca4fc4177822b03da0a4492f41f1843217241ea843509f6055c0f885f9059e1bb41618ff9262a46e40f686732236169c3f99119056319e41ee422f8b92069c0468435016a060417c801f087e055c26c816721de42c47fd822f0562421c02b82c505b64e940fa85ff04b24ba489042db80661d7c3b0922926262cf40f18843000a08cc14b9123033a048c35c876f1f510ac621a8181087e42c488b83d5016a19b41b9854509f606340ab866527e20bbc115925f0dd6448c148c97926f508be21a8181087e42c405a866d06e615142a183d509f6063410590870cca4fc417782e904de27ec1db82da839710d405a866d06e612d42a284fb003e10fc0c681570302072c11790ef222e42c47fd85db00660a44843866527e20bbc11582b105ef1bac89142918416015c1628291274a07d42ff825901aa) (ReplayFast.packedGroup 6 0x1ec82d944900d609ec926817d0d86000c029831c80d709fc403837d29ce4ad202dc0bf0fda09ec02492cb0509012e00580090772012c0c182b32a121fb40b2404b8772060c0b8807b00fe002c1db83b30012013c02d827b0096000406b80770082062c14280c90a9a0a644bd84510b7a092202dd36b0016002413f8055031605cc14281411e42026c95a88510d11015602a802a809f002c205402f80b6182c005802f0eb2060a025c1b90d8606b2020c48b049d00ce13e9240805f18c42178433011601fc166860b0652002c011cb552409002e005863100160cc4011819f0222084425784330872054c025868b0541008e0058023077205f41fe40238016008c3048331047201ec03f8d85005e093c05e848a805f002c0118609066208e403d807f00ae186c6c2827b03ea00ca011c331001608e403d802f00fe015c0c1814b0c36361431585af004609ec0fa86d10067093c20385510e9e191460387cf161d008e019800b005e060c0a583310472008c0d3804100e20424122837f073a0ecc0274041801618ac2d7802f0306052c198823900f601fc6c2848b0da2093a019c00b0c56178c0178183029601ac198823900f601fc6c2810d020e00f43c0803309163b1409f80ab1ee500ce13d80d5005702cc1e94023801600bc0c1814b0472015c15681e30c16008c279814f066236149b5807f049e0c7413d81f5047a072c7da40238c560a942f1889c803f02fc331831d01563dac7b186ed1e81002e0198157003e00cc005839d06fe0db4038808d221a091404b817b01f604240c4822f034e008c1d9837080470cc4011400b80660cc4020800b004700ac0a58022808300cc0ab8033030200141f4808d066236140208241017e092c13d8203089615440ee823d0d3e00640bd948d09f501060198041010e02140c0800507d20cc46c2807504f6034c10f804b291a036697280db046d01d6019807504fd010600f803380660ca41988d85077202f411d804103f206bc0a44041866200cc19483b904761ae40aa80bd01b203dc78a80e501be3db40208fc681ef361401980bd01b20ee4192853302aa0fe4216817d06e503660f280f700660cc4090832701b20ca41fb93d30dae08bc6c2802107720ed41d8833f072a50c430a83630ce2056413d824704864cf411485f104360f24165928307a6072e1368b8d0396191460b4159817e4b2410d815883cb00cc0908327065203dc1fb83311b0a07e40d7802102930bac350895481ef05f401940d9806601641dc8324808713ec09088d50d6d00ce11781a703060524021811106f60cdc06c80590472100419284ed006604841a7803081b30364021811104620bfc0909155234a00cc9dc40d98086060c27984ed0212052c6c281a703a20afc3fc8c470831010e021818301de08bc19881a70d72036412281e506da041c924819701ee074206cc6b901de048c02284030241010e1198183029203bc11783311b0a069c43382390086043c0f440438d72048c022803d00861e040909329188e04fc1fc914d01b23c52118c4a504cd00ce0c18149066e04341bd814b045e0964118823900660fb212cc18f034e04840d584ed09e6035c0e88d55053908ce0c1814b0462048427981d11aaa13b40a4822f034e067c11d80ff031e08cc1d9823a8463060c0a58d4d008a07442778231033e044411d86130766060c33b818f045e069c119c3b7053908c602288d507cd08be29b800104c502ce059822d952e19ac529404d8d860132110d16721c61bb48ac41e980660c220eac1e90e06119c1e281d4843306fc0da8a2684270714107c1bf14e5082e3cd8303004d081e7f68177201d023e01b808f284a085a000c34d0001081636181e8816b18c405a41fd81aa09d413941a18342047a0f6c1ed03fa16a47a841fd89b60ffa0f6cf2d1ece13747aa41ad835a3d7475141e9884e07b487883bf2249077e0f481de83c708542218045082106b607480e51e09040e0b981ba811705c40aa40578206022c02b8499037e078c0088a968117015c045801b093206d4590405780ae022c0d68b0e80af015c0fe8011150e06fc081c1030035015e1d6845d19ce0eb402b4103891a022c0b98191091a022c0de806f0a9e05cc0d8823503ca0a6c6c28127004e040c24c8d0f152e081c6804103950e33a467081031915022e24681e501162a1c0d78b0e8117126404541e583ca00220f1c1c5196d070e49689e6820b047c943837b276902d60d5816b0386048405a82a1095e067c0d381e3089a113c236846f020a005c1f982df048a1cac11d41058542048490d82f10c2a254c17d824d235e010c11d870d081102d615086ab095e067c08281110d6604640d3816b119618c409080b503c6070e0e182051cc60334713420586de0f0471141c39a9235141df8d38816b113422782cb07e60092024c1f504f603540aa8da70c620df421c820509a2070c0248027102e143c00d841300fe4d8c1478505016a07764368b1a816b3f4c36e8fd080ff538405a923e809318c403f80488387069c0e1816326c60e841ba83ba8093077402481af152e29b452982c9147101268948049003508160aa833f1b4e0df4000827b01aa07d430d806f0606300c4248007049a15e431586991152091c2db820507621074440824922520b6400d804904c908161dd83a107a6))) (q (q (ReplayFast.packedGroup 6 0x10fc043800b0012060400e809902460abc06c40458046063400580f30cda12e4027927880330edc1d98023005606340008045096600643368363009f089c115827e808b044400f80d700ee008c015843508760634042800b004e00042a684d702f603fc1978099009d00661ab8111003e0a141db8023005610fc21a816b031a002c0138001001206042a184b301f219b405080bf04f6092c267801924be0742018c0b30d86088200cc0d502f6133c018801904ba02cc3748078803f035c03b83b70766008c015843f02d6021c0c680850002002c004818100960d8c02280d326d249f413d826f016e198c34a84b902224b24245884d003d01160058235053604ec2dd809d0a9a03e434a8111097100ae011800b004e000431884a500b24c8401585af008a062c0b9823505360a141d2836100a6012c1db836303460444146846b03a9011631884a50056002c0119321004e00248e4804500da002c31885eb068201aa022d1b90016008c99086310012060413d9409008a00ec1ef81950bd64e449a08b550cea4dfa015c00b004618c4990802700120604015805b046a472403a827b03fe5024022939128da2854307867480eb01b401d83e50222254c1cc92e501aa1d3c07680b3229501b606a845301661d3c07683992295016e0058631004e01b4369805a80e30e8c112827880db002c318901b0da601ae011818103a1010606a80b31f5500ae00580230c624c84013802b0082016c01d8823252a07b202dc02300164c841024041894a002c013802300a6472400593210c6200240c0881d0da61b3c9a283a100b6011423794bd008209e40598399015e105a02dc29300764d04070402b8046002c035802b239208d4369402b8c6212940518023001601ac01593210302011401d846b2682010440e827f074609e2020c00b06a20d2c1ae83bb0d9e1a440c9402b8016008c990863103020df4020805b0caa0114165803b08d611dc348802b04ae0a7c1ae8193077501ae0118631030201ac06d8fc880d7008c8e4829b02f6008a02dc02304f650e4029c3a503f5013e0f680db08b5011622980db08610106005827b237500ce07681d6806308f4972402fa2760cbc0f04023805e008c01883b903ce008c80d80310772002c3d2802f026900c6011800b001200bc0c180ef22c6085409084a508d611e480d804500b200ac019812306f600c49dc8077051900ce017800b0046060c8b18215000204840198173074a013a019c02f0016008c0c191630242133410a84a50002010403b803301850106011802f0016060c8b18121042a129402c8477061600241cc83f922a100ce011802f0016060c8b181212036051c144402b80b20654088884e8047002c004802f00460854090800102d600ac1dc83b3076e01dc06b88b50306011407780330246013c42b8040809f01140c5828504460ad2020c02f0046048401583b9001600240c180ef008a08540b583b700ee035c45a8033024613341d9817100020a2412f818f09a60a6425f8099013e184c1278257091500ce005811122aa0f9c16082e70b5a0a344008451050a00540b2402b805e008c10a816b024200ac08883292892455445a91a4805700bc005802b046a0cec13b86b90da604d2015c0eb005e008c10a816b0242002c004802b064e104c89488b5030602fc6c4834b008a04f412f80a101a609bc62380ab046d00ae00586d3004600bc17f81348047002c004802f00660554154842d00820ca4193817d0536013c01582491aaa16dc1478022809f002c3d2402b87620ed419f815500020d8c025804f240a1fb45aa828f00a64e2402a928f079200ac13d848280ab16f4a884053849a18ec230404f87620554000833f0b6a013c14789530e220932027d2170269012e04d826b06bd0106019800b240600bc0c180ef00da0fec902804102ca0cec13b83ea80830e8417a8349225100ce0059203001200bc1dc818301de01b41fd803300b205ac0de81ab030a05941ec82d5024500ce00583b9030601b490285b50b6e0fec07783b7076605c4901802f006606ac000807701ae01040b2818b050a20042a684b9022203fc1249140808300bc16a895303a100ce1dc818300ae0fec017842d227500be01785330a76058c1dc818300160da407783b700120c0c2a385450c62012417c804f09724dac03d81110d12012c11a81470066010413d92b500a608f420340538d8202cc3b586e5019d012e01785330a76058c1dc800b030603bc02484b90222043c181863105f201ec9b5804f06d20edc1d980090a8e15141248363009609ec0bc8040809709fc172933d00a901262d794b0805f00bc0278049064e18c41a9800b00120e8449a804b02d6042c0c2812280970124193802f009e09840c1800b0012051c318804b00fe014c829869706a61a241db8027074224d411a807b049e122c0fa8257007a048c0cf815309a9014e1db9241268609a413d85e1088600040b582ed017e0c4a025c04f00920c9c318800b0012098411a83a1082644a41548349017e198c17a905b00e10126005863100920be40b582a902e60ee40dc818301de05940c18065009e1352024c04f0c62002c004804b02aa10e402d8053009207dc448824d00fe0a3c035807189160f22035c00b00121e0493e812280a7002c0b9833b05360a141d281410416) (ReplayFast.packedGroup 6 0x6fc53a8a5b0b021b0c18d86a3038e0cd4a17409b8426071404d809d863e1e8a04dc097160102660e08cb68107020c3ae4097835e02640da89910016025a04cc035033606d40248928812f066c0da81bb006a24a2045c08d033a2802020c04121e2108c1c8910080130024472402d801200b2044c0090531021e004832a810b00240c840838012132a03fc009248901ee004925680f300242a6405f8012058a02ec00900ba017c0d24077810e05e41414071801201c203ac009036101ce39582a280e30fd48b181a4803b051400e402980120be2007c009001e00a405a406d80120802035c60b07d5019e03781d280c7067c3a2404f8016013a02dc00b09fd00f601e890880ab00f4a564051801632c2024c00b026100fe00081ea807b0bcc1ce40358212002c0e640278756019a012c009033e01542679392801300240108173034e002410c802a8013069c0128009020500960b980251251005e00b816d02d23c3a012c1730033071495e4015833e04440d384af0422000401e8119004e153400c8239004a0054060888a804b03bc9078025013a0a1200cc4af033e069c2a680ef006a222c00c4035834e2354129846307c5009e01e81190222062c43c93d1006a18c40134035833e069c088823900364a8c01a87df1a8a05dc69a403d8422000425781a706f6067c1d0828b007a04640a8403d831e0a7201cc4b1099a1b3c304812080630dec142804b1c81004e19d81c118ed0016002802b001600c4096812b037e287c00980fd15f6045c0928adc806303c40df8128800b002c0af86d3000a00ac1dc8206805f5354271402d900e54540f980388057002c0a64005800a40640319009002e05ac3184005a022018c804801702d60efc1c7836f1fea3ffc75b803f000a11a200bc02d20324044024802f00c6402401e8eb7086a40440169019006e00ac00d80890a1e1bb400b8fef057200c201ec02d203201cc01e812120223534024c6e7203900be03184a5201100b60319009005e3adc0319009094a40440ba8063201210e47fa90110866006c005802d00a2182409b901d1b8212f43ce86eb0fa601243158fef0786178c26c8fe10daa08341718fe480a3016c7ff402d80c6402421c8ff5005a10cc7ff8051202213f4041901d0e8604dc9359231203d016e80f84fb00b61e6a031c48d02a900f675b803d01ca3cba01ec03d02aa3adc031836f2021018e6d7816b00d6404480f86e7203a018c00d839d0dda1fb405d95091fde481c04c82b9034e08ec275819680c7018c808406b88664064370901080c705d475b405b89c2136c8084057834e0cf2013c057004e0e3c1c98d4480af398c6a483911c79009e71c836f1a79005e07881b9004e005c3ed93cc80a704840158090809f065480d8104808b01640de4041884603341c1911e806b0ee40b1403183b20dca017c43f094900ae0bd801c803f08fc00f401d801608fc0dd817305ae0072011c17305ad007e00581ba803b002c1414019804a113c252400b8046002c0bd829a8017002c00c808b0012007c13d801d018a038c06d8031005609ec00c8155076e022c0118181001644ec0f0802f103a0c1c1699344805718c49b5802a8063198c05f848b1eb100ae0118087087a0064104800b00120be41aa88d91b9201c200ec01f04f600640aa83b70766022c10480230302007402b805902b614fc2a0802b006218c421e949b11b100c67e481d100ba012c8e492a106c606a492a83db262d00ae00c8023003a015c02c815b0a7e007c0748155076e022c00581810da60d041e5936f25e64b94a508236803b0074333801f04f600640aa83b70766022c0058023030200ac02e804b0c6647249508031006a1b4c1a0881b1f9a4dbc367844103320b44173802e806b002c01181810032007c0aa83b3076e0074333802b00ba00c40dc817b03dd00c678d9207227500ae01580631e36481c7e4402b9b1e36440dc8503060e1b4c1a0836304e24dbc027866d0719007600f800b004600640aa81b9011600240c0801d00563ed4097881d0a0500ae13d805d23924a849b4802b0cc6122c89e402b841205541b581a905a2492c19c81e0803b007c13d801904120554011818100ae03a400e805d23924a849b4836b03520b447a1924b067242e200ec0190046015c02c815b0a8214fc00f827b01d2002c0aa81b9076e0ecc0048181003a46e440e92731f9100767928035044a02e40388363003a06cc901845b05da072200fc00b003205540dc800901aa034c059827f00563ed400f805700b2056a015c0e30e9e08f48e691b70a45007e2a0853f0a6200640058023001202cc06980d502aa06e41d982091f6a3eec02b80e901623c94128933d090a00fc0208031070e03d433640198016008c0048181003205c4130824d07020cec07588a907760d441d180d3014250a41ad8365010a0cdc059802b003e1ddc549402b95a606bc529401f803e2b8c558813915e1007e06381af230a29b200cc00b004600240c0802b02d610fc00c801f06fa029405f8414803f0064011802b087e007a018c0d500823eec26e8f82803f008c0c09469285209ec894800b004e002406a86d300610066015816b0046063400083b3076e01dc06b8019008a0a641ab801f114619b200fc0770002008c015818d07660edc0b580d70032011414c854d003e)) (q (ReplayFast.packedGroup 5 0x62c002c003003e0012003c31f0385001600080971351000e04b800100060a1400240038002002c00d802b0006001c0c5833b05364cec1b0800f077202443188009024201ac91640098002000c003802b0016006c0c5836107724cec14d800f0092013a003c001012e001600589a88007000400580290035000600080070431000600c800502e200240b3818b00220a1414d8065002e005408f91af00ea01b40068001004a034418c8063037209ec01086c3000500861fd8038802b006414d80ef050a01940088167002a05840108031100e4962010c0190536059c077828500ca00540b0828b06460dec002817104aa09ec01381f10232076c37d86cf05a9005600c837b002e0a6c142806505660e94008818b000a05c400481672676005411c925912620034068827b00424d8c01781e300020ee40258979006d000e33180190022057400140378cc60064008815d049d00be00c81710cc60024268860b035a48fc1dc815d0ff9008611c8447035613cc27680d70002022415382af03a1005e00c80110012037403e8631006e3c1a002c167000a001c043811e800f008400c4005803200840438017000e00641918167279a48dc14d8004800f00bc154816700320deca348017010e4f34975800704f6024c0024007802e021c0b387ff00320deca3493cd25d600f40038067000a4d1402d403d812e002447880e70cc63cac74f816f1e81005e00b807d001218c478c803781da0d640df8a3e805f01f406e80091e1d005e043801906f6059c9e68017005e51a4473920e805f059c9e680190646483c0c58285074a00fc02581a0802f015c00b8009803200f40b394d5009a00240178055006e008408d4055800a17d40308e88809b059ca6a8019006e008408e4005800a025c1a3403d803204cc14d40318062000403a401984260154026807d01ba006401e8167011e017439584a50621017608b838b062e0c541968eda809b006401e81670426045c151817f0e560c541968115063e1e6c36980d50a1e433402690c880ab006402a82a3042501560e2872b00320274107403d838a025c58081c5041e01cc109809b036e006401e8385062e25049f980550202044c04f805d063e062437c806f010201e43cd806909824dcc03f863d060a205a034c6d300ba085c03d841b00d201343b240798102040408980ad11da20ac03c84a4813f02b428780dd01e223b4415807987e2096c46d842480ab084c00c831f050100f60b3803d1302026c0c486f900de059c4a080552a424674079865308a201e201ec09f063e00f402a9515042d027e0e281bf14ea296c28b809f0d461e6c0a1887c813f) (q (ReplayFast.packedGroup 4 0x140058009043a1b4c3cd801500ee003453981fd000e008c009812701522a42003c007001208b478f80df01ca003a006c00b0012001c00080030f361b4c10e8015001a070465480a7002214140288001000a000c003800900ee021439581fd002612541408f791e3e0e243f688a90496037c95a8fd280270014000810f02f1004600580050012000c3cd800d043a1cac0098d6110661ce40e0888916d5003e7e98f79100e4a92006c00300161b4c3cd86c300020014004827722be141404a80508017000411a8004801300d4000c0070002006a003c00500120034005816b008e00440038235001e005c8e981450196172c318802d0085005e002800b000e00440b58071000a000c11a86d3006a087431881de801f000c0028007046a00d4008800b02d6003c10e86d300e20102007c005003a001e0018001000a002c0b58007140e03b43cd839900e20044318812108f2003a003c00500060004503800d2676279c4f18187000e274a008c005001605ac0478003000a0044005816b006a08d4046821d0f361b4c00ac63100650046000800500120044005816b008e281c11a8181011a1c0c03886d30c62014c0e7915b08d600ec041401180060004005816b07320ebc045879a801f3d840728f06801b000c02c872b00bd002e02280048013) (ReplayFast.packedGroup 0 0x18283000e00042e58004800f001c001809900122a5a003c0030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31191 : (runProg 6 (evenMask 217) (s31191,get4 s31191 0) p31191).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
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
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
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
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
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
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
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
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h60 h63 h64 h72 h74 h80 h84 h88 h103 h108 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s31191 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,(R Z7370 u108 108),(R u1 Z3 1)⟩,⟨(R Z983 u84 84),(R (R Z5029 u39 39) u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1820,Z5545,Z1820,Z1820⟩,⟨(R u49 Z2589 49),(R Z6448 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z161,(R (R Z4158 u39 39) u103 103),Z7588,Z161⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),Z5152,(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,⟨Z1968,Z5661,Z1968,Z1968⟩,⟨(R (R Z2864 u24 24) u64 64),Z6674,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u74 Z491 74),Z4442,(R Z7752 u108 108),(R u74 Z491 74)⟩,⟨Z1414,(R (R Z5260 u39 39) u103 103),Z1414,Z1414⟩,⟨Z2243,(R (R (R Z5819 u39 39) u103 103) u120 120),Z2243,Z2243⟩,⟨(R (R Z3179 u61 61) u64 64),Z6858,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u74 Z605 74),Z4904,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u93 Z1530 93),(R Z5383 u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6100 u64 64),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3577,(R Z7061 u108 108),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3874,Z7490,(R u65 Z30 65)⟩,⟨(R u29 Z1044 29),Z5062,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1836,Z5572,Z1836,Z1836⟩,⟨(R u60 Z2646 60),Z6540,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z244,Z4203,Z7688,Z244⟩,⟨(R Z1332 u10 10),(R Z5183 u120 120),(R Z1332 u10 10),(R Z1332 u10 10)⟩,⟨(R u8 Z2050 8),(R Z5694 u120 120),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u60 Z2959 60),Z6727,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u74 Z509 74),(R (R Z4523 u39 39) u103 103),Z7783,(R u74 Z509 74)⟩,⟨Z1434,(R (R (R Z5288 u39 39) u103 103) u120 120),Z1434,Z1434⟩,⟨(R u45 Z2298 45),Z5954,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6882 u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z767,Z4923,Z767,Z767⟩,⟨(R u93 Z1580 93),(R (R Z5413 u84 84) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2485 u80 80),(R Z6166 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3642,Z7131,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4055,(R Z7521 u64 64),(R u65 Z68 65)⟩,⟨(R Z1121 u24 24),(R Z5086 u84 84),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1865 u108 108),Z5608,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2731,Z6582,Z2731,Z2731⟩⟩,⟨⟨Z298,Z4232,Z7709,Z298⟩,⟨Z1355,(R (R Z5214 u39 39) u103 103),Z1355,Z1355⟩,⟨(R Z2158 u10 10),(R Z5748 u120 120),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R u60 Z3002 60),(R Z6799 u108 108),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z543,(R Z4574 u120 120),(R Z7811 u64 64),Z543⟩,⟨(R u29 Z1475 29),(R Z5322 u84 84),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2321 109),Z5998,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3341,Z6987,Z3341,Z3341⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),(R Z4945 u84 84),(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5469 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2517 113),(R Z6374 u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3712,(R (R Z7157 u64 64) u108 108),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4107 u120 120),Z7552,(R u65 Z117 65)⟩,⟨(R Z1170 u24 24),Z5121,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1945,Z5632,Z1945,Z1945⟩,⟨(R Z2783 u120 120),(R Z6628 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u8 Z360 8),Z4326,Z7727,(R u8 Z360 8)⟩,⟨Z1394,Z5238,Z1394,Z1394⟩,⟨Z2209,(R (R Z5789 u39 39) u103 103),Z2209,Z2209⟩,⟨(R u60 Z3060 60),Z6835,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z562,(R (R (R Z4634 u39 39) u103 103) u120 120),Z7834,Z562⟩,⟨(R u93 Z1498 93),(R Z5357 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2338 45),Z6046,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3503,(R Z7016 u108 108),Z3503,Z3503⟩⟩,⟨⟨Z906,Z4991,Z906,Z906⟩,⟨Z1760,(R Z5495 u120 120),Z1760,Z1760⟩,⟨(R u113 Z2551 113),Z6416,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3758,(R Z7319 u64 64),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3829,(R Z7376 u64 64),(R u1 Z18 1)⟩,⟨Z988,(R (R Z5034 u39 39) u103 103),Z988,Z988⟩,⟨Z1824,Z5552,Z1824,Z1824⟩,⟨(R u113 Z2603 113),(R Z6508 u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z4167,Z7606,(R (R Z188 u72 72) u84 84)⟩,⟨(R u29 Z1255 29),Z5159,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1974,Z5670,Z1974,Z1974⟩,⟨(R u49 Z2895 49),Z6682,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u74 Z497 74),(R Z4455 u120 120),Z7757,(R u74 Z497 74)⟩,⟨Z1419,(R Z5264 u120 120),Z1419,Z1419⟩,⟨(R u60 Z2248 60),(R (R Z5826 u39 39) u103 103),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3195,(R Z6865 u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4909,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1535 93),(R (R (R Z5391 u39 39) u84 84) u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2412 109),Z6126,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3591,Z7086,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3878,Z7495,(R u1 Z36 1)⟩,⟨(R u93 Z1077 93),Z5066,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1840,Z5587,Z1840,Z1840⟩,⟨(R (R Z2675 u120 120) u124 124),Z6548,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u8 Z263 8),Z4212,Z7692,(R u8 Z263 8)⟩,⟨Z1337,(R Z5195 u84 84),Z1337,Z1337⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R Z5717 u39 39) u103 103),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2979,Z6742,Z2979,Z2979⟩⟩,⟨⟨Z518,Z4531,Z7789,Z518⟩,⟨Z1451,(R Z5294 u120 120),Z1451,Z1451⟩,⟨(R u45 Z2303 45),Z5966,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R Z6925 u108 108),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4929 u39 39) u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1591 93),Z5434,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2505 49),(R Z6268 u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3651,Z7139,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z88,Z4070,(R Z7532 u108 108),Z88⟩,⟨(R u88 Z1132 88),Z5096,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R Z1869 u108 108),(R Z5613 u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2750,Z6596,Z2750,Z2750⟩⟩,⟨⟨Z340,(R Z4240 u120 120),(R Z7714 u108 108),Z340⟩,⟨Z1375,(R Z5218 u120 120),Z1375,Z1375⟩,⟨(R Z2162 u10 10),(R (R Z5762 u39 39) u103 103),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u63 Z3018 63),(R Z6805 u64 64),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z547,(R (R Z4591 u39 39) u103 103),(R Z7817 u64 64),Z547⟩,⟨(R u93 Z1485 93),(R (R (R Z5332 u39 39) u84 84) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2325 109),Z6006,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3359,(R Z6991 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u16 Z796 16),Z4956,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5476,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2522,Z6382,Z2522,Z2522⟩,⟨Z3718,Z7161,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4124,(R Z7560 u64 64),(R u65 Z127 65)⟩,⟨(R u88 Z1175 88),Z5127,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1950,Z5638,Z1950,Z1950⟩,⟨(R u63 Z2792 63),(R Z6636 u108 108),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z4378,(R Z7731 u64 64),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1401,Z5242,Z1401,Z1401⟩,⟨Z2215,(R (R Z5794 u39 39) u103 103),Z2215,Z2215⟩,⟨(R u60 Z3067 60),Z6839,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4643 u39 39) u103 103),(R Z7839 u64 64),(R u16 Z570 16)⟩,⟨(R u29 Z1502 29),(R Z5363 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2358 109),Z6064,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3528,(R (R Z7021 u64 64) u108 108),Z3528,Z3528⟩⟩,⟨⟨(R Z931 u84 84),Z5007,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1765,Z5510,Z1765,Z1765⟩,⟨(R u113 Z2555 113),(R Z6424 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3762,Z7347,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3859,(R (R Z7382 u64 64) u108 108),(R u65 Z22 65)⟩,⟨Z997,(R Z5043 u120 120),Z997,Z997⟩,⟨Z1828,(R (R Z5560 u39 39) u103 103),Z1828,Z1828⟩,⟨(R u113 Z2613 113),Z6516,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R Z4176 u120 120),Z7618,(R (R Z192 u72 72) u84 84)⟩,⟨(R u93 Z1292 93),(R (R Z5165 u39 39) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2042,Z5675,Z2042,Z2042⟩,⟨(R u113 Z2933 113),Z6692,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u74 Z501 74),Z4475,Z7770,(R u74 Z501 74)⟩,⟨(R u60 Z1423 60),Z5278,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2253,Z5838,Z2253,Z2253⟩,⟨Z3202,Z6869,Z3202,Z3202⟩⟩,⟨⟨Z671,(R (R Z4913 u39 39) u103 103),Z671,Z671⟩,⟨(R u29 Z1555 29),(R Z5397 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u16 Z2448 16),Z6140,(R u16 Z2448 16),(R u16 Z2448 16)⟩,⟨Z3618,Z7119,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3882,Z7513,(R u1 Z42 1)⟩,⟨Z1091,Z5071,Z1091,Z1091⟩,⟨Z1848,Z5593,Z1848,Z1848⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z6560,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z283,Z4220,Z7699,Z283⟩,⟨Z1344,(R (R (R Z5200 u39 39) u84 84) u103 103),Z1344,Z1344⟩,⟨(R u109 Z2115 109),(R (R Z5725 u39 39) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2991,Z6773,Z2991,Z2991⟩⟩,⟨⟨Z531,Z4547,(R Z7800 u108 108),Z531⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5303 u120 120),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2313 109),Z5978,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z6948,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z780 16),(R Z4933 u120 120),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u88 Z1637 88),(R Z5439 u120 120),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2509 113),Z6350,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3671,(R Z7145 u108 108),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4083,Z7540,(R u1 Z92 1)⟩,⟨(R u88 Z1137 88),Z5104,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R Z1920 u103 103),Z5620,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2768,Z6606,Z2768,Z2768⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4258 u84 84),Z7719,(R (R Z349 u72 72) u103 103)⟩,⟨Z1383,Z5226,Z1383,Z1383⟩,⟨Z2179,Z5768,Z2179,Z2179⟩,⟨(R (R Z3047 u124 124) u127 127),Z6812,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z554,(R Z4607 u120 120),(R (R Z7822 u64 64) u108 108),Z554⟩,⟨(R u93 Z1490 93),(R Z5343 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2330 45),Z6014,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3456,(R Z7002 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4969,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1733,(R (R Z5483 u39 39) u103 103),Z1733,Z1733⟩,⟨(R u49 Z2527 49),Z6390,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3726,Z7167,Z3726,Z3726⟩⟩⟩,⟨⟨⟨Z139,Z4135,Z7580,Z139⟩,⟨(R u88 Z1181 88),Z5133,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1956,(R Z5648 u120 120),Z1956,Z1956⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6648 u108 108),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4395,Z7739,(R u74 (R u65 Z440 65) 74)⟩,⟨Z1406,(R (R Z5250 u39 39) u103 103),Z1406,Z1406⟩,⟨Z2232,Z5800,Z2232,Z2232⟩,⟨(R (R u60 Z3074 60) u64 64),Z6846,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z574,Z4655,Z7844,Z574⟩,⟨(R u29 Z1506 29),(R Z5373 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2362 109),(R Z6076 u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3540,Z7027,Z3540,Z3540⟩⟩,⟨⟨Z936,Z5016,Z936,Z936⟩,⟨Z1800,Z5516,Z1800,Z1800⟩,⟨Z2574,Z6432,Z2574,Z2574⟩,⟨Z3769,Z7353,Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3864,(R Z7387 u64 64),(R u65 Z26 65)⟩,⟨Z1004,(R Z5057 u84 84),Z1004,Z1004⟩,⟨Z1832,Z5566,Z1832,Z1832⟩,⟨(R u113 Z2617 113),Z6528,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4195,Z7625,(R u65 Z227 65)⟩,⟨Z1322,(R (R Z5170 u39 39) u103 103),Z1322,Z1322⟩,⟨(R u8 Z2046 8),(R (R (R Z5683 u39 39) u103 103) u120 120),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2946,Z6704,Z2946,Z2946⟩⟩,⟨⟨(R u74 Z505 74),(R Z4499 u120 120),(R Z7777 u108 108),(R u74 Z505 74)⟩,⟨(R u60 Z1428 60),Z5283,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u60 Z2261 60),(R Z5848 u120 120),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3208,(R Z6873 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R Z721 u80 80),(R Z4917 u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5403 u84 84),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2475,Z6150,Z2475,Z2475⟩,⟨Z3633,Z7126,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3886,Z7517,(R u65 Z64 65)⟩,⟨(R Z1116 u24 24),(R (R (R Z5080 u39 39) u84 84) u103 103),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1856,Z5601,Z1856,Z1856⟩,⟨(R u113 Z2713 113),(R Z6574 u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z294 u72 72),Z4226,(R Z7705 u108 108),(R Z294 u72 72)⟩,⟨(R u74 Z1349 74),(R (R Z5204 u84 84) u120 120),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2133,(R (R Z5730 u39 39) u103 103),Z2133,Z2133⟩,⟨(R Z2995 u124 124),Z6793,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z537,(R (R Z4560 u39 39) u103 103),Z7805,Z537⟩,⟨(R u29 Z1470 29),(R Z5317 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2317 109),Z5990,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3333,Z6983,Z3333,Z3333⟩⟩,⟨⟨(R u16 Z784 16),(R Z4941 u84 84),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u88 Z1650 88),Z5449,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2513 113),Z6366,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3677,(R Z7152 u108 108),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4092 u39 39) u103 103),Z7544,(R u1 Z103 1)⟩,⟨Z1148,Z5113,Z1148,Z1148⟩,⟨Z1936,(R (R Z5626 u39 39) u103 103),Z1936,Z1936⟩,⟨Z2778,Z6613,Z2778,Z2778⟩⟩,⟨⟨(R u8 Z354 8),(R (R (R Z4283 u39 39) u84 84) u103 103),Z7723,(R u8 Z354 8)⟩,⟨Z1389,Z5230,Z1389,Z1389⟩,⟨Z2189,Z5777,Z2189,Z2189⟩,⟨(R Z3051 u127 127),Z6831,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z558,(R (R Z4627 u39 39) u103 103),(R Z7828 u108 108),Z558⟩,⟨(R u93 Z1494 93),(R Z5353 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2334 45),Z6022,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3489,Z7011,Z3489,Z3489⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4980,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1749,Z5489,Z1749,Z1749⟩,⟨(R u49 Z2531 49),(R Z6400 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3737,Z7309,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z4147,Z7584,(R u8 Z154 8)⟩,⟨Z1200,Z5146,Z1200,Z1200⟩,⟨Z1963,Z5656,Z1963,Z1963⟩,⟨Z2841,Z6660,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z452 65),Z4427,(R Z7747 u64 64),(R u65 Z452 65)⟩,⟨Z1410,(R Z5254 u120 120),Z1410,Z1410⟩,⟨(R Z2238 u108 108),Z5809,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6850,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z585,(R Z4679 u120 120),(R Z7851 u64 64),Z585⟩,⟨(R u29 Z1510 29),(R Z5377 u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2382,Z6084,Z2382,Z2382⟩,⟨Z3568,Z7032,Z3568,Z3568⟩⟩,⟨⟨Z960,Z5022,Z960,Z960⟩,⟨Z1815,Z5527,Z1815,Z1815⟩,⟨(R u49 Z2579 49),Z6440,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3800,(R Z7363 u108 108),Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3826,Z7371,(R u1 Z5 1)⟩,⟨(R Z984 u84 84),(R (R Z5030 u39 39) u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1821,Z5546,Z1821,Z1821⟩,⟨(R u49 Z2590 49),Z6496,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z165,(R (R Z4159 u39 39) u103 103),Z7591,Z165⟩,⟨(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120),(R Z5153 u120 120),(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120)⟩,⟨Z1969,(R (R Z5664 u39 39) u103 103),Z1969,Z1969⟩,⟨(R (R Z2865 u24 24) u64 64),Z6676,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u74 Z492 74),Z4444,(R (R Z7753 u64 64) u108 108),(R u74 Z492 74)⟩,⟨Z1415,Z5261,Z1415,Z1415⟩,⟨Z2244,(R (R Z5821 u39 39) u103 103),Z2244,Z2244⟩,⟨(R (R Z3180 u61 61) u64 64),Z6859,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4905 u84 84),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1532 93),(R Z5385 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2395 45),Z6114,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3579,Z7064,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3875,Z7492,(R u65 Z32 65)⟩,⟨(R u29 Z1056 29),Z5063,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1837,(R Z5573 u120 120),Z1837,Z1837⟩,⟨Z2647,(R Z6542 u108 108),Z2647,Z2647⟩⟩,⟨⟨Z247,Z4207,Z7689,Z247⟩,⟨(R Z1333 u10 10),Z5185,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2067,(R Z5698 u120 120),Z2067,Z2067⟩,⟨(R u60 Z2962 60),Z6729,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u74 Z510 74),(R (R Z4524 u39 39) u103 103),Z7784,(R u74 Z510 74)⟩,⟨Z1440,(R (R Z5290 u39 39) u103 103),Z1440,Z1440⟩,⟨(R u45 Z2299 45),Z5956,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6896,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z771 u80 80),Z4924,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1581 93),Z5424,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6168 u64 64),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3644,Z7134,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4058 u84 84),Z7523,(R u74 (R u65 Z69 65) 74)⟩,⟨(R u88 Z1122 88),Z5089,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R Z1866 u108 108),(R (R Z5609 u39 39) u103 103),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2734,Z6584,Z2734,Z2734⟩⟩,⟨⟨(R Z299 u72 72),Z4234,Z7710,(R Z299 u72 72)⟩,⟨Z1360,Z5215,Z1360,Z1360⟩,⟨(R Z2159 u10 10),Z5754,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6800,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z544,(R Z4576 u120 120),Z7813,Z544⟩,⟨(R u29 Z1477 29),(R (R Z5323 u84 84) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2322 109),Z6000,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3351,Z6988,Z3351,Z3351⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),(R Z4947 u84 84),(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5473 u39 39) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2518 113),(R Z6376 u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3713,Z7158,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4114,Z7554,(R u65 Z118 65)⟩,⟨(R Z1171 u24 24),Z5122,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1946,Z5633,Z1946,Z1946⟩,⟨(R Z2784 u120 120),(R Z6630 u108 108),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(R (R Z4338 u39 39) u103 103),Z7728,(R u16 (R u8 Z362 8) 16)⟩,⟨Z1395,(R (R Z5239 u39 39) u103 103),Z1395,Z1395⟩,⟨Z2210,(R (R Z5790 u39 39) u103 103),Z2210,Z2210⟩,⟨(R u60 Z3061 60),Z6836,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z563,(R (R (R Z4635 u39 39) u103 103) u120 120),Z7835,Z563⟩,⟨(R u93 Z1499 93),(R Z5358 u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2339 45),Z6052,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3505,(R Z7017 u108 108),Z3505,Z3505⟩⟩,⟨⟨Z907,(R (R Z4994 u39 39) u103 103),Z907,Z907⟩,⟨Z1761,(R Z5499 u120 120),Z1761,Z1761⟩,⟨(R u113 Z2552 113),Z6418,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3759,Z7321,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R Z7377 u108 108),(R u65 Z19 65)⟩,⟨Z991,Z5036,Z991,Z991⟩,⟨Z1825,Z5554,Z1825,Z1825⟩,⟨(R u113 Z2604 113),Z6510,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z189 u72 72),Z4168,Z7608,(R Z189 u72 72)⟩,⟨(R u93 Z1281 93),Z5160,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1975,(R (R Z5672 u39 39) u103 103),Z1975,Z1975⟩,⟨(R u113 Z2921 113),Z6684,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u74 Z498 74),Z4462,(R Z7758 u64 64),(R u74 Z498 74)⟩,⟨(R u60 Z1420 60),Z5266,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2250 60),(R (R (R Z5828 u39 39) u103 103) u120 120),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3196,(R Z6866 u108 108),Z3196,Z3196⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4910,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1536 93),(R (R (R Z5392 u39 39) u84 84) u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2421 109),Z6132,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3613,Z7087,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3879,Z7496,(R u1 Z38 1)⟩,⟨(R u93 Z1082 93),Z5067,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1842,Z5588,Z1842,Z1842⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z6550,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z267,Z4215,Z7694,Z267⟩,⟨(R u74 Z1341 74),(R Z5196 u84 84),(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R (R Z2082 u72 72) u120 120),Z5718,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2982,Z6743,Z2982,Z2982⟩⟩,⟨⟨Z519,Z4534,(R Z7797 u108 108),Z519⟩,⟨(R (R Z1461 u84 84) u124 124),Z5296,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2305 45),Z5968,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),Z6927,(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z776,Z4930,Z776,Z776⟩,⟨(R u93 Z1593 93),(R (R Z5435 u39 39) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2506 113),Z6272,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3654,Z7141,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4074,Z7533,(R u1 Z89 1)⟩,⟨(R u88 Z1133 88),Z5097,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R Z1870 u108 108),Z5615,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2754,(R Z6600 u64 64),Z2754,Z2754⟩⟩,⟨⟨Z343,Z4247,(R Z7715 u108 108),Z343⟩,⟨Z1380,Z5220,Z1380,Z1380⟩,⟨Z2170,(R (R Z5763 u39 39) u103 103),Z2170,Z2170⟩,⟨Z3041,Z6807,Z3041,Z3041⟩⟩,⟨⟨Z548,(R (R Z4592 u39 39) u103 103),(R Z7819 u108 108),Z548⟩,⟨(R u93 Z1486 93),(R Z5335 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2326 109),Z6008,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3395,Z6992,Z3395,Z3395⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R (R Z4958 u39 39) u103 103),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5479,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2523 49),Z6384,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3719,(R Z7162 u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4126 u84 84),(R Z7565 u64 64),(R u65 Z128 65)⟩,⟨(R u88 Z1177 88),Z5128,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1951,(R Z5639 u120 120),Z1951,Z1951⟩,⟨(R u63 Z2796 63),(R Z6638 u108 108),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(R (R Z4390 u39 39) u103 103),(R Z7732 u64 64),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1402,(R Z5243 u120 120),Z1402,Z1402⟩,⟨Z2229,Z5796,Z2229,Z2229⟩,⟨(R u60 Z3068 60),Z6840,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z4644 u39 39) u103 103),Z7840,(R u16 Z571 16)⟩,⟨(R u29 Z1503 29),(R (R (R Z5365 u39 39) u84 84) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2359 109),Z6068,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3530,Z7022,Z3530,Z3530⟩⟩,⟨⟨(R Z932 u84 84),Z5012,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1788 u39 39),Z5511,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2556 113),Z6426,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3763,Z7349,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3860,Z7383,(R u65 Z23 65)⟩,⟨Z998,(R Z5047 u120 120),Z998,Z998⟩,⟨Z1829,(R (R Z5561 u39 39) u103 103),Z1829,Z1829⟩,⟨(R u113 Z2614 113),Z6518,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z4183,Z7619,(R (R Z193 u72 72) u84 84)⟩,⟨(R u93 Z1293 93),(R (R Z5166 u39 39) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u8 Z2043 8),(R (R Z5680 u39 39) u103 103),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u113 Z2934 113),Z6694,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u74 Z502 74),(R (R Z4483 u39 39) u103 103),Z7772,(R u74 Z502 74)⟩,⟨Z1424,Z5279,Z1424,Z1424⟩,⟨(R u60 Z2254 60),(R Z5839 u120 120),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3205,Z6870,Z3205,Z3205⟩⟩,⟨⟨(R Z696 u10 10),Z4914,(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5398 u84 84),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u16 Z2453 16),(R Z6144 u108 108),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3619,(R Z7121 u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,Z7514,(R u1 Z45 1)⟩,⟨Z1095,(R Z5075 u84 84),Z1095,Z1095⟩,⟨Z1850,Z5596,Z1850,Z1850⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z6564,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z290,(R (R Z4222 u39 39) u103 103),Z7700,Z290⟩,⟨(R u74 Z1345 74),(R Z5201 u84 84),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u109 Z2116 109),(R (R Z5726 u39 39) u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2992,Z6775,Z2992,Z2992⟩⟩,⟨⟨Z534,Z4553,(R Z7801 u108 108),Z534⟩,⟨(R (R Z1465 u84 84) u124 124),Z5305,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2314 109),Z5980,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3318,Z6951,Z3318,Z3318⟩⟩,⟨⟨(R u16 Z781 16),Z4935,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u88 Z1641 88),Z5441,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2510 113),Z6352,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3672,Z7146,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4086,Z7541,(R u1 Z100 1)⟩,⟨Z1138,(R (R Z5107 u39 39) u103 103),Z1138,Z1138⟩,⟨Z1924,(R Z5621 u120 120),Z1924,Z1924⟩,⟨Z2769,Z6608,Z2769,Z2769⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4266 u84 84),Z7720,(R (R Z350 u72 72) u103 103)⟩,⟨Z1384,(R (R Z5227 u39 39) u103 103),Z1384,Z1384⟩,⟨(R u74 Z2180 74),(R Z5770 u120 120),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R (R Z3048 u124 124) u127 127),Z6813,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z555,(R Z4608 u120 120),(R Z7824 u108 108),Z555⟩,⟨(R u93 Z1491 93),(R Z5345 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2331 45),Z6016,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3463,Z7003,Z3463,Z3463⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4971 u39 39) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1734,(R (R (R Z5484 u39 39) u103 103) u120 120),Z1734,Z1734⟩,⟨(R u49 Z2528 49),Z6394,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3729,Z7168,Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z141,Z4136,(R Z7581 u108 108),Z141⟩,⟨(R u88 Z1182 88),(R (R Z5140 u39 39) u103 103),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1957,Z5653,Z1957,Z1957⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R Z6652 u64 64) u108 108),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4408 u120 120),(R Z7741 u108 108),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1407,Z5251,Z1407,Z1407⟩,⟨Z2235,Z5802,Z2235,Z2235⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z6847 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4659 u120 120),Z7846,(R u16 Z582 16)⟩,⟨(R u29 Z1507 29),(R (R (R Z5374 u39 39) u84 84) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2363 109),Z6078,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3563,Z7028,Z3563,Z3563⟩⟩,⟨⟨Z941,(R Z5017 u120 120),Z941,Z941⟩,⟨Z1811,Z5521,Z1811,Z1811⟩,⟨Z2575,Z6434,Z2575,Z2575⟩,⟨Z3793,Z7356,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3866,Z7390,(R u65 Z27 65)⟩,⟨Z1005,Z5058,Z1005,Z1005⟩,⟨Z1833,Z5567,Z1833,Z1833⟩,⟨Z2628,(R Z6532 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z232 65),Z4196,(R Z7626 u64 64),(R u65 Z232 65)⟩,⟨(R Z1328 u10 10),Z5176,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2047,Z5688,Z2047,Z2047⟩,⟨(R u60 Z2947 60),(R Z6708 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u74 Z506 74),Z4515,(R Z7778 u108 108),(R u74 Z506 74)⟩,⟨(R u60 Z1429 60),(R (R Z5285 u39 39) u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 Z2262 60),(R Z5853 u120 120),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3209,Z6876,Z3209,Z3209⟩⟩,⟨⟨Z724,Z4919,Z724,Z724⟩,⟨(R u29 Z1567 29),(R (R Z5404 u84 84) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2482 u108 108),Z6154,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3635,(R Z7127 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4051,Z7518,(R u65 Z65 65)⟩,⟨(R Z1117 u24 24),(R Z5082 u84 84),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1857,Z5603,Z1857,Z1857⟩,⟨(R u113 Z2714 113),(R Z6576 u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z295 u72 72),Z4227,Z7706,(R Z295 u72 72)⟩,⟨(R u74 Z1350 74),(R Z5206 u84 84),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2136,(R Z5734 u120 120),Z2136,Z2136⟩,⟨(R Z2996 u124 124),Z6795,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z539,Z4563,Z7806,Z539⟩,⟨(R u29 Z1471 29),(R Z5318 u84 84),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2318 109),Z5992,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3335,Z6984,Z3335,Z3335⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R Z4942 u84 84),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R Z1655 u80 80),Z5454,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2514 113),Z6368,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3707,(R Z7154 u108 108),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4095,(R Z7545 u64 64),(R u1 Z104 1)⟩,⟨Z1161,Z5116,Z1161,Z1161⟩,⟨Z1937,(R (R Z5627 u39 39) u103 103),Z1937,Z1937⟩,⟨Z2780,Z6616,Z2780,Z2780⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),(R (R (R Z4284 u39 39) u84 84) u103 103),Z7724,(R u16 (R u8 Z355 8) 16)⟩,⟨Z1390,Z5233,Z1390,Z1390⟩,⟨Z2197,(R Z5779 u120 120),Z2197,Z2197⟩,⟨(R u60 Z3054 60),(R Z6832 u108 108),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z559,(R (R Z4630 u39 39) u103 103),(R Z7830 u108 108),Z559⟩,⟨(R u93 Z1495 93),(R Z5354 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2335 45),Z6024,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3495,Z7013,Z3495,Z3495⟩⟩,⟨⟨Z894,Z4981,Z894,Z894⟩,⟨Z1750,(R Z5490 u120 120),Z1750,Z1750⟩,⟨(R u49 Z2532 49),Z6406,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3738,Z7311,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4148,Z7585,(R u8 Z158 8)⟩,⟨(R u88 Z1229 88),Z5148,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1964,Z5657,Z1964,Z1964⟩,⟨Z2843,Z6664,Z2843,Z2843⟩⟩,⟨⟨(R u74 Z486 74),Z4435,(R Z7748 u108 108),(R u74 Z486 74)⟩,⟨Z1411,Z5256,Z1411,Z1411⟩,⟨(R Z2239 u108 108),(R Z5812 u120 120),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6854,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u74 Z593 74),Z4687,(R Z7852 u64 64),(R u74 Z593 74)⟩,⟨(R u93 Z1527 93),(R (R Z5378 u84 84) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2383 45),Z6088,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3570,(R Z7033 u64 64),Z3570,Z3570⟩⟩,⟨⟨Z962,Z5024,Z962,Z962⟩,⟨(R Z1817 u103 103),(R (R Z5534 u39 39) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2586 49),Z6442,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3810,Z7364,Z3810,Z3810⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3827,Z7373,(R u1 Z9 1)⟩,⟨(R Z985 u84 84),(R (R Z5031 u39 39) u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1822,(R Z5547 u120 120),Z1822,Z1822⟩,⟨(R u49 Z2591 49),Z6500,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z176,(R (R Z4160 u39 39) u103 103),(R Z7598 u108 108),Z176⟩,⟨(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120),Z5155,(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120)⟩,⟨Z1971,Z5665,Z1971,Z1971⟩,⟨(R (R Z2866 u24 24) u64 64),Z6678,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u74 Z495 74),Z4447,Z7754,(R u74 Z495 74)⟩,⟨Z1416,Z5262,Z1416,Z1416⟩,⟨(R u60 Z2245 60),(R (R Z5823 u39 39) u103 103),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R Z3181 u61 61) u64 64),Z6861,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4906,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1533 93),(R (R Z5386 u84 84) u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6118,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3585,Z7066,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3876,Z7493,(R u65 Z34 65)⟩,⟨(R u93 Z1070 93),Z5064,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1838,Z5579,Z1838,Z1838⟩,⟨(R u60 Z2648 60),(R Z6544 u108 108),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u8 Z261 8),Z4210,(R Z7690 u108 108),(R u8 Z261 8)⟩,⟨Z1335,(R Z5188 u120 120),Z1335,Z1335⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z5700,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2965,Z6734,Z2965,Z2965⟩⟩,⟨⟨(R u74 Z511 74),Z4526,Z7785,(R u74 Z511 74)⟩,⟨Z1442,Z5292,Z1442,Z1442⟩,⟨(R u45 Z2301 45),Z5958,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z6897,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R Z772 u80 80),Z4926,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1582 93),Z5426,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6240,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3647,Z7137,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4060 u84 84),Z7525,(R u74 (R u65 Z70 65) 74)⟩,⟨(R u88 Z1124 88),Z5093,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1867,Z5610,Z1867,Z1867⟩,⟨Z2748,Z6588,Z2748,Z2748⟩⟩,⟨⟨Z300,(R Z4238 u120 120),(R Z7712 u108 108),Z300⟩,⟨Z1368,Z5216,Z1368,Z1368⟩,⟨(R Z2160 u10 10),Z5756,(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6801,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z545,Z4583,(R Z7814 u64 64),Z545⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5325 u84 84),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2323 109),(R Z6002 u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3352,Z6989,Z3352,Z3352⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R (R Z4948 u84 84) u120 120),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5474,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2519 113),Z6378,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3715,Z7159,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4122,(R Z7556 u64 64),(R u65 Z125 65)⟩,⟨(R Z1172 u24 24),(R Z5123 u120 120),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1947,(R Z5634 u120 120),Z1947,Z1947⟩,⟨(R Z2786 u120 120),(R Z6632 u108 108),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),(R (R Z4339 u39 39) u103 103),(R Z7729 u64 64),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1396,Z5240,Z1396,Z1396⟩,⟨Z2211,(R (R Z5791 u39 39) u103 103),Z2211,Z2211⟩,⟨(R u60 Z3062 60),Z6837,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z564,(R (R (R Z4636 u39 39) u103 103) u120 120),(R Z7836 u64 64),Z564⟩,⟨Z1500,(R (R Z5359 u84 84) u120 120),Z1500,Z1500⟩,⟨(R u109 Z2356 109),Z6058,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3506,(R Z7019 u108 108),Z3506,Z3506⟩⟩,⟨⟨Z908,Z4997,Z908,Z908⟩,⟨Z1762,Z5501,Z1762,Z1762⟩,⟨(R u113 Z2553 113),Z6420,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3760,(R Z7331 u64 64),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R Z7379 u108 108),(R u65 Z20 65)⟩,⟨Z992,(R Z5038 u120 120),Z992,Z992⟩,⟨Z1826,Z5557,Z1826,Z1826⟩,⟨(R u113 Z2605 113),Z6512,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z4170,(R Z7612 u108 108),(R (R Z190 u72 72) u84 84)⟩,⟨(R u93 Z1286 93),(R Z5161 u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2030,Z5673,Z2030,Z2030⟩,⟨(R u113 Z2927 113),(R Z6688 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u74 Z499 74),Z4464,Z7761,(R u74 Z499 74)⟩,⟨Z1421,(R (R Z5269 u39 39) u103 103),Z1421,Z1421⟩,⟨Z2251,(R (R Z5830 u39 39) u103 103),Z2251,Z2251⟩,⟨Z3197,(R Z6867 u108 108),Z3197,Z3197⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4911,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1553,(R (R (R (R Z5393 u39 39) u84 84) u103 103) u120 120),Z1553,Z1553⟩,⟨(R (R Z2433 u103 103) u127 127),Z6136,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3614,Z7089,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3880,Z7498,(R u1 Z39 1)⟩,⟨(R u93 Z1083 93),Z5068,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1845,Z5591,Z1845,Z1845⟩,⟨(R (R Z2677 u84 84) u120 120),Z6552,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z281,Z4218,Z7697,Z281⟩,⟨Z1342,(R Z5197 u84 84),Z1342,Z1342⟩,⟨(R u45 Z2084 45),(R Z5721 u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2989,Z6744,Z2989,Z2989⟩⟩,⟨⟨Z522,(R Z4538 u120 120),(R Z7798 u108 108),Z522⟩,⟨(R Z1462 u124 124),Z5298,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2306 45),Z5974,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3313 u124 124) u127 127),Z6930,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z778 16),Z4931,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1606,Z5436,Z1606,Z1606⟩,⟨(R u113 Z2507 113),Z6274,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3656,Z7142,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4078,Z7536,(R u1 Z90 1)⟩,⟨(R u88 Z1134 88),(R Z5098 u120 120),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u109 Z1905 109),(R (R Z5617 u39 39) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2755,(R Z6602 u108 108),Z2755,Z2755⟩⟩,⟨⟨(R Z347 u72 72),Z4248,(R Z7716 u108 108),(R Z347 u72 72)⟩,⟨Z1381,Z5222,Z1381,Z1381⟩,⟨(R u74 Z2171 74),(R (R (R Z5764 u39 39) u103 103) u120 120),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3045,Z6810,Z3045,Z3045⟩⟩,⟨⟨Z550,Z4593,(R Z7820 u108 108),Z550⟩,⟨(R u93 Z1488 93),(R Z5340 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2328 109),Z6010,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3422,(R Z6994 u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4959,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1712,(R (R Z5481 u39 39) u103 103),Z1712,Z1712⟩,⟨(R u49 Z2525 49),Z6386,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3722,Z7165,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4128 u84 84),(R Z7566 u64 64),(R u65 Z129 65)⟩,⟨(R u88 Z1179 88),(R (R Z5130 u39 39) u103 103),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1953,(R Z5643 u120 120),Z1953,Z1953⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z6640 u108 108),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),(R (R Z4391 u39 39) u103 103),(R Z7734 u108 108),(R (R u8 Z376 8) u24 24)⟩,⟨Z1403,Z5245,Z1403,Z1403⟩,⟨Z2230,Z5797,Z2230,Z2230⟩,⟨(R u60 Z3072 60),(R Z6841 u108 108),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u16 Z572 16),Z4651,(R Z7841 u64 64),(R u16 Z572 16)⟩,⟨(R u29 Z1504 29),(R Z5366 u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2360 109),Z6072,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3531,Z7024,Z3531,Z3531⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z5013 u39 39) u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1789,(R (R Z5513 u39 39) u103 103),Z1789,Z1789⟩,⟨(R u113 Z2557 113),Z6428,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3765,Z7351,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3861,Z7384,(R u65 Z24 65)⟩,⟨Z999,Z5049,Z999,Z999⟩,⟨Z1830,(R (R (R Z5562 u39 39) u103 103) u120 120),Z1830,Z1830⟩,⟨(R u113 Z2615 113),Z6520,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4190 u84 84),Z7620,(R u65 Z221 65)⟩,⟨Z1304,(R (R Z5167 u39 39) u103 103),Z1304,Z1304⟩,⟨Z2044,(R (R Z5681 u39 39) u103 103),Z2044,Z2044⟩,⟨(R u113 Z2939 113),Z6696,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u74 Z503 74),Z4487,Z7774,(R u74 Z503 74)⟩,⟨(R u60 Z1426 60),Z5280,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2256 60),(R Z5843 u120 120),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3206,Z6871,Z3206,Z3206⟩⟩,⟨⟨(R u74 Z714 74),Z4915,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u29 Z1564 29),(R (R Z5399 u84 84) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2456 u64 64),Z6146,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3620,Z7122,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3884,(R Z7515 u108 108),(R u65 Z62 65)⟩,⟨Z1102,(R Z5077 u84 84),Z1102,Z1102⟩,⟨Z1851,Z5599,Z1851,Z1851⟩,⟨(R u49 Z2682 49),(R Z6568 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z291,(R (R Z4223 u39 39) u103 103),Z7701,Z291⟩,⟨(R u74 Z1347 74),(R Z5202 u84 84),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u109 Z2121 109),(R (R Z5727 u39 39) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2993 u124 124),Z6777,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z535,Z4556,Z7803,Z535⟩,⟨(R u29 Z1468 29),(R Z5308 u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2315 109),Z5986,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3325,Z6966,Z3325,Z3325⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R Z4937 u84 84),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u88 Z1643 88),Z5447,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2511 113),Z6358,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3674,Z7148,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4087,Z7542,(R u1 Z101 1)⟩,⟨Z1140,Z5110,Z1140,Z1140⟩,⟨Z1930,Z5623,Z1930,Z1930⟩,⟨Z2770,Z6610,Z2770,Z2770⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4280 u84 84),Z7721,(R (R Z351 u72 72) u103 103)⟩,⟨Z1385,Z5228,Z1385,Z1385⟩,⟨(R u74 Z2182 74),Z5772,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R Z3049 u124 124),Z6815,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z556,Z4615,(R Z7825 u108 108),Z556⟩,⟨(R u93 Z1492 93),(R Z5347 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2332 45),Z6018,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3465,Z7007,Z3465,Z3465⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4974,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1735,(R (R Z5486 u39 39) u103 103),Z1735,Z1735⟩,⟨(R u49 Z2529 49),Z6396,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3733,(R Z7169 u64 64),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),Z4143,Z7582,(R u8 Z147 8)⟩,⟨(R u88 Z1184 88),Z5141,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1960,Z5654,Z1960,Z1960⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6654,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4422,Z7742,(R u65 Z446 65)⟩,⟨Z1408,Z5252,Z1408,Z1408⟩,⟨(R Z2236 u108 108),(R Z5803 u120 120),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R u60 Z3077 60) u64 64),Z6848,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u16 Z583 16),Z4666,(R Z7847 u64 64),(R u16 Z583 16)⟩,⟨(R u29 Z1508 29),(R Z5375 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2364 109),Z6080,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3564,Z7029,Z3564,Z3564⟩⟩,⟨⟨Z957,Z5019,Z957,Z957⟩,⟨(R Z1813 u103 103),Z5525,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2576 49),Z6436,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3794,(R Z7361 u64 64),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3868,(R Z7396 u64 64),(R u65 Z28 65)⟩,⟨Z1009,Z5059,Z1009,Z1009⟩,⟨Z1834,(R Z5568 u120 120),Z1834,Z1834⟩,⟨(R u60 Z2642 60),Z6534,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R u65 Z233 65),Z4198,Z7628,(R u65 Z233 65)⟩,⟨Z1329,Z5178,Z1329,Z1329⟩,⟨(R u8 Z2048 8),Z5691,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u60 Z2949 60),(R Z6712 u64 64),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u74 Z507 74),Z4518,(R Z7779 u108 108),(R u74 Z507 74)⟩,⟨(R u60 Z1432 60),(R (R Z5286 u39 39) u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2264,Z5855,Z2264,Z2264⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6877 u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4921 u84 84),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5408 u84 84) u120 120),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6156,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3637,Z7128,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4052,Z7519,(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z1118 u24 24),(R Z5083 u84 84),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1860,(R Z5604 u120 120),Z1860,Z1860⟩,⟨(R u113 Z2719 113),Z6578,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z296 u72 72),Z4228,Z7707,(R Z296 u72 72)⟩,⟨(R u74 Z1352 74),Z5209,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2150,Z5736,Z2150,Z2150⟩,⟨(R Z2998 u124 124),Z6797,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z541,Z4564,Z7808,Z541⟩,⟨(R u29 Z1473 29),(R (R (R Z5319 u39 39) u84 84) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2319 109),Z5994,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3337,(R Z6985 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R Z4943 u84 84),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5465 u39 39) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2515 113),Z6370,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3708,(R Z7155 u108 108),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4099,(R Z7546 u108 108),(R u65 Z115 65)⟩,⟨Z1167,(R (R Z5119 u39 39) u103 103),Z1167,Z1167⟩,⟨Z1940,(R (R (R Z5628 u39 39) u103 103) u120 120),Z1940,Z1940⟩,⟨(R Z2781 u120 120),Z6620,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u8 Z357 8),(R Z4291 u84 84),Z7725,(R u8 Z357 8)⟩,⟨Z1391,Z5235,Z1391,Z1391⟩,⟨Z2198,Z5781,Z2198,Z2198⟩,⟨(R u60 Z3055 60),Z6833,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z560,(R (R Z4631 u39 39) u103 103),(R (R Z7831 u64 64) u108 108),Z560⟩,⟨(R u93 Z1496 93),(R (R (R Z5355 u39 39) u84 84) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2336 45),(R Z6028 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3498,Z7014,Z3498,Z3498⟩⟩,⟨⟨Z901,(R (R Z4983 u39 39) u103 103),Z901,Z901⟩,⟨Z1751,Z5492,Z1751,Z1751⟩,⟨(R u113 Z2549 113),Z6408,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3739,Z7312,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4151,Z7586,(R u8 Z159 8)⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),(R (R Z5149 u39 39) u103 103),(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨Z1966,Z5658,Z1966,Z1966⟩,⟨Z2846,Z6668,Z2846,Z2846⟩⟩,⟨⟨(R u74 Z488 74),(R (R Z4439 u39 39) u103 103),(R Z7749 u108 108),(R u74 Z488 74)⟩,⟨Z1412,Z5258,Z1412,Z1412⟩,⟨(R Z2240 u108 108),(R (R Z5817 u39 39) u103 103),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6856 u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u74 Z594 74),Z4703,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u93 Z1528 93),(R Z5380 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6092,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3572,(R Z7036 u64 64),Z3572,Z3572⟩⟩,⟨⟨Z979,(R Z5025 u120 120),Z979,Z979⟩,⟨Z1818,Z5540,Z1818,Z1818⟩,⟨(R u49 Z2587 49),Z6444,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3813,Z7367,Z3813,Z3813⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3828,Z7375,(R u1 Z11 1)⟩,⟨(R Z986 u84 84),(R (R (R Z5032 u39 39) u103 103) u120 120),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1823,(R (R Z5551 u39 39) u103 103),Z1823,Z1823⟩,⟨(R u113 Z2602 113),Z6504,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z182,Z4163,Z7599,Z182⟩,⟨Z1254,(R (R Z5157 u39 39) u103 103),Z1254,Z1254⟩,⟨Z1972,Z5666,Z1972,Z1972⟩,⟨Z2893,Z6680,Z2893,Z2893⟩⟩,⟨⟨(R u74 Z496 74),Z4451,Z7756,(R u74 Z496 74)⟩,⟨(R u60 Z1417 60),Z5263,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2246,(R (R (R Z5824 u39 39) u103 103) u120 120),Z2246,Z2246⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z6863 u108 108),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4907,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1534 93),(R Z5388 u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2409 109),Z6120,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3589,Z7084,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z35,Z3877,(R Z7494 u108 108),Z35⟩,⟨(R u93 Z1076 93),(R (R Z5065 u39 39) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1839,(R Z5582 u120 120),Z1839,Z1839⟩,⟨Z2651,Z6546,Z2651,Z2651⟩⟩,⟨⟨(R u8 Z262 8),Z4211,Z7691,(R u8 Z262 8)⟩,⟨(R u74 Z1336 74),(R Z5194 u84 84),(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R Z5709 u39 39) u103 103),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2978,Z6737,Z2978,Z2978⟩⟩,⟨⟨Z512,Z4527,Z7788,Z512⟩,⟨Z1445,Z5293,Z1445,Z1445⟩,⟨(R u45 Z2302 45),Z5960,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3306,Z6923,Z3306,Z3306⟩⟩,⟨⟨(R Z773 u80 80),Z4928,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1590 93),Z5433,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2497 49),Z6260,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3649,(R Z7138 u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4066,Z7531,(R u65 Z71 65)⟩,⟨(R u88 Z1125 88),(R (R Z5094 u39 39) u103 103),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R Z1868 u108 108),Z5611,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2749,Z6592,Z2749,Z2749⟩⟩,⟨⟨(R u8 Z308 8),(R Z4239 u120 120),(R Z7713 u108 108),(R u8 Z308 8)⟩,⟨Z1369,Z5217,Z1369,Z1369⟩,⟨(R Z2161 u10 10),Z5759,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R u60 Z3009 60),Z6803,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z546,Z4584,Z7815,Z546⟩,⟨(R u93 Z1484 93),(R Z5330 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2324 109),(R Z6004 u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3357,Z6990,Z3357,Z3357⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4954,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5475,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2521 113),Z6380,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3716,Z7160,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4123,Z7559,(R u65 Z126 65)⟩,⟨(R Z1173 u24 24),Z5125,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1948,Z5636,Z1948,Z1948⟩,⟨Z2787,(R Z6634 u108 108),Z2787,Z2787⟩⟩,⟨⟨(R u8 Z366 8),Z4374,Z7730,(R u8 Z366 8)⟩,⟨Z1400,Z5241,Z1400,Z1400⟩,⟨Z2212,(R (R (R Z5792 u39 39) u103 103) u120 120),Z2212,Z2212⟩,⟨(R u60 Z3066 60),(R Z6838 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z565,(R (R Z4642 u39 39) u103 103),Z7838,Z565⟩,⟨(R u29 Z1501 29),(R Z5361 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2357 109),Z6060,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3527,(R Z7020 u108 108),Z3527,Z3527⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z5004 u39 39) u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1763,(R Z5504 u120 120),Z1763,Z1763⟩,⟨(R u113 Z2554 113),(R Z6422 u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3761,Z7344,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3858,(R Z7381 u108 108),(R u65 Z21 65)⟩,⟨Z993,Z5042,Z993,Z993⟩,⟨Z1827,(R (R Z5559 u39 39) u103 103),Z1827,Z1827⟩,⟨(R u113 Z2612 113),Z6514,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4174 u120 120),(R Z7616 u108 108),(R Z191 u84 84)⟩,⟨(R u93 Z1287 93),Z5163,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2041,Z5674,Z2041,Z2041⟩,⟨(R u113 Z2928 113),Z6690,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u74 Z500 74),Z4471,(R Z7769 u108 108),(R u74 Z500 74)⟩,⟨(R u60 Z1422 60),(R (R Z5277 u39 39) u103 103),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u60 Z2252 60),(R (R (R Z5833 u39 39) u103 103) u120 120),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3199,(R (R Z6868 u64 64) u108 108),Z3199,Z3199⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4912,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1554 29),(R (R (R Z5395 u39 39) u84 84) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2435,Z6138,Z2435,Z2435⟩,⟨Z3615,Z7118,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,(R Z7500 u64 64),(R u1 Z41 1)⟩,⟨(R u93 Z1088 93),(R Z5069 u120 120),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1847,Z5592,Z1847,Z1847⟩,⟨(R (R Z2678 u84 84) u124 124),Z6556,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z282,Z4219,(R Z7698 u108 108),Z282⟩,⟨(R u74 Z1343 74),(R Z5199 u84 84),(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u109 Z2110 109),Z5723,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2990,Z6746,Z2990,Z2990⟩⟩,⟨⟨Z525,(R Z4539 u120 120),(R Z7799 u108 108),Z525⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5299 u120 120),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R (R u45 Z2312 45) u61 61),Z5976,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R (R Z3314 u120 120) u127 127),(R Z6931 u64 64),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4932,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5438,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2508 113),(R Z6292 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3658,Z7143,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4079,(R Z7539 u108 108),(R u1 Z91 1)⟩,⟨(R u88 Z1135 88),Z5100,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u109 Z1906 109),Z5618,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2757,(R Z6604 u108 108),Z2757,Z2757⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4254 u84 84),Z7718,(R (R Z348 u72 72) u103 103)⟩,⟨Z1382,Z5223,Z1382,Z1382⟩,⟨(R u74 Z2172 74),(R (R Z5766 u39 39) u103 103),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6811 u108 108),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z551,Z4595,(R Z7821 u108 108),Z551⟩,⟨(R u93 Z1489 93),(R Z5342 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2329,Z6012,Z2329,Z2329⟩,⟨Z3427,Z6995,Z3427,Z3427⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4961,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1723,(R (R Z5482 u39 39) u103 103),Z1723,Z1723⟩,⟨(R u49 Z2526 49),Z6388,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3724,(R Z7166 u64 64),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4134,Z7579,(R u65 Z130 65)⟩,⟨(R u88 Z1180 88),Z5132,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1954,Z5645,Z1954,Z1954⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z6644 u108 108),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z4392 u39 39) u103 103),Z7735,(R u74 (R u65 Z434 65) 74)⟩,⟨Z1404,Z5247,Z1404,Z1404⟩,⟨Z2231,(R Z5798 u120 120),Z2231,Z2231⟩,⟨(R (R u60 Z3073 60) u64 64),Z6842,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z573,Z4652,(R Z7842 u64 64),Z573⟩,⟨(R u29 Z1505 29),(R (R Z5369 u84 84) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2361 109),(R Z6074 u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3536,(R Z7026 u64 64),Z3536,Z3536⟩⟩,⟨⟨Z934,Z5014,Z934,Z934⟩,⟨Z1799,Z5515,Z1799,Z1799⟩,⟨(R u113 Z2558 113),Z6430,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3767,(R Z7352 u64 64),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3863,Z7386,(R u65 Z25 65)⟩,⟨Z1003,(R Z5052 u120 120),Z1003,Z1003⟩,⟨Z1831,(R (R Z5564 u39 39) u103 103),Z1831,Z1831⟩,⟨(R u113 Z2616 113),Z6524,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4194,Z7624,(R u65 Z226 65)⟩,⟨Z1307,(R (R (R Z5168 u39 39) u103 103) u120 120),Z1307,Z1307⟩,⟨(R u8 Z2045 8),(R (R Z5682 u39 39) u103 103),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2942,(R Z6700 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u74 Z504 74),Z4492,(R Z7776 u108 108),(R u74 Z504 74)⟩,⟨Z1427,(R Z5281 u120 120),Z1427,Z1427⟩,⟨(R u60 Z2258 60),Z5845,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3207,Z6872,Z3207,Z3207⟩⟩,⟨⟨(R u74 Z715 74),Z4916,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u29 Z1565 29),(R Z5401 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2469,Z6148,Z2469,Z2469⟩,⟨Z3632,Z7125,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3885,Z7516,(R u74 (R u65 Z63 65) 74)⟩,⟨Z1114,(R Z5079 u84 84),Z1114,Z1114⟩,⟨Z1854,(R (R Z5600 u39 39) u103 103),Z1854,Z1854⟩,⟨(R u113 Z2708 113),Z6572,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z293,(R (R Z4224 u39 39) u103 103),Z7702,Z293⟩,⟨Z1348,(R Z5203 u84 84),Z1348,Z1348⟩,⟨(R u109 Z2122 109),(R (R (R Z5728 u39 39) u103 103) u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2994 u124 124),(R Z6778 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z536,(R (R Z4559 u39 39) u103 103),Z7804,Z536⟩,⟨(R u29 Z1469 29),(R Z5314 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2316 109),Z5988,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3331,Z6982,Z3331,Z3331⟩⟩,⟨⟨(R u16 Z783 16),(R Z4940 u84 84),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u88 Z1647 88),Z5448,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2512 113),Z6360,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3675,Z7150,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4091 u39 39) u103 103),Z7543,(R u1 Z102 1)⟩,⟨Z1146,(R Z5111 u120 120),Z1146,Z1146⟩,⟨Z1934,(R (R Z5625 u39 39) u103 103),Z1934,Z1934⟩,⟨Z2777,Z6612,Z2777,Z2777⟩⟩,⟨⟨(R Z352 u103 103),(R (R (R Z4282 u39 39) u84 84) u103 103),(R Z7722 u64 64),(R Z352 u103 103)⟩,⟨Z1388,Z5229,Z1388,Z1388⟩,⟨(R Z2183 u108 108),Z5774,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z6817 u64 64),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z557,(R (R Z4623 u39 39) u103 103),(R (R Z7826 u64 64) u108 108),Z557⟩,⟨(R u93 Z1493 93),(R Z5350 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2333 45),Z6020,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3488,(R Z7009 u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4979,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1736,Z5488,Z1736,Z1736⟩,⟨(R u49 Z2530 49),(R Z6398 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3735,Z7170,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u8 Z153 8),Z4144,Z7583,(R u8 Z153 8)⟩,⟨Z1193,Z5143,Z1193,Z1193⟩,⟨Z1962,(R (R Z5655 u39 39) u103 103),Z1962,Z1962⟩,⟨(R (R Z2839 u103 103) u127 127),Z6656,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4426,Z7744,(R u65 Z447 65)⟩,⟨Z1409,Z5253,Z1409,Z1409⟩,⟨(R Z2237 u108 108),(R Z5807 u120 120),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z6849 u108 108),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u16 Z584 16),Z4668,(R Z7848 u64 64),(R u16 Z584 16)⟩,⟨(R u29 Z1509 29),(R Z5376 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2365 109),Z6082,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3566,(R Z7030 u64 64),Z3566,Z3566⟩⟩,⟨⟨Z959,(R (R Z5021 u39 39) u103 103),Z959,Z959⟩,⟨(R Z1814 u103 103),Z5526,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2578 49),Z6438,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3799,Z7362,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3873,(R Z7397 u64 64),(R u65 Z29 65)⟩,⟨Z1042,Z5061,Z1042,Z1042⟩,⟨Z1835,Z5570,Z1835,Z1835⟩,⟨(R u60 Z2645 60),Z6536,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u65 Z239 65),Z4202,(R Z7632 u64 64),(R u65 Z239 65)⟩,⟨(R Z1330 u10 10),(R Z5179 u120 120),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u8 Z2049 8),Z5693,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u60 Z2958 60),Z6726,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u74 Z508 74),(R (R Z4522 u39 39) u103 103),(R Z7780 u108 108),(R u74 Z508 74)⟩,⟨(R u60 Z1433 60),(R (R Z5287 u39 39) u103 103),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2297 45),(R Z5864 u120 120),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6879,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z750,Z4922,Z750,Z750⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5410 u84 84),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6160,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3639,(R Z7130 u108 108),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4054,Z7520,(R u65 Z67 65)⟩,⟨(R Z1119 u24 24),(R (R Z5084 u84 84) u120 120),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1863,Z5606,Z1863,Z1863⟩,⟨(R u113 Z2726 113),Z6580,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z297 u72 72),Z4231,Z7708,(R Z297 u72 72)⟩,⟨(R u74 Z1353 74),Z5213,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2157,Z5741,Z2157,Z2157⟩,⟨Z2999,Z6798,Z2999,Z2999⟩⟩,⟨⟨Z542,Z4567,Z7810,Z542⟩,⟨(R u29 Z1474 29),(R Z5320 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2320 109),Z5996,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3339,Z6986,Z3339,Z3339⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),(R (R (R Z4944 u39 39) u84 84) u103 103),(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5468,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2516 113),Z6372,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3710,(R Z7156 u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4106 u120 120),(R Z7550 u108 108),(R u65 Z116 65)⟩,⟨(R Z1169 u24 24),Z5120,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1943,(R (R Z5630 u39 39) u103 103),Z1943,Z1943⟩,⟨(R Z2782 u120 120),Z6624,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R (R Z4298 u84 84) u120 120),(R Z7726 u64 64),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1393,Z5236,Z1393,Z1393⟩,⟨Z2199,(R Z5784 u120 120),Z2199,Z2199⟩,⟨(R u60 Z3056 60),Z6834,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z561,(R (R Z4632 u39 39) u103 103),(R (R Z7832 u64 64) u108 108),Z561⟩,⟨(R u93 Z1497 93),(R Z5356 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2337 45),Z6030,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3500,(R Z7015 u64 64),Z3500,Z3500⟩⟩,⟨⟨Z905,Z4986,Z905,Z905⟩,⟨Z1755,Z5494,Z1755,Z1755⟩,⟨(R u113 Z2550 113),Z6412,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3756,Z7314,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4156,(R Z7587 u64 64),(R u8 Z160 8)⟩,⟨(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120),Z5151,(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120)⟩,⟨Z1967,(R Z5659 u120 120),Z1967,Z1967⟩,⟨Z2852,(R Z6672 u64 64),Z2852,Z2852⟩⟩,⟨⟨(R u74 Z489 74),(R (R Z4440 u39 39) u103 103),(R Z7751 u108 108),(R u74 Z489 74)⟩,⟨Z1413,Z5259,Z1413,Z1413⟩,⟨Z2241,(R (R Z5818 u39 39) u103 103),Z2241,Z2241⟩,⟨Z3158,Z6857,Z3158,Z3158⟩⟩,⟨⟨Z599,(R Z4715 u120 120),Z599,Z599⟩,⟨(R u93 Z1529 93),(R (R (R Z5382 u39 39) u84 84) u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2386 45),Z6096,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3575,Z7059,Z3575,Z3575⟩⟩,⟨⟨Z980,Z5027,Z980,Z980⟩,⟨Z1819,(R (R Z5543 u39 39) u103 103),Z1819,Z1819⟩,⟨(R u49 Z2588 49),(R Z6446 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3816,(R Z7369 u64 64),Z3816,Z3816⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31191 ok31191)
