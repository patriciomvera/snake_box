import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s30438 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473789) (lf 57349) (lf 57349)) (node (lf 999886538786652302) (lf 6420223629252828135454) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 48933703852041) (lf 1130522263121756172) (lf 48933703852041) (lf 48933703852041)) (node (lf 1080992019110461640) (lf 1044936275599687736) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 84122371432581) (lf 810731505474502680) (lf 84122371432581) (lf 84122371432581)) (node (lf 1417261) (lf 8264925063722461151272) (lf 1417261) (lf 1417261)) (node (lf 119311307530437) (lf 17181925504) (lf 119311307530437) (lf 119311307530437)) (lf 7852679253)) (node (node (lf 79724190736521) (lf 1179724) (lf 79724190736521) (lf 79724190736521)) (node (lf 16577454265) (lf 954858784151928878) (lf 16577454265) (lf 16577454265)) (node (lf 778315) (lf 107761266884616) (lf 778315) (lf 778315)) (lf 3293443)) (node (node (lf 118208171548823) (lf 10201169944) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685058221) (lf 9371909869724328706120) (lf 12685058221) (lf 12685058221)) (node (lf 140752589668572) (lf 9002983966861419020308) (lf 140752589668572) (lf 140752589668572)) (lf 3375433))) (node (node (node (lf 872488965) (lf 783709901133471768) (lf 872488965) (lf 872488965)) (node (lf 98967590600836) (lf 7084333437505344225310) (lf 98967590600836) (lf 98967590600836)) (node (lf 12175328511995280900106) (lf 1130531059349127182) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7315693613) (lf 9445831962804215513176) (lf 7315693613) (lf 7315693613))) (node (node (lf 1138699) (lf 1144000076923781148) (lf 1138699) (lf 1138699)) (node (lf 4228243495) (lf 8265105207707556298792) (lf 4228243495) (lf 4228243495)) (node (lf 9003002018649834291348) (lf 101165472284728) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1684411689229664342)) (node (node (lf 1220629) (lf 85772107743256) (lf 1220629) (lf 1220629)) (node (lf 31339638497305) (lf 9371954891426951331886) (lf 31339638497305) (lf 31339638497305)) (node (lf 1663131) (lf 9445615746041636225032) (lf 1663131) (lf 1663131)) (lf 3244303)) (node (node (lf 31337759301641) (lf 7379409283991684235292) (lf 31337759301641) (lf 31337759301641)) (node (lf 2089151) (lf 9371909876321398472788) (lf 2089151) (lf 2089151)) (node (lf 133056612319460) (lf 135251071254566) (lf 133056612319460) (lf 133056612319460)) (lf 3424599))) (node (node (node (lf 1613957) (lf 86866519416862) (lf 1613957) (lf 1613957)) (node (lf 1035923583082487942) (lf 864777994974527518) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1958091) (lf 1130533258775068692) (lf 1958091) (lf 1958091)) (lf 140203907735787)) (node (node (lf 95117487743115) (lf 783720902826508332) (lf 95117487743115) (lf 95117487743115)) (node (lf 4362461225) (lf 7822284272944942678060) (lf 4362461225) (lf 4362461225)) (node (lf 16577650839) (lf 1107993270875504708) (lf 16577650839) (lf 16577650839)) (lf 1711431637323710524)) (node (node (lf 117108525670547) (lf 1080958478769815576) (lf 117108525670547) (lf 117108525670547)) (node (lf 417835) (lf 117659824472116) (lf 417835) (lf 417835)) (node (lf 123160135106716) (lf 882782498147827724) (lf 123160135106716) (lf 123160135106716)) (lf 3522845)) (node (node (lf 101715094446217) (lf 7379472334386467536924) (lf 101715094446217) (lf 101715094446217)) (node (lf 1613893) (lf 10402988040) (lf 1613893) (lf 1613893)) (node (lf 2007269) (lf 140750642741316) (lf 2007269) (lf 2007269)) (lf 3195235))) (node (node (node (lf 11208417415) (lf 12885450816) (lf 11208417415) (lf 11208417415)) (node (lf 128105521160359) (lf 1080981568916996126) (lf 128105521160359) (lf 128105521160359)) (node (lf 16309215443) (lf 13153894427) (lf 16309215443) (lf 16309215443)) (lf 132507192107241)) (node (node (lf 96216999387275) (lf 131953476108340) (lf 96216999387275) (lf 96216999387275)) (node (lf 64325255864371) (lf 9371954890327439704108) (lf 64325255864371) (lf 64325255864371)) (node (lf 123709622509769) (lf 1130533264412213352) (lf 123709622509769) (lf 123709622509769)) (lf 8658083905)) (node (node (lf 7822230220957683957892) (lf 98966247473176) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2056347) (lf 116561118134336) (lf 2056347) (lf 2056347)) (node (lf 1826975) (lf 101165002326036) (lf 1826975) (lf 1826975)) (lf 3178809)) (node (node (lf 1286173) (lf 105563585773596) (lf 1286173) (lf 1286173)) (node (lf 1892553) (lf 1130537656016338952) (lf 1892553) (lf 1892553)) (node (lf 2023655) (lf 140753058660456) (lf 2023655) (lf 2023655)) (lf 3309935)))) (node (node (node (node (lf 155659) (lf 3383707) (lf 155659) (lf 155659)) (node (lf 319523) (lf 92369580261406) (lf 319523) (lf 319523)) (node (lf 14564270277) (lf 1130534357749841932) (lf 14564270277) (lf 14564270277)) (node (lf 1080992019110232232) (lf 1044942872669454404) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 110511187370117) (lf 131951597060120) (lf 110511187370117) (lf 110511187370117)) (node (lf 11068532865973856059404) (lf 8264952085320225423400) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 121510599237829) (lf 91269867634726) (lf 121510599237829) (lf 121510599237829)) (lf 13724904574675183108148)) (node (node (lf 9731948684) (lf 131955757809750) (lf 9731948684) (lf 9731948684)) (node (lf 16577355943) (lf 11677564974) (lf 16577355943) (lf 16577355943)) (node (lf 1810643) (lf 129751499767816) (lf 1810643) (lf 1810643)) (lf 3457285)) (node (node (lf 10671546515) (lf 9371900836136794882072) (lf 10671546515) (lf 10671546515)) (node (lf 4362592303) (lf 1008922871206674508) (lf 4362592303) (lf 4362592303)) (node (lf 827459) (lf 127553416003606) (lf 827459) (lf 827459)) (lf 3490125))) (node (node (node (lf 4630618117) (lf 10201096216) (lf 4630618117) (lf 4630618117)) (node (lf 125356406571140) (lf 7895990176750040891422) (lf 125356406571140) (lf 125356406571140)) (node (lf 44535388921869) (lf 9932333076) (lf 44535388921869) (lf 44535388921869)) (lf 132507057823917)) (node (node (lf 11476770955) (lf 864777999537930270) (lf 11476770955) (lf 11476770955)) (node (lf 61026049810447) (lf 123156577386536) (lf 61026049810447) (lf 61026049810447)) (node (lf 12618104422856315822162) (lf 1130533261190987832) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 140204310323415)) (node (node (lf 29139004497941) (lf 86871619387416) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416622761) (lf 7896071253637961613364) (lf 12416622761) (lf 12416622761)) (node (lf 6510321741) (lf 1152996279988125704) (lf 6510321741) (lf 6510321741)) (lf 3277077)) (node (node (lf 48929945329673) (lf 8264852999531353325596) (lf 48929945329673) (lf 48929945329673)) (node (lf 1581121) (lf 123159664394326) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 118759604551736) (lf 7047258181) (lf 7047258181)) (lf 3440987))) (node (node (node (lf 2617319431) (lf 10603749406) (lf 2617319431) (lf 2617319431)) (node (lf 7046766631) (lf 1080969474288910366) (lf 7046766631) (lf 7046766631)) (node (lf 1958031) (lf 882790749182656534) (lf 1958031) (lf 1958031)) (lf 132507192058031)) (node (node (lf 95118293082253) (lf 131952939237420) (lf 95118293082253) (lf 95118293082253)) (node (lf 167130062766120) (lf 105564659515436) (lf 167130062766120) (lf 167130062766120)) (node (lf 48934106603593) (lf 138003205521488) (lf 48934106603593) (lf 48934106603593)) (lf 14093889002892771967038)) (node (node (lf 117108525703317) (lf 783709903146827800) (lf 117108525703317) (lf 117108525703317)) (node (lf 1548459) (lf 1144046258828066868) (lf 1548459) (lf 1548459)) (node (lf 6510338079) (lf 1044912086343876620) (lf 6510338079) (lf 6510338079)) (lf 3490079)) (node (node (lf 828746454143238280) (lf 1080959578549895196) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 97926681115943860034904130) (lf 1130504670667014152) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7986815079) (lf 15972810832) (lf 7986815079) (lf 7986815079)) (lf 3342691))) (node (node (node (lf 40134926082057) (lf 622659) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521160329) (lf 9371954882630858309662) (lf 128105521160329) (lf 128105521160329)) (node (lf 1744981) (lf 14496235547) (lf 1744981) (lf 1744981)) (lf 1153054011731837160)) (node (node (lf 9731956871) (lf 954868683783176256) (lf 9731956871) (lf 9731956871)) (node (lf 93091568025198314593337364) (lf 7822230230848925761582) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709622493337) (lf 1130534364192292972) (lf 123709622493337) (lf 123709622493337)) (lf 141304358904001)) (node (node (lf 17044108140551) (lf 7822284261949826400280) (lf 17044108140551) (lf 17044108140551)) (node (lf 4362575917) (lf 117660629778496) (lf 4362575917) (lf 4362575917)) (node (lf 70925010280529) (lf 127553281785876) (lf 70925010280529) (lf 70925010280529)) (lf 3506491)) (node (node (lf 85837127663780156267462668) (lf 10469605404) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1892567) (lf 698136016963354636) (lf 1892567) (lf 1892567)) (node (lf 1621353597059760200) (lf 135255903092846) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3277173)))) (node (node (node (node (lf 1106053) (lf 3539327) (lf 1106053) (lf 1106053)) (node (lf 11611218053) (lf 7084324430306089467934) (lf 11611218053) (lf 11611218053)) (node (lf 14564270217) (lf 1153006726154289164) (lf 14564270217) (lf 14564270217)) (node (lf 16040960235) (lf 9445705851019532632132) (lf 16040960235) (lf 16040960235))) (node (node (lf 110512261177481) (lf 783712106733486108) (lf 110512261177481) (lf 110512261177481)) (node (lf 12684992653) (lf 105564391079976) (lf 12684992653) (lf 12684992653)) (node (lf 134704738771093) (lf 1044926383417786406) (lf 134704738771093) (lf 134704738771093)) (lf 134706416615604)) (node (node (lf 5570207763) (lf 1966224) (lf 5570207763) (lf 5570207763)) (node (lf 1107989974287270054) (lf 116559910174766) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1827027) (lf 7231871349203642138632) (lf 1827027) (lf 1827027)) (lf 3178761)) (node (node (lf 118208171532423) (lf 123155503644696) (lf 118208171532423) (lf 118208171532423)) (node (lf 8523341871) (lf 14362001484) (lf 8523341871) (lf 8523341871)) (node (lf 942147) (lf 1153003976569520150) (lf 942147) (lf 942147)) (lf 3342673))) (node (node (node (lf 10000343173) (lf 864776894858919964) (lf 10000343173) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 9371729702649489375262) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388872717) (lf 1130504671472320532) (lf 44535388872717) (lf 44535388872717)) (lf 130307833233580)) (node (node (lf 7453250302387237781643) (lf 774711504548495400) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 855780147877691534) (lf 7084333445201925619756) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14564384979) (lf 138001863278660) (lf 14564384979) (lf 14564384979)) (lf 1144050111280365782)) (node (node (lf 46731190509573) (lf 1080956279746527256) (lf 46731190509573) (lf 46731190509573)) (node (lf 12416524441) (lf 9371810779537410097204) (lf 12416524441) (lf 12416524441)) (node (lf 761941) (lf 81373255860236) (lf 761941) (lf 761941)) (lf 3326231)) (node (node (lf 84628054252196339615170568) (lf 6641584557038233780252) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1153027620231151800) (lf 16107962464) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906709733) (lf 135252279214136) (lf 15906709733) (lf 15906709733)) (lf 3375457))) (node (node (node (lf 9666265043505212620807) (lf 11677319203) (lf 9666265043505212620807) (lf 9666265043505212620807)) (node (lf 3825541129) (lf 109961766567966) (lf 3825541129) (lf 3825541129)) (node (lf 184724396580936) (lf 1044920335768289302) (lf 184724396580936) (lf 184724396580936)) (lf 17114718443)) (node (node (lf 774704907479523466) (lf 900815592649981998) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1482931) (lf 131952938680364) (lf 1482931) (lf 1482931)) (node (lf 48934106505241) (lf 138005084799056) (lf 48934106505241) (lf 48934106505241)) (lf 141304358887615)) (node (node (lf 99516339626117) (lf 95667712540696) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564843) (lf 954868679756578880) (lf 1564843) (lf 1564843)) (node (lf 15101321431) (lf 118756785979406) (lf 15101321431) (lf 15101321431)) (lf 3326247)) (node (node (lf 972878684850667656) (lf 810733699934355484) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 125908377215173) (lf 137997836746760) (lf 125908377215173) (lf 125908377215173)) (node (lf 7986798631) (lf 127557845188696) (lf 7986798631) (lf 7986798631)) (lf 3309929))) (node (node (node (lf 79791760605869319544422404) (lf 14362001443) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3020251147) (lf 6641602578033813061672) (lf 3020251147) (lf 3020251147)) (node (lf 64327403610133) (lf 15838961772) (lf 64327403610133) (lf 64327403610133)) (lf 140753663525096)) (node (node (lf 96217938911371) (lf 1144019868133081152) (lf 96217938911371) (lf 96217938911371)) (node (lf 16443187381) (lf 7896071250339426730030) (lf 16443187381) (lf 16443187381)) (node (lf 1008925627905638552) (lf 81372987424776) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 141304291786944)) (node (node (lf 10256777031044749778962) (lf 9371810764144247308312) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 4094074909) (lf 16107700288) (lf 4094074909) (lf 4094074909)) (node (lf 12987084341976450695248) (lf 140747421515796) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3506497)) (node (node (lf 990895282651873428) (lf 117658213859356) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1646665) (lf 10403020812) (lf 1646665) (lf 1646665)) (node (lf 1621353597059530792) (lf 8560118003799113007142) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3342711)))) (node (node (node (node (lf 1204359) (lf 117657408553027) (lf 1204359) (lf 1204359)) (node (lf 15369314437) (lf 1080958479172468766) (lf 15369314437) (lf 15369314437)) (node (lf 1044953874296242312) (lf 1130511268139532302) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1941613) (lf 1062968266563715152) (lf 1941613) (lf 1941613))) (node (node (lf 7379454313395251101828) (lf 85771571265564) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1062952877763674252) (lf 954855485617045544) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8117540287063797563540) (lf 1098969578946330662) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2023543)) (node (node (lf 14161191059) (lf 6641530511643681980440) (lf 14161191059) (lf 14161191059)) (node (lf 1107989973884518550) (lf 117659421818926) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1728715) (lf 8560117987306438590472) (lf 1728715) (lf 1728715)) (lf 3293449)) (node (node (lf 1253401) (lf 6346391615862070296604) (lf 1253401) (lf 1253401)) (node (lf 12953575583) (lf 1966156) (lf 12953575583) (lf 12953575583)) (node (lf 1990885) (lf 11140726822) (lf 1990885) (lf 1990885)) (lf 3424597))) (node (node (node (lf 1155205) (lf 10469531676) (lf 1155205) (lf 1155205)) (node (lf 11342766215) (lf 1080962877219045406) (lf 11342766215) (lf 11342766215)) (node (lf 100344827885064449117683724) (lf 137998642053140) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 69826438291503)) (node (node (lf 42333143932933) (lf 92368641032232) (lf 42333143932933) (lf 42333143932933)) (node (lf 1071961176664227982) (lf 7084360466799689891884) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14564384919) (lf 1130531062973005892) (lf 14564384919) (lf 14564384919)) (lf 8658002029)) (node (node (lf 86321931657363) (lf 6641602569237720039448) (lf 86321931657363) (lf 86321931657363)) (node (lf 106115288604825) (lf 131953475551284) (lf 106115288604825) (lf 106115288604825)) (node (lf 761885) (lf 9395896332) (lf 761885) (lf 761885)) (lf 3391773)) (node (node (lf 119307280507029) (lf 92369446043676) (lf 119307280507029) (lf 119307280507029)) (node (lf 140750441906360) (lf 1130480481410842632) (lf 140750441906360) (lf 140750441906360)) (node (lf 16443613413) (lf 127556503011396) (lf 16443613413) (lf 16443613413)) (lf 3490145))) (node (node (node (lf 1122439) (lf 12080144436) (lf 1122439) (lf 1122439)) (node (lf 12416524455) (lf 10603823134) (lf 12416524455) (lf 12416524455)) (node (lf 102158438002440724053245970) (lf 1107970730551590934) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 140203773452463)) (node (node (lf 25840603750411) (lf 11678122030) (lf 25840603750411) (lf 25840603750411)) (node (lf 1990835) (lf 1080981569856520236) (lf 1990835) (lf 1990835)) (node (lf 53332287234073) (lf 1130531064315183192) (lf 53332287234073) (lf 53332287234073)) (lf 9445881521099197104318)) (node (node (lf 6641530511650192507012) (lf 810731500911099928) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1466523) (lf 1144019866924712000) (lf 1466523) (lf 1466523)) (node (lf 1827031) (lf 9445480641351349747726) (lf 1827031) (lf 1827031)) (lf 3244337)) (node (node (lf 1286299) (lf 7822284264148849655836) (lf 1286299) (lf 1286299)) (node (lf 125357748953220) (lf 1130533257969762312) (lf 125357748953220) (lf 125357748953220)) (node (lf 15638257831) (lf 135254426697816) (lf 15638257831) (lf 15638257831)) (lf 3309933))) (node (node (node (lf 92918464454791) (lf 1966147) (lf 92918464454791) (lf 92918464454791)) (node (lf 15772000427) (lf 1080958479843557416) (lf 15772000427) (lf 15772000427)) (node (lf 102762974726248130400632852) (lf 16846323828) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16443662547)) (node (node (lf 10671480967) (lf 1144024266179592264) (lf 10671480967) (lf 10671480967)) (node (lf 12416606375) (lf 9371810776238875213870) (lf 12416606375) (lf 12416606375)) (node (lf 778333) (lf 82472499068936) (lf 778333) (lf 778333)) (lf 3162371)) (node (node (lf 10268893331) (lf 109961363914776) (lf 10268893331) (lf 10268893331)) (node (lf 499741) (lf 131954817728584) (lf 499741) (lf 499741)) (node (lf 141302345474265) (lf 9002893894868871446548) (lf 141302345474265) (lf 141302345474265)) (lf 3195205)) (node (node (lf 10551960982613777399830) (lf 16107405340) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 57730333745221) (lf 882790748511567884) (lf 57730333745221) (lf 57730333745221)) (node (lf 128108608430249) (lf 8707908129171172032550) (lf 128108608430249) (lf 128108608430249)) (lf 3375485))))) (node (node (node (node (node (lf 286725) (lf 3506557) (lf 286725) (lf 286725)) (node (lf 999903581552459926) (lf 7084306415907579953182) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 57729796874249) (lf 1044920335097200652) (lf 57729796874249) (lf 57729796874249)) (node (lf 1080992019110461608) (lf 9445705844422462865464) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 92918464454789) (lf 864774701003046936) (lf 92918464454789) (lf 92918464454789)) (node (lf 3020251149) (lf 95668786282536) (lf 3020251149) (lf 3020251149)) (node (lf 134704738771155) (lf 828753601303609382) (lf 134704738771155) (lf 134704738771155)) (lf 7852679221)) (node (node (lf 79724123619464) (lf 139647641436236) (lf 79724123619464) (lf 79724123619464)) (node (lf 12416508055) (lf 963865983540887598) (lf 12416508055) (lf 12416508055)) (node (lf 680011) (lf 9127460872) (lf 680011) (lf 680011)) (lf 3326211)) (node (node (lf 10268893319) (lf 1143997876692156440) (lf 10268893319) (lf 10268893319)) (node (lf 12685058205) (lf 123158724870216) (lf 12685058205) (lf 12685058205)) (node (lf 140752589668568) (lf 9445777882225291624468) (lf 140752589668568) (lf 140752589668568)) (lf 3244363))) (node (node (node (lf 1409359877) (lf 83567984533528) (lf 1409359877) (lf 1409359877)) (node (lf 125356406571176) (lf 7379481342685233922078) (lf 125356406571176) (lf 125356406571176)) (node (lf 1925323) (lf 1130533258372415502) (lf 1925323) (lf 1925323)) (node (lf 7315497005) (lf 8781713156148537688168) (lf 7315497005) (lf 7315497005))) (node (node (lf 1006739467) (lf 756691608480841758) (lf 1006739467) (lf 1006739467)) (node (lf 3154436111) (lf 117659019165736) (lf 3154436111) (lf 3154436111)) (node (lf 1761367) (lf 138001057972280) (lf 1761367) (lf 1761367)) (lf 140204310421719)) (node (node (lf 15944596496403) (lf 9371648634557661675544) (lf 15944596496403) (lf 15944596496403)) (node (lf 35737953443865) (lf 16107552814) (lf 35737953443865) (lf 35737953443865)) (node (lf 9224371956932425629850) (lf 972852292208951304) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3326223)) (node (node (lf 48929945346057) (lf 711654508132024348) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819226783) (lf 123159530176596) (lf 12819226783) (lf 12819226783)) (node (lf 1876069) (lf 140748629475366) (lf 1876069) (lf 1876069)) (lf 3539287))) (node (node (node (lf 1105927) (lf 954849988058832926) (lf 1105927) (lf 1105927)) (node (lf 1384489) (lf 7822284265248361283614) (lf 1384489) (lf 1384489)) (node (lf 1663119) (lf 1153006726691160084) (lf 1663119) (lf 1663119)) (lf 16175194347)) (node (node (lf 95118293049483) (lf 864785696119324716) (lf 95118293049483) (lf 95118293049483)) (node (lf 4362444841) (lf 7896071249239915102252) (lf 4362444841) (lf 4362444841)) (node (lf 9076798002144061571222) (lf 1130538759554515012) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2089087)) (node (node (lf 117110136283283) (lf 94568200896536) (lf 117110136283283) (lf 117110136283283)) (node (lf 11584834534455200006170) (lf 9371909858729212428340) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1826911) (lf 7969876222341210996748) (lf 1826911) (lf 1826911)) (lf 3359007)) (node (node (lf 119307280490633) (lf 7822194192156302082076) (lf 119307280490633) (lf 119307280490633)) (node (lf 46734412161093) (lf 747682759421771784) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876165) (lf 14496235600) (lf 1876165) (lf 1876165)) (lf 3228003))) (node (node (node (lf 1237127) (lf 1144019866924638272) (lf 1237127) (lf 1237127)) (node (lf 12416524425) (lf 117658348077086) (lf 12416524425) (lf 12416524425)) (node (lf 14430134419) (lf 13154607172) (lf 14430134419) (lf 14430134419)) (lf 141303419363565)) (node (node (lf 9731956875) (lf 12080775220) (lf 9731956875) (lf 9731956875)) (node (lf 64324987412501) (lf 16107536428) (lf 64324987412501) (lf 64324987412501)) (node (lf 123709622509721) (lf 1071984265065775208) (lf 123709622509721) (lf 123709622509721)) (lf 70927023611969)) (node (node (lf 7822230220957885309060) (lf 9371756720948718764056) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9224227824150015983770) (lf 9371900858127027437632) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17114587295) (lf 107762072190996) (lf 17114587295) (lf 17114587295)) (lf 3211577)) (node (node (lf 10478164980977407000588) (lf 9371810766343270563868) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1646727) (lf 1107970729612066824) (lf 1646727) (lf 1646727)) (node (lf 16577781927) (lf 134156257230956) (lf 16577781927) (lf 16577781927)) (lf 3342703)))) (node (node (node (node (lf 286739) (lf 3408255) (lf 286739) (lf 286739)) (node (lf 352291) (lf 9371702681051725103134) (lf 352291) (lf 352291)) (node (lf 15638012101) (lf 1098963530625744908) (lf 15638012101) (lf 15638012101)) (node (lf 1080992018976014504) (lf 1153029265336959044) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 110512261111941) (lf 10201727000) (lf 110512261111941) (lf 110512261111941)) (node (lf 11611234445) (lf 98967321215016) (lf 11611234445) (lf 11611234445)) (node (lf 134705007239381) (lf 137999850012710) (lf 134705007239381) (lf 134705007239381)) (lf 134706483601589)) (node (node (lf 9731948680) (lf 14362476630) (lf 9731948680) (lf 9731948680)) (node (lf 16577454247) (lf 1144009971320061998) (lf 16577454247) (lf 16577454247)) (node (lf 1810635) (lf 134149546344456) (lf 1810635) (lf 1810635)) (lf 3514795)) (node (node (lf 118208171532435) (lf 1080981568514342936) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362592287) (lf 131955623100492) (lf 4362592287) (lf 4362592287)) (node (lf 876647) (lf 129752439291926) (lf 876647) (lf 876647)) (lf 3178833))) (node (node (node (lf 4630683653) (lf 711654507528044572) (lf 4630683653) (lf 4630683653)) (node (lf 56628003266567) (lf 8264925058224903012382) (lf 56628003266567) (lf 56628003266567)) (node (lf 42336231399437) (lf 10403086356) (lf 42336231399437) (lf 42336231399437)) (lf 131957302051044)) (node (node (lf 13624254603) (lf 86871082893342) (lf 13624254603) (lf 13624254603)) (node (lf 131403384971431) (lf 9371954888128416448552) (lf 131403384971431) (lf 131403384971431)) (node (lf 12617996333166656897046) (lf 1130537659237564472) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 17114783975)) (node (node (lf 46731190542357) (lf 6641584554839210524696) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416622745) (lf 8265006135112823734324) (lf 12416622745) (lf 12416622745)) (node (lf 794717) (lf 8560262102494514708488) (lf 794717) (lf 794717)) (lf 3162391)) (node (node (lf 48932092846101) (lf 1080950782456741916) (lf 48932092846101) (lf 48932092846101)) (node (lf 8657575993) (lf 16107880534) (lf 8657575993) (lf 8657575993)) (node (lf 7852630117) (lf 127555697705016) (lf 7852630117) (lf 7852630117)) (lf 3490139))) (node (node (node (lf 1543626759) (lf 11274838056) (lf 1543626759) (lf 1543626759)) (node (lf 31338833174537) (lf 105563719991326) (lf 31338833174537) (lf 31338833174537)) (node (lf 130856783528078) (lf 1130511268676403222) (lf 130856783528078) (lf 130856783528078)) (lf 17114734831)) (node (node (lf 95118293049477) (lf 11543904300) (lf 95118293049477) (lf 95118293049477)) (node (lf 3557187603) (lf 9371810775139363586092) (lf 3557187603) (lf 3557187603)) (node (lf 48934106603545) (lf 127553751547984) (lf 48934106603545) (lf 48934106603545)) (lf 14093884494345342271550)) (node (node (lf 99516071190661) (lf 7822203197156533583896) (lf 99516071190661) (lf 99516071190661)) (node (lf 1548443) (lf 139650057355316) (lf 1548443) (lf 1548443)) (node (lf 8523604055) (lf 8560262104693537964044) (lf 8523604055) (lf 8523604055)) (lf 3522847)) (node (node (lf 972861642219094152) (lf 95667980976156) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 97926090784102505085681668) (lf 882790748243132424) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047274535) (lf 16375513168) (lf 7047274535) (lf 7047274535)) (lf 3178857))) (node (node (node (lf 9740061028098481635332) (lf 14227767363) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1044936279962468488) (lf 16107421726) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 64327135158293) (lf 16846094424) (lf 64327135158293) (lf 64327135158293)) (lf 132507124990184)) (node (node (lf 96217938927759) (lf 963875883037933632) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416622771) (lf 1080962878292787246) (lf 12416622771) (lf 12416622771)) (node (lf 119311307448473) (lf 1130537662727225452) (lf 119311307448473) (lf 119311307448473)) (lf 141304358772929)) (node (node (lf 47830836387863) (lf 7896071238244798824472) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362575901) (lf 9371909865326282195008) (lf 4362575901) (lf 4362575901)) (node (lf 106390194929471084095537232) (lf 129752305074196) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3350935)) (node (node (lf 103914386137229) (lf 1080980469271134236) (lf 103914386137229) (lf 103914386137229)) (node (lf 1761415) (lf 698139315498287116) (lf 1761415) (lf 1761415)) (node (lf 1621353597059760168) (lf 135256305746036) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3162487)))) (node (node (node (node (lf 1138821) (lf 85771571191836) (lf 1138821) (lf 1138821)) (node (lf 15369347241) (lf 7822194193255813709854) (lf 15369347241) (lf 15369347241)) (node (lf 15638012041) (lf 698140415144149006) (lf 15638012041) (lf 15638012041)) (node (lf 15906726091) (lf 8781695121958818873412) (lf 15906726091) (lf 15906726091))) (node (node (lf 110512261243017) (lf 810733704497758236) (lf 110512261243017) (lf 110512261243017)) (node (lf 15906349229) (lf 900812289551695912) (lf 15906349229) (lf 15906349229)) (node (lf 121510330671253) (lf 1130531060959739942) (lf 121510330671253) (lf 121510330671253)) (lf 134706416484532)) (node (node (lf 3422740499) (lf 139654084034686) (lf 3422740499) (lf 3422740499)) (node (lf 1107989974287270038) (lf 9371900848231422787630) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1827019) (lf 9445480638052814864392) (lf 1827019) (lf 1827019)) (lf 3211529)) (node (node (lf 14429708439) (lf 16107372568) (lf 14429708439) (lf 14429708439)) (node (lf 8523341855) (lf 131956428505164) (lf 8523341855) (lf 8523341855)) (node (lf 106994141370981130044981282) (lf 9002983967960930648086) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162451))) (node (node (node (lf 1122437) (lf 954848888547205148) (lf 1122437) (lf 1122437)) (node (lf 10847144904496058220550) (lf 7084360459103108497438) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 59928820162573) (lf 882790749048438804) (lf 59928820162573) (lf 59928820162573)) (lf 131957302001836)) (node (node (lf 1155085) (lf 783718703803252776) (lf 1155085) (lf 1155085)) (node (lf 1071961176664260774) (lf 8264925065921484406828) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311441748119) (lf 972885282054144068) (lf 119311441748119) (lf 119311441748119)) (lf 2089211)) (node (node (lf 46732801187861) (lf 92369177608216) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115288703145) (lf 900818886621462580) (lf 106115288703145) (lf 106115288703145)) (node (lf 6241820701) (lf 82472767504396) (lf 6241820701) (lf 6241820701)) (lf 3408153)) (node (node (lf 10330573028832560988168) (lf 7822176177757792567324) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1153027620231151800) (lf 139653010145376) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443580645) (lf 140749837434936) (lf 16443580645) (lf 16443580645)) (lf 3408225))) (node (node (node (lf 9597689991) (lf 98961147199523) (lf 9597689991) (lf 9597689991)) (node (lf 7046897705) (lf 9371846796239801221150) (lf 7046897705) (lf 7046897705)) (node (lf 1728595) (lf 1130531059885998102) (lf 1728595) (lf 1728595)) (lf 140203773485231)) (node (node (lf 774704907278172292) (lf 95667175915566) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12148170899) (lf 11543347244) (lf 12148170899) (lf 12148170899)) (node (lf 53332287332425) (lf 135250333057104) (lf 53332287332425) (lf 53332287332425)) (lf 9445881521099734106334)) (node (node (lf 117108525670533) (lf 9371729699350954491928) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564827) (lf 1008911876090331200) (lf 1564827) (lf 1564827)) (node (lf 1843423) (lf 130851414065166) (lf 1843423) (lf 1843423)) (lf 3457325)) (node (node (lf 972878684850651272) (lf 7896017197248293535772) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 117111478853765) (lf 972862740790706184) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040927463) (lf 129756868477016) (lf 16040927463) (lf 16040927463)) (lf 3342697))) (node (node (node (lf 9740205152083657170950) (lf 14362001475) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 7181017131) (lf 7084324435803647606824) (lf 7181017131) (lf 7181017131)) (node (lf 64327135043605) (lf 16846258284) (lf 64327135043605) (lf 64327135043605)) (lf 7986913395)) (node (node (lf 10671480971) (lf 109960827076680) (lf 10671480971) (lf 10671480971)) (node (lf 134702591025301) (lf 8265006131814288850990) (lf 134702591025301) (lf 134702591025301)) (node (lf 977398781112287384) (lf 7231790284410349322248) (lf 977398781112287384) (lf 977398781112287384)) (lf 141304291655872)) (node (node (lf 10256777027746147745798) (lf 900803493458673688) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 499765) (lf 1144046259633373248) (lf 499765) (lf 499765)) (node (lf 12987084341976450662480) (lf 9002839851673342902292) (lf 12987084341976450662480) (lf 12987084341976450662480)) (lf 3522881)) (node (node (lf 990895282651873420) (lf 9371909845535072895004) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 48933703852101) (lf 747682759690207244) (lf 48933703852101) (lf 48933703852101)) (node (lf 1621353596925313064) (lf 9445561719338782097446) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 3449251)))) (node (node (node (node (lf 1204363) (lf 16107307075) (lf 1204363) (lf 1204363)) (node (lf 12148121733) (lf 94568603549726) (lf 12148121733) (lf 12148121733)) (node (lf 1663051) (lf 85221681266702) (lf 1663051) (lf 1663051)) (node (lf 7315742797) (lf 1153040260453302352) (lf 7315742797) (lf 7315742797))) (node (node (lf 7379454317793297612932) (lf 954848892573876252) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1433647) (lf 131952670244904) (lf 1433647) (lf 1433647)) (node (lf 9003002018649834406036) (lf 1130537658029604902) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 69826975260759)) (node (node (lf 12013723795) (lf 7084252369413516525592) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 9371909855430677545006) (lf 1515577) (lf 1515577)) (node (lf 2056403) (lf 882780299124572168) (lf 2056403) (lf 2056403)) (lf 3326217)) (node (node (lf 13745439023113) (lf 6420178592157042720796) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114341567) (lf 17046683724) (lf 17114341567) (lf 17114341567)) (node (lf 1925351) (lf 118758396592166) (lf 1925351) (lf 1925351)) (lf 3539285))) (node (node (node (lf 13221601413) (lf 1144000075715338268) (lf 13221601413) (lf 13221601413)) (node (lf 15503532199) (lf 98966650126366) (lf 15503532199) (lf 15503532199)) (node (lf 100344827939109294114947084) (lf 972862741596012564) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1648378493627318318)) (node (node (lf 42334217805837) (lf 131952670801960) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781505959233624260750) (lf 1080962878158569516) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804250415255) (lf 1130533261996294212) (lf 135804250415255) (lf 135804250415255)) (lf 1711438234930479196)) (node (node (lf 99516071190675) (lf 7084324427007554584600) (lf 99516071190675) (lf 99516071190675)) (node (lf 864792845361676440) (lf 12080218164) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 15101305045) (lf 118756651761676) (lf 15101305045) (lf 15101305045)) (lf 3440925)) (node (node (lf 101715094462601) (lf 6420241642551826022428) (lf 101715094462601) (lf 101715094462601)) (node (lf 565315) (lf 1130481580922486792) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 129755526299716) (lf 15906676933) (lf 15906676933)) (lf 3514795))) (node (node (node (lf 10134610055) (lf 1144013269854871604) (lf 10134610055) (lf 10134610055)) (node (lf 11342766217) (lf 1144001175227039774) (lf 11342766217) (lf 11342766217)) (node (lf 14430150867) (lf 11141341222) (lf 14430150867) (lf 14430150867)) (lf 16040911023)) (node (node (lf 25840603750407) (lf 1144009972528431150) (lf 25840603750407) (lf 25840603750407)) (node (lf 16308920467) (lf 117659287601196) (lf 16308920467) (lf 16308920467)) (node (lf 123709622509781) (lf 1130533263338471512) (lf 123709622509781) (lf 123709622509781)) (lf 9408965512754617893054)) (node (node (lf 7822122132367603810436) (lf 7822230218754297856024) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 2056371) (lf 7896161332227578953792) (lf 2056371) (lf 2056371)) (node (lf 17114587351) (lf 9445561706144642564110) (lf 17114587351) (lf 17114587351)) (lf 3162419)) (node (node (lf 1302683) (lf 7896071240443822080028) (lf 1302683) (lf 1302683)) (node (lf 1026937276696404100) (lf 1071941932593037320) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16577847527) (lf 140751984918616) (lf 16577847527) (lf 16577847527)) (lf 3211631))) (node (node (node (lf 110510650499207) (lf 17046683715) (lf 110510650499207) (lf 110510650499207)) (node (lf 11745452171) (lf 94569274638376) (lf 11745452171) (lf 11745452171)) (node (lf 102762974708232082422267924) (lf 16510050422) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 16577880275)) (node (node (lf 11745222791) (lf 116557896908876) (lf 11745222791) (lf 11745222791)) (node (lf 12416606359) (lf 900815588086579246) (lf 12416606359) (lf 12416606359)) (node (lf 761939) (lf 9002686722688942260232) (lf 761939) (lf 761939)) (lf 3187075)) (node (node (lf 118207768879251) (lf 9371846792941266337816) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953559221) (lf 13422395464) (lf 12953559221) (lf 12953559221)) (node (lf 1153045214564942040) (lf 1044916484390387732) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3227973)) (node (node (lf 10551960982613777399822) (lf 1144046257217454108) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 48933166948361) (lf 1130511268005314572) (lf 48933166948361) (lf 48933166948361)) (node (lf 132506789388489) (lf 9445777892120896274470) (lf 132506789388489) (lf 132506789388489)) (lf 3391869))))) (node (node (node (node (node (lf 548869) (lf 3539325) (lf 548869) (lf 548869)) (node (lf 999903581552459918) (lf 8264898036627138740254) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 57730333745161) (lf 1130531059214909452) (lf 57730333745161) (lf 57730333745161)) (node (lf 8855486620552901755048) (lf 9445831945212029468728) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 110510650499205) (lf 83572548010008) (lf 110510650499205) (lf 110510650499205)) (node (lf 7315234859) (lf 9371729708147047514152) (lf 7315234859) (lf 7315234859)) (node (lf 119311307530389) (lf 882796796832153638) (lf 119311307530389) (lf 119311307530389)) (lf 7852564533)) (node (node (lf 79724123619464) (lf 14228258900) (lf 79724123619464) (lf 79724123619464)) (node (lf 16577405095) (lf 1008901980485681198) (lf 16577405095) (lf 16577405095)) (node (lf 12765570287955020955674) (lf 118756383326216) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3416479)) (node (node (lf 118207768879239) (lf 7896161310237346398232) (lf 118207768879239) (lf 118207768879239)) (node (lf 12684992669) (lf 16107765832) (lf 12684992669) (lf 12684992669)) (node (lf 140752589652184) (lf 101165136543766) (lf 140752589652184) (lf 140752589652184)) (lf 3293515))) (node (node (node (lf 4630585349) (lf 954846689523949592) (lf 4630585349) (lf 4630585349)) (node (lf 125355869667460) (lf 783713201681711134) (lf 125355869667460) (lf 125355869667460)) (node (lf 1663115) (lf 1130537656418992142) (lf 1663115) (lf 1663115)) (lf 13429720636300764741676)) (node (node (lf 5033287691) (lf 774706006990356510) (lf 5033287691) (lf 5033287691)) (node (lf 7449468967) (lf 9371909852132142661672) (lf 7449468967) (lf 7449468967)) (node (lf 65426915254295) (lf 972878684984377400) (lf 65426915254295) (lf 65426915254295)) (lf 17114783987)) (node (node (lf 29139004465171) (lf 6420178589958019465240) (lf 29139004465171) (lf 29139004465171)) (node (lf 1405154423310975000) (lf 139649654702126) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1810525) (lf 1044909887320621064) (lf 1810525) (lf 1810525)) (lf 3178773)) (node (node (lf 48932092846103) (lf 7822131141761518780444) (lf 48932092846103) (lf 48932092846103)) (node (lf 17114325167) (lf 16107864148) (lf 17114325167) (lf 17114325167)) (node (lf 7315726437) (lf 107764488110136) (lf 7315726437) (lf 7315726437)) (lf 3359067))) (node (node (node (lf 1006706695) (lf 963857187447791646) (lf 1006706695) (lf 1006706695)) (node (lf 3825541159) (lf 7896071241543333707806) (lf 3825541159) (lf 3825541159)) (node (lf 16040681615) (lf 10403102742) (lf 16040681615) (lf 16040681615)) (lf 132507192090799)) (node (node (lf 86321394720901) (lf 900814493138354220) (lf 86321394720901) (lf 86321394720901)) (node (lf 167128854790184) (lf 8265006130714777223212) (lf 167128854790184) (lf 167128854790184)) (node (lf 1777753) (lf 1153029267149291588) (lf 1777753) (lf 1777753)) (lf 70927023792239)) (node (node (lf 86321931657349) (lf 9371720692151699734552) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564861) (lf 123157382692916) (lf 1564861) (lf 1564861)) (node (lf 6510338135) (lf 8560172032700990390284) (lf 6510338135) (lf 6510338135)) (lf 3408159)) (node (node (lf 119309428007061) (lf 94568469331996) (lf 119309428007061) (lf 119309428007061)) (node (lf 55531042086981) (lf 1130494775062216712) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 15570108496) (lf 1892455) (lf 1892455)) (lf 3260771))) (node (node (node (lf 1368199) (lf 13422362691) (lf 1368199) (lf 1368199)) (node (lf 15637881001) (lf 9371909846634584522782) (lf 15637881001) (lf 15637881001)) (node (lf 16309182611) (lf 16845930564) (lf 16309182611) (lf 16309182611)) (lf 141303419363561)) (node (node (lf 87420906365063) (lf 1144013271063314484) (lf 87420906365063) (lf 87420906365063)) (node (lf 64325255864341) (lf 1144046258291195948) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441666201) (lf 1130534363923857512) (lf 119311441666201) (lf 119311441666201)) (lf 8657838145)) (node (node (lf 1237015) (lf 7379562404179991855128) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 8265105220901695832128) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 9932767252) (lf 1843297) (lf 1843297)) (lf 3359035)) (node (node (lf 10478164998020038606868) (lf 900805692481929244) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 15503909065) (lf 1130538755527983112) (lf 15503909065) (lf 15503909065)) (node (lf 1892519) (lf 135255768875116) (lf 1892519) (lf 1892519)) (lf 3482023)))) (node (node (node (node (lf 548883) (lf 3441023) (lf 548883) (lf 548883)) (node (lf 417827) (lf 6420241643651337650206) (lf 417827) (lf 417827)) (node (lf 13490495625) (lf 1130537656284774412) (lf 13490495625) (lf 13490495625)) (node (lf 7449976939) (lf 8560262135479863541828) (lf 7449976939) (lf 7449976939))) (node (node (lf 92919001391241) (lf 1143997877900525592) (lf 92919001391241) (lf 92919001391241)) (node (lf 15906218155) (lf 864783492532666408) (lf 15906218155) (lf 15906218155)) (node (lf 121510599237781) (lf 972868789379727398) (lf 121510599237781) (lf 121510599237781)) (lf 134705544077493)) (node (node (lf 9731932296) (lf 1144031962760986710) (lf 9731932296) (lf 9731932296)) (node (lf 16577257623) (lf 7896161322331974303790) (lf 16577257623) (lf 16577257623)) (node (lf 2056413) (lf 135249057988616) (lf 2056413) (lf 2056413)) (lf 3547567)) (node (node (lf 14429642899) (lf 117657945423896) (lf 14429642899) (lf 14429642899)) (node (lf 8523358271) (lf 14227767372) (lf 8523358271) (lf 8523358271)) (node (lf 843843) (lf 134150485868566) (lf 843843) (lf 843843)) (lf 3244369))) (node (node (node (lf 9592613174099549683717) (lf 756690501989851164) (lf 9592613174099549683717) (lf 9592613174099549683717)) (node (lf 10846892702916925472774) (lf 1080959578684112926) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 59928551710733) (lf 747682760227078164) (lf 59928551710733) (lf 59928551710733)) (lf 1080994218402152620)) (node (node (lf 11476787339) (lf 10604380190) (lf 11476787339) (lf 11476787339)) (node (lf 131404458746023) (lf 16107503656) (lf 131404458746023) (lf 131404458746023)) (node (lf 103367511432038939215151126) (lf 1153022670079524920) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17114783959)) (node (node (lf 46732801155093) (lf 7084306412609045069848) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953526441) (lf 1080969475765305396) (lf 12953526441) (lf 12953526441)) (node (lf 6510321693) (lf 9445705818034183798792) (lf 6510321693) (lf 6510321693)) (lf 3211543)) (node (node (lf 48932092846089) (lf 86871887822876) (lf 48932092846089) (lf 48932092846089)) (node (lf 11806492703664705601592) (lf 1144046261109768278) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315693637) (lf 129754720993336) (lf 7315693637) (lf 7315693637)) (lf 3539291))) (node (node (node (lf 2617368583) (lf 11543085091) (lf 2617368583) (lf 2617368583)) (node (lf 57728185999399) (lf 9371810767442782191646) (lf 57728185999399) (lf 57728185999399)) (node (lf 53331750395977) (lf 85222218137622) (lf 53331750395977) (lf 53331750395977)) (lf 140203907735727)) (node (node (lf 702640716170477700) (lf 1144008873016803372) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7717953587) (lf 1080973873275011116) (lf 7717953587) (lf 7717953587)) (node (lf 53332287348809) (lf 138004279394384) (lf 53332287348809) (lf 53332287348809)) (lf 141304358953199)) (node (node (lf 117108257235077) (lf 7895990173451506008088) (lf 117108257235077) (lf 117108257235077)) (node (lf 2056381) (lf 900825483691229248) (lf 2056381) (lf 2056381)) (node (lf 6376054815) (lf 8707836057283482812428) (lf 6376054815) (lf 6376054815)) (lf 3162407)) (node (node (lf 972878684850667668) (lf 9371729701549977747484) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 97926681079912863791333380) (lf 1130511267736879112) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986864231) (lf 16509747280) (lf 7986864231) (lf 7986864231)) (lf 3211625))) (node (node (node (lf 9740205143286557491204) (lf 1144030862041055299) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1400875) (lf 1144046257351671838) (lf 1400875) (lf 1400875)) (node (lf 64327403610181) (lf 15570526312) (lf 64327403610181) (lf 64327403610181)) (lf 140753663541484)) (node (node (lf 10671497359) (lf 131954281414720) (lf 10671497359) (lf 10671497359)) (node (lf 12685090997) (lf 98967723868206) (lf 12685090997) (lf 12685090997)) (node (lf 123709622395033) (lf 76974940848136) (lf 123709622395033) (lf 123709622395033)) (lf 141303419248833)) (node (node (lf 47830836371475) (lf 8265006119719660945432) (lf 47830836371475) (lf 47830836371475)) (node (lf 532541) (lf 1080987068756918336) (lf 532541) (lf 532541)) (node (lf 12986944728738600517712) (lf 134150351650836) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3375425)) (node (node (lf 846763051944411276) (lf 116558702215196) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1892487) (lf 1130484879725854732) (lf 1892487) (lf 1892487)) (node (lf 13282128667113555558440) (lf 140753863966836) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3211639)))) (node (node (node (node (lf 1204357) (lf 86871082819614) (lf 1204357) (lf 1204357)) (node (lf 12148088965) (lf 7895981169550786134046) (lf 12148088965) (lf 12148088965)) (node (lf 119310502109321) (lf 747682759824424974) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906726059) (lf 9445777908613570691140) (lf 15906726059) (lf 15906726059))) (node (node (lf 6198790635083801870468) (lf 864776900026302492) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15906218125) (lf 1080973873006575656) (lf 15906218125) (lf 15906218125)) (node (lf 134704470204565) (lf 1130533259983028262) (lf 134704470204565) (lf 134704470204565)) (lf 1103514964915290292)) (node (node (lf 10134659219) (lf 17046831230) (lf 10134659219) (lf 10134659219)) (node (lf 1107986675349635222) (lf 8265105211006091182126) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 2056415) (lf 7231952413996934955016) (lf 2056415) (lf 2056415)) (lf 3227913)) (node (node (lf 14429642887) (lf 139648178307096) (lf 14429642887) (lf 14429642887)) (node (lf 1581247) (lf 15033172044) (lf 1581247) (lf 1581247)) (node (lf 1892581) (lf 9445777883324803252246) (lf 1892581) (lf 1892581)) (lf 3375445))) (node (node (node (lf 13221568645) (lf 963856087936163868) (lf 13221568645) (lf 13221568645)) (node (lf 11745435815) (lf 7379508364282998194206) (lf 11745435815) (lf 11745435815)) (node (lf 59928551661581) (lf 1130511268542185492) (lf 59928551661581) (lf 59928551661581)) (lf 1957999)) (node (node (lf 24740957888523) (lf 864783497096069160) (lf 24740957888523) (lf 24740957888523)) (node (lf 1071952929991475342) (lf 95669054717996) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14967054551) (lf 1130522266879852612) (lf 14967054551) (lf 14967054551)) (lf 2056435)) (node (node (lf 83417800140907063963435012) (lf 9371702677753190219800) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106115288703129) (lf 109963242962996) (lf 106115288703129) (lf 106115288703129)) (node (lf 761933) (lf 101164465455116) (lf 761933) (lf 761933)) (lf 3424537)) (node (node (lf 10330573028832560971784) (lf 7895963154052764991516) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 140750441922748) (lf 17047617662) (lf 140750441922748) (lf 140750441922748)) (node (lf 15638241477) (lf 13153992772) (lf 15638241477) (lf 15638241477)) (lf 3440993))) (node (node (node (lf 10134560903) (lf 954862082686738484) (lf 10134560903) (lf 10134560903)) (node (lf 7046766601) (lf 954849988058906654) (lf 7046766601) (lf 7046766601)) (node (lf 5839167571) (lf 1130533258909286422) (lf 5839167571) (lf 5839167571)) (lf 16040943791)) (node (node (lf 774704907479523460) (lf 954858788178526254) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16308936883) (lf 1080980470344876076) (lf 16308936883) (lf 16308936883)) (node (lf 53332287332377) (lf 140747891277904) (lf 53332287332377) (lf 53332287332377)) (lf 9445881521099734106302)) (node (node (lf 117110136348821) (lf 7084360455804573614104) (lf 117110136348821) (lf 117110136348821)) (node (lf 2056383) (lf 131954280857664) (lf 2056383) (lf 2056383)) (node (lf 17114603743) (lf 135249460641806) (lf 17114603743) (lf 17114603743)) (lf 3178801)) (node (node (lf 237595) (lf 98966515908636) (lf 237595) (lf 237595)) (node (lf 125358554284229) (lf 1044920334828765192) (lf 125358554284229) (lf 125358554284229)) (node (lf 16577798375) (lf 130856380121176) (lf 16577798375) (lf 16577798375)) (lf 3195245))) (node (node (node (lf 9740205152083657170948) (lf 1144031961552699459) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11745468587) (lf 7379472340983537303592) (lf 11745468587) (lf 11745468587)) (node (lf 102762974726248130400632900) (lf 16846274670) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7852679251)) (node (node (lf 11745222795) (lf 131954818285640) (lf 11745222795) (lf 11745222795)) (node (lf 16443154581) (lf 1080969475362652206) (lf 16443154581) (lf 16443154581)) (node (lf 1008925627905540248) (lf 666607517010395144) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 1157564758318907584)) (node (node (lf 10256777031044749778950) (lf 7896107267041817853976) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 4094009373) (lf 139650862661696) (lf 4094009373) (lf 4094009373)) (node (lf 12987084341976316444752) (lf 882786896194338836) (lf 12987084341976316444752) (lf 12987084341976316444752)) (lf 3547567)) (node (node (lf 8117414155484147122316) (lf 123155772080156) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57729796874309) (lf 1130494775330652172) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789404873) (lf 8560172046994641551398) (lf 132506789404873) (lf 132506789404873)) (lf 3187075)))) (node (node (node (node (lf 80273610948740) (lf 1179683) (lf 80273610948740) (lf 80273610948740)) (node (lf 15369412781) (lf 9371720695450234617886) (lf 15369412781) (lf 15369412781)) (node (lf 7181279307) (lf 1130522263255973902) (lf 7181279307) (lf 7181279307)) (node (lf 7315742765) (lf 1153049056546455632) (lf 7315742765) (lf 7315742765))) (node (node (lf 7379454317793767399558) (lf 131951865495580) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 3154468879) (lf 11274911784) (lf 3154468879) (lf 3154468879)) (node (lf 9002984002601856041108) (lf 882806692436803640) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 69826975162455)) (node (node (lf 14161207443) (lf 702645109854011416) (lf 14161207443) (lf 14161207443)) (node (lf 35737953542185) (lf 1080987067548958766) (lf 35737953542185) (lf 35737953542185)) (node (lf 1728667) (lf 7969876220142187741192) (lf 1728667) (lf 1728667)) (lf 3244301)) (node (node (lf 31337759301653) (lf 6641539521041959993372) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564847) (lf 1080981572540874836) (lf 1564847) (lf 1564847)) (node (lf 1990887) (lf 127554489745446) (lf 1990887) (lf 1990887)) (lf 3359063))) (node (node (node (lf 1220741) (lf 774706001822973982) (lf 1220741) (lf 1220741)) (node (lf 11745419399) (lf 9371756724247253647390) (lf 11745419399) (lf 11745419399)) (node (lf 100344827939107644646129676) (lf 1044920335634071572) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1648386740300103726)) (node (node (lf 9887797121270128132100) (lf 11275468840) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3154485289) (lf 98967589650476) (lf 3154485289) (lf 3154485289)) (node (lf 16577650899) (lf 1071964473856475204) (lf 16577650899) (lf 16577650899)) (lf 1711438234930348092)) (node (node (lf 117108257235091) (lf 774702703892070424) (lf 117108257235091) (lf 117108257235091)) (node (lf 516157) (lf 116560312827956) (lf 516157) (lf 516157)) (node (lf 15101304989) (lf 129751768203276) (lf 15101304989) (lf 15101304989)) (lf 3473693)) (node (node (lf 119307280507017) (lf 6641602571436743295004) (lf 119307280507017) (lf 119307280507017)) (node (lf 614467) (lf 698139315229851656) (lf 614467) (lf 614467)) (node (lf 1941733) (lf 134153572876356) (lf 1941733) (lf 1941733)) (lf 3539297))) (node (node (node (lf 11208351879) (lf 954868679756505152) (lf 11208351879) (lf 11208351879)) (node (lf 15637749927) (lf 1080980469405351966) (lf 15637749927) (lf 15637749927)) (node (lf 16309199059) (lf 16845684774) (lf 16309199059) (lf 16309199059)) (lf 17114718383)) (node (node (lf 1215997189164187654) (lf 864790094165835828) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1482805) (lf 1080987067414741036) (lf 1482805) (lf 1482805)) (node (lf 119311441764553) (lf 1130534362850115672) (lf 119311441764553) (lf 119311441764553)) (lf 2105473)) (node (node (lf 7822230220957885309074) (lf 7896017195049270280216) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1400987) (lf 8265096213702441074752) (lf 1400987) (lf 1400987)) (node (lf 14967038111) (lf 1071934784022380558) (lf 14967038111) (lf 14967038111)) (lf 3195187)) (node (node (lf 1269907) (lf 8265006121918684200988) (lf 1269907) (lf 1269907)) (node (lf 125358554259588) (lf 1130534357481406472) (lf 125358554259588) (lf 125358554259588)) (node (lf 1958119) (lf 134155988795496) (lf 1958119) (lf 1958119)) (lf 3244399))) (node (node (node (lf 92919001325703) (lf 702645114417414168) (lf 92919001325703) (lf 92919001325703)) (node (lf 15772016811) (lf 9371720700947792756776) (lf 15772016811) (lf 15772016811)) (node (lf 102762974726246480931749908) (lf 16846340214) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 9224480056519836713138)) (node (node (lf 11745353871) (lf 117657408553036) (lf 11745353871) (lf 11745353871)) (node (lf 16577405107) (lf 1080973873409228846) (lf 16577405107) (lf 16577405107)) (node (lf 761931) (lf 91268592222216) (lf 761931) (lf 761931)) (lf 3227907)) (node (node (lf 87421443301511) (lf 954846689524023320) (lf 87421443301511) (lf 87421443301511)) (node (lf 12953559213) (lf 116561655005256) (lf 12953559213) (lf 12953559213)) (node (lf 123709958095064) (lf 1098959680724140052) (lf 123709958095064) (lf 123709958095064)) (lf 3293509)) (node (node (lf 86441664369572064459407374) (lf 139648446742556) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 57729259970569) (lf 85221547048972) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789388457) (lf 882806687403638840) (lf 132506789388457) (lf 132506789388457)) (lf 3416479))))) (node (node (node (node (node (lf 155655) (lf 3359103) (lf 155655) (lf 155655)) (node (lf 8191210140077751713934) (lf 1080956280149180446) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 99135754527527676485861384) (lf 1071941932861472780) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1049465172316979368) (lf 972885277557784644) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 92919001325701) (lf 954846693550620696) (lf 92919001325701) (lf 92919001325701)) (node (lf 7315234829) (lf 7822230227550390878248) (lf 7315234829) (lf 7315234829)) (node (lf 117112149942421) (lf 1130511269750145062) (lf 117112149942421) (lf 117112149942421)) (lf 7852433461)) (node (node (lf 79724123619464) (lf 1144030863249358932) (lf 79724123619464) (lf 79724123619464)) (node (lf 16577405079) (lf 131953072898094) (lf 16577405079) (lf 16577405079)) (node (lf 1827037) (lf 127552476479496) (lf 1827037) (lf 1827037)) (lf 3449251)) (node (node (lf 14429659287) (lf 116558433779736) (lf 14429659287) (lf 14429659287)) (node (lf 1564735) (lf 139651399532616) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 118757322850326) (lf 843877) (lf 843877)) (lf 3457357))) (node (node (node (lf 1409392645) (lf 10200834072) (lf 1409392645) (lf 1409392645)) (node (lf 125356406538372) (lf 7822203200455068467230) (lf 125356406538372) (lf 125356406538372)) (node (lf 44535388921925) (lf 698140415546802196) (lf 44535388921925) (lf 44535388921925)) (lf 132507057873069)) (node (node (lf 9597722763) (lf 783713206245113886) (lf 9597722763) (lf 9597722763)) (node (lf 7449468943) (lf 1080987067146305576) (lf 7449468943) (lf 7449468943)) (node (lf 65426781003799) (lf 1130531062167699512) (lf 65426781003799) (lf 65426781003799)) (lf 16577880279)) (node (node (lf 46731190509587) (lf 7084261376612771282968) (lf 46731190509587) (lf 46731190509587)) (node (lf 12953526453) (lf 864790089602433076) (lf 12953526453) (lf 12953526453)) (node (lf 6510321749) (lf 1062924286098538504) (lf 6510321749) (lf 6510321749)) (lf 3195157)) (node (node (lf 31337759285257) (lf 7895918118056491204636) (lf 31337759285257) (lf 31337759285257)) (node (lf 17114325151) (lf 139652204838996) (lf 17114325151) (lf 17114325151)) (node (lf 7852597349) (lf 12348686392) (lf 7852597349) (lf 7852597349)) (lf 3391835))) (node (node (node (lf 1543577607) (lf 131951999082526) (lf 1543577607) (lf 1543577607)) (node (lf 2751782921) (lf 8265006123018195828766) (lf 2751782921) (lf 2751782921)) (node (lf 1826959) (lf 747682760361295894) (lf 1826959) (lf 1826959)) (lf 16175194343)) (node (node (lf 95117487743109) (lf 94567664287788) (lf 95117487743109) (lf 95117487743109)) (node (lf 167130062766124) (lf 1080969475228434476) (lf 167130062766124) (lf 167130062766124)) (node (lf 53332287348821) (lf 118757658394704) (lf 53332287348821) (lf 53332287348821)) (lf 14093889002893308837950)) (node (node (lf 99516339658901) (lf 7084333434206809341976) (lf 99516339658901) (lf 99516339658901)) (node (lf 1548467) (lf 16107601972) (lf 1548467) (lf 1548467)) (node (lf 8523620447) (lf 972854491232206860) (lf 8523620447) (lf 8523620447)) (lf 3440927)) (node (node (lf 119309428007049) (lf 9371720694350722990108) (lf 119309428007049) (lf 119309428007049)) (node (lf 46734412128261) (lf 828747552714588168) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449944167) (lf 15838576720) (lf 7449944167) (lf 7449944167)) (lf 3309923))) (node (node (node (lf 1122313) (lf 116553870311491) (lf 1122313) (lf 1122313)) (node (lf 15637749897) (lf 123155906297886) (lf 15637749897) (lf 15637749897)) (node (lf 1089988771796639890) (lf 2056272) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 141303419347177)) (node (node (lf 96216999387271) (lf 105562780565568) (lf 96216999387271) (lf 96216999387271)) (node (lf 11363464596172608782356) (lf 139649520484396) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 123709622493385) (lf 1130537662458789992) (lf 123709622493385) (lf 123709622493385)) (lf 141304358904033)) (node (node (lf 17044108140563) (lf 864774696439644184) (lf 17044108140563) (lf 17044108140563)) (node (lf 4362575925) (lf 1080981571198697536) (lf 4362575925) (lf 4362575925)) (node (lf 53332690018385) (lf 118757188632596) (lf 53332690018385) (lf 53332690018385)) (lf 3391803)) (node (node (lf 10478164998020038606860) (lf 109961632350236) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 14430052487) (lf 1153006725885853704) (lf 14430052487) (lf 14430052487)) (node (lf 1908841) (lf 140753327095916) (lf 1908841) (lf 1908841)) (lf 3178869)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506559) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148121769) (lf 6641602572536254922782) (lf 12148121769) (lf 12148121769)) (node (lf 15638143177) (lf 1107970729880502284) (lf 15638143177) (lf 15638143177)) (node (lf 7449960523) (lf 8707836088069808390212) (lf 7449960523) (lf 7449960523))) (node (node (lf 110511187435657) (lf 756690508969213980) (lf 110511187435657) (lf 110511187435657)) (node (lf 130303739125901) (lf 8265006128515753967656) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311307415701) (lf 1130522264866586662) (lf 119311307415701) (lf 119311307415701)) (lf 134706416615636)) (node (node (lf 1543675923) (lf 15033565280) (lf 1543675923) (lf 1543675923)) (node (lf 855785096216887446) (lf 1080980470479093806) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1810587) (lf 140746616209416) (lf 1810587) (lf 1810587)) (lf 3358983)) (node (node (lf 10671546503) (lf 9371909843336049639448) (lf 10671546503) (lf 10671546503)) (node (lf 4228243487) (lf 131955757334604) (lf 4228243487) (lf 4228243487)) (node (lf 876611) (lf 135249997512726) (lf 876611) (lf 876611)) (lf 3293521))) (node (node (node (lf 9463472261) (lf 810733698323603484) (lf 9463472261) (lf 9463472261)) (node (lf 10847144907794660253730) (lf 95668115193886) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 59928820162629) (lf 1130494775867523092) (lf 59928820162629) (lf 59928820162629)) (lf 131957302050988)) (node (node (lf 13624270987) (lf 1144001176435408926) (lf 13624270987) (lf 13624270987)) (node (lf 131403384938639) (lf 139649252048936) (lf 131403384938639) (lf 131403384938639)) (node (lf 12618104422856315822102) (lf 107762542051396) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 16577781975)) (node (node (lf 29139004465157) (lf 7895963151853741735960) (lf 29139004465157) (lf 29139004465157)) (node (lf 12953526425) (lf 105565196386356) (lf 12953526425) (lf 12953526425)) (node (lf 6241820749) (lf 9445777875628221857800) (lf 6241820749) (lf 6241820749)) (lf 3277079)) (node (node (lf 10330573028832560988180) (lf 9371657643955939688476) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 106115624304824) (lf 139652339056726) (lf 106115624304824) (lf 106115624304824)) (node (lf 7852564549) (lf 134152767569976) (lf 7852564549) (lf 7852564549)) (lf 3318163))) (node (node (node (lf 2617434119) (lf 11543273516) (lf 2617434119) (lf 2617434119)) (node (lf 57727112241161) (lf 7822320294045380313118) (lf 57727112241161) (lf 57727112241161)) (node (lf 184723389907016) (lf 137998776270870) (lf 184723389907016) (lf 184723389907016)) (lf 16175194287)) (node (node (lf 774698310208405636) (lf 864786795630952494) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11289920812058490978322) (lf 109962706092076) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 53332287348761) (lf 130852286480464) (lf 53332287348761) (lf 53332287348761)) (lf 141304358953151)) (node (node (lf 117110136316053) (lf 1080959578281459736) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564851) (lf 109964048269376) (lf 1564851) (lf 1564851)) (node (lf 8523603999) (lf 91268994875406) (lf 8523603999) (lf 8523603999)) (lf 3309863)) (node (node (lf 7969822186296669536392) (lf 7084360458003596869660) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 97926681115941660810297348) (lf 85221278613512) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927719) (lf 17180917840) (lf 7449927719) (lf 7449927719)) (lf 3228009))) (node (node (node (lf 9740205152082650513412) (lf 131955757334595) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3154485291) (lf 139648580960286) (lf 3154485291) (lf 3154485291)) (node (lf 48933972254741) (lf 16846225512) (lf 48933972254741) (lf 48933972254741)) (lf 140753663541480)) (node (node (lf 11745239183) (lf 12886081600) (lf 11745239183) (lf 11745239183)) (node (lf 12416622741) (lf 9371756733043346669614) (lf 12416622741) (lf 12416622741)) (node (lf 1008925627905638600) (lf 7231754255613330292744) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 141304291786976)) (node (node (lf 47830836371463) (lf 105563317338136) (lf 47830836371463) (lf 47830836371463)) (node (lf 4094074925) (lf 123158187999296) (lf 4094074925) (lf 4094074925)) (node (lf 12987084341976450695256) (lf 135249863294996) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3408193)) (node (node (lf 990878240020267148) (lf 1080981568782778396) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 126458200129670) (lf 698140415009931276) (lf 126458200129670) (lf 126458200129670)) (node (lf 13282128667113555558440) (lf 7231952430489609371686) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3252619)))) (node (node (node (node (lf 1138823) (lf 9664299075) (lf 1138823) (lf 1138823)) (node (lf 15369412777) (lf 8264916051025648255006) (lf 15369412777) (lf 15369412777)) (node (lf 128107668906121) (lf 1130494775464869902) (lf 128107668906121) (lf 128107668906121)) (node (lf 9224444023324234301610) (lf 1044953867785797712) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7379382255801213173892) (lf 900805697045331996) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130304812884109) (lf 109962437656616) (lf 130304812884109) (lf 130304812884109)) (node (lf 9003002018649834406084) (lf 1130534359494672422) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 134705476960436)) (node (node (lf 12013707411) (lf 6420169582758764707864) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974287171734) (lf 1080981569990737966) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1826971) (lf 828737103596027912) (lf 1826971) (lf 1826971)) (lf 3260681)) (node (node (lf 7895918115861830975622) (lf 6198817663272125448220) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953575599) (lf 1144037459110920268) (lf 12953575599) (lf 12953575599)) (node (lf 1925349) (lf 107763280150566) (lf 1925349) (lf 1925349)) (lf 3391829))) (node (node (node (lf 10000375941) (lf 10469269532) (lf 10000375941) (lf 10000375941)) (node (lf 96218610196615) (lf 810734799445983262) (lf 96218610196615) (lf 96218610196615)) (node (lf 100344827939109294114947140) (lf 85222083919892) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 69826438324271)) (node (node (lf 42333143932939) (lf 900812294115098664) (lf 42333143932939) (lf 42333143932939)) (node (lf 1071961176664260750) (lf 9371729710346070769708) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16577667287) (lf 1044942876092203076) (lf 16577667287) (lf 16577667287)) (lf 2056427)) (node (node (lf 83418980840614172431630340) (lf 6420241640352802766872) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716973658265) (lf 954862082686812212) (lf 101716973658265) (lf 101716973658265)) (node (lf 6241755165) (lf 107761535320076) (lf 6241755165) (lf 6241755165)) (lf 3375389)) (node (node (lf 84122774184073) (lf 1080956280014962716) (lf 84122774184073) (lf 84122774184073)) (node (lf 140750441922744) (lf 698134917183275016) (lf 140750441922744) (lf 140750441922744)) (node (lf 1908965) (lf 118760409858116) (lf 1908965) (lf 1908965)) (lf 3473761))) (node (node (node (lf 11208302727) (lf 12080021539) (lf 11208302727) (lf 11208302727)) (node (lf 57728185999369) (lf 131951999156254) (lf 57728185999369) (lf 57728185999369)) (node (lf 7718232147) (lf 1098963531296833558) (lf 7718232147) (lf 7718232147)) (lf 17114718439)) (node (node (lf 1171471) (lf 131953073455150) (lf 1171471) (lf 1171471)) (node (lf 1466515) (lf 116559775957036) (lf 1466515) (lf 1466515)) (node (lf 48933972287513) (lf 1044953871208480856) (lf 48933972287513) (lf 48933972287513)) (lf 9445881521099733975230)) (node (node (lf 117110136283269) (lf 7379508360984463310872) (lf 117110136283269) (lf 117110136283269)) (node (lf 1466539) (lf 12885524544) (lf 1466539) (lf 1466539)) (node (lf 15101321375) (lf 747675608838094862) (lf 15101321375) (lf 15101321375)) (lf 3211569)) (node (node (lf 253979) (lf 9371756723147742019612) (lf 253979) (lf 253979)) (node (lf 116561655931012) (lf 1130531058946473992) (lf 116561655931012) (lf 116561655931012)) (node (lf 1908967) (lf 134154915053656) (lf 1908967) (lf 1908967)) (lf 3244397))) (node (node (node (lf 84122371432583) (lf 15033172035) (lf 84122371432583) (lf 84122371432583)) (node (lf 11611234443) (lf 8264916056523206393896) (lf 11611234443) (lf 11611234443)) (node (lf 102762089264516544363790356) (lf 16375513115) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16577896691)) (node (node (lf 96217938911367) (lf 13422952520) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857885867424759956) (lf 105564793733166) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1008925627771322520) (lf 8559955857719852957704) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 141303352131776)) (node (node (lf 87421443301523) (lf 1080973871932833816) (lf 87421443301523) (lf 87421443301523)) (node (lf 499757) (lf 954873077803089992) (lf 499757) (lf 499757)) (node (lf 141302345490649) (lf 8560172037099036901396) (lf 141302345490649) (lf 141302345490649)) (lf 3178821)) (node (node (lf 10551960965571011592206) (lf 9371954881531346681884) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 44535120437257) (lf 828747552983023628) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789404841) (lf 1071947978161913894) (lf 132506789404841) (lf 132506789404841)) (lf 3219847)))) (node (node (node (node (lf 1089541) (lf 1179715) (lf 1089541) (lf 1089541)) (node (lf 15369412741) (lf 6641611579735509680158) (lf 15369412741) (lf 15369412741)) (node (lf 5167996939) (lf 1044920335231418382) (lf 5167996939) (lf 5167996939)) (node (lf 7315693645) (lf 9445777919608686968920) (lf 7315693645) (lf 7315693645))) (node (node (lf 7379454317793767399556) (lf 10470162460) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 7449468971) (lf 116559507521576) (lf 7449468971) (lf 7449468971)) (node (lf 9003002017000365523092) (lf 1130511270958104632) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 13798732086116386390102)) (node (node (lf 7748434236364146507923) (lf 7895909108658213191704) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953542169) (lf 123156980039726) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056395) (lf 8560172030501967134728) (lf 2056395) (lf 2056395)) (lf 3162383)) (node (node (lf 48929945346069) (lf 7084261378811794538524) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564831) (lf 117661971955796) (lf 1564831) (lf 1564831)) (node (lf 1990891) (lf 130853024677926) (lf 1990891) (lf 1990891)) (lf 3408215))) (node (node (node (lf 13221666949) (lf 864777994370547742) (lf 13221666949) (lf 13221666949)) (node (lf 15503581351) (lf 7379562407478526738462) (lf 15503581351) (lf 15503581351)) (node (lf 100344827939109294114897932) (lf 1130531059751780372) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1648386740300070958)) (node (node (lf 86321394720907) (lf 1144006673993547816) (lf 86321394720907) (lf 86321394720907)) (node (lf 4362461229) (lf 9371756731943835041836) (lf 4362461229) (lf 4362461229)) (node (lf 16577716439) (lf 1130534361507938372) (lf 16577716439) (lf 16577716439)) (lf 1711438234393477180)) (node (node (lf 99516339626131) (lf 7895981166252251250712) (lf 99516339626131) (lf 99516339626131)) (node (lf 516147) (lf 1080981570393391156) (lf 516147) (lf 516147)) (node (lf 14832803997) (lf 135249326424076) (lf 14832803997) (lf 14832803997)) (lf 3490077)) (node (node (lf 119309428007063) (lf 7084324429206577840156) (lf 119309428007063) (lf 119309428007063)) (node (lf 680003) (lf 698140414741495816) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 135253084520516) (lf 16443547845) (lf 16443547845)) (lf 3162467))) (node (node (node (lf 1171591) (lf 963875879145463872) (lf 1171591) (lf 1171591)) (node (lf 101716168335497) (lf 116558836432926) (lf 101716168335497) (lf 101716168335497)) (node (lf 14295916691) (lf 12349300792) (lf 14295916691) (lf 14295916691)) (lf 9372026984762366017710)) (node (node (lf 87420906365067) (lf 954862086713409588) (lf 87420906365067) (lf 87420906365067)) (node (lf 31339638579221) (lf 123156845821996) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311441764505) (lf 1153040262265569368) (lf 119311441764505) (lf 119311441764505)) (lf 8658083937)) (node (node (lf 7822230218758660702340) (lf 1080962876816392216) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 2056363) (lf 1080980471687053376) (lf 2056363) (lf 2056363)) (node (lf 2089183) (lf 82473304375316) (lf 2089183) (lf 2089183)) (lf 3424565)) (node (node (lf 1269899) (lf 1080969474154692636) (lf 1269899) (lf 1269899)) (node (lf 1761481) (lf 1098963530357309448) (lf 1761481) (lf 1761481)) (node (lf 16040911015) (lf 135255500439656) (lf 16040911015) (lf 16040911015)) (lf 3285391))) (node (node (node (lf 110511187370119) (lf 756688309945958424) (lf 110511187370119) (lf 110511187370119)) (node (lf 1053937981860438154) (lf 783718699239850024) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 102762974726248130400518164) (lf 17181139072) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 2007157)) (node (node (lf 6420178585566483398790) (lf 16107307084) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12819308711) (lf 109962840309806) (lf 12819308711) (lf 12819308711)) (node (lf 778323) (lf 101164197019656) (lf 778323) (lf 778323)) (lf 3260675)) (node (node (lf 10671562903) (lf 963853888912982040) (lf 10671562903) (lf 10671562903)) (node (lf 12953559197) (lf 117661166649416) (lf 12953559197) (lf 12953559197)) (node (lf 1153045214564942040) (lf 1153002877057892372) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3342661)) (node (node (lf 855771350710796430) (lf 6346436652957855711262) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 57730333810761) (lf 972862741059141644) (lf 57730333810761) (lf 57730333810761)) (node (lf 132506789159081) (lf 8560172056890246201400) (lf 132506789159081) (lf 132506789159081)) (lf 3441021))))))
set_option maxRecDepth 524288 in
private def p30438 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d847358f348e6309343a646a18d423d3c3984f7f9d9217ba7bec39f03fd1e5e3fe87969e6b0eec2d48f349e0b124c78243cf87760f3a7bdc5a70bdd3de610482329eef08242e582329eeb1b343584f73804606a40384f7181ea007279ec2091e793dbe05585229edb16a47b5c5c70bd91f4e38d87d30bd93da63e9871a9d3f197474f4f6383823d8a74cced700d512fe25f8e989e47018c7914ea5890a148a223c4470a45130603184c107dd002600480dc8fe300fc1ec47ed8a8e3a923e0c4d3130d002e2e6860d0d421fb43f887f70ed61f043988593001605ca3eac7f70fa91c7e3fa871e8fbb1fbc3ee4f67850e16b421a86249ecb070c7b1c03101351d463a8876b0fc51f7e37387658aaa1602397c8090eca0d0a38bc72f0fbe1c5a7b0c39b0dd20ed27a0c209048e3d027afc5530af53d760e18031012d12860188094893b127428484a09eb714fc0f74f5986ae0ac27abc395061e0d1c1d74777805611bc08783cf02e61ddc395c7f50e553d5601d83d88c4b18343124f5385e60572791c5d7081e3c8a17dc2fb06c53d4620583d89d3312f4291430b8baa103c74c430986120c2c1b14f4f8ed61fc27a6c7f70f82164a3f5c7f50fd53d2e2eb840b0b6a181a03ac01b01a501ce039800100e93d261dd8025079d3d1e059810c9da31ce43a247799da21de27a2c1eb02c13d0e0128f389e830a8c1184f3f874e158c101474d85ca1d3478f4f3d854a08c279dc59f0d1d3ce61dd85af08da0f3a760c40d1d813cde26f845b09853cd623783ce9e6713dc1ef84f08e331ebc38c4f31837a3cbe02a809a9e5b178418bc05907dd0c5618a834f062d3cae01781011de53ca62d986069e3f082478f4f2787363972390c7ef0e413c962ce8f2389720fba790c011032d3c7e2e5804f04653c763ef872e9e3714ec2a8857c9e33052429f849a9e2f154c2c04f158abe192c3694e79874a39e2789c36d06ee2ae26d4cf131ac206a46d44f13834e06b46b34f11863a3c32787c03904413c364b08323165d3c2e7858d671b5206746c34f0b9e1635840d28d5e9e1706ac0cf8d848d2f1a1c4f646938a76139c2be46338d2e1664349462f8c66165c3174f0990021d4e3f287529e0f170c1144f05890e148a102c34b068a155c1024f0381e60072780c39d061d3bfe08a81969dfb16542cb865e8fa71dac3e94efb822a057a77cc6110c613bde05380fe9deb15642914ef3814e033a778c6b30de53bbe0a08ee89ddb0e5c73e45858a760f722c1c5850a0e160a775c5bf07ba14fc24a8e289dd314fc7144ee78c961bca73dc3a31cf507ce0ec81f29dcb155c2be4ee3814e033222ec45d0cf93b8613b801c9dbf0e5c1d74edd81d2042a3f4c7df0fd13b6e16883629d5306f47544ed98bbe168276bc7730e2112ce08e84b308cd3b5612f8ed38bbe015c1204ed18fee1c4a767c7cf0eb31fbc3ac4ecd8bda3b2e1188ec98ee61f2a3c7c7af0f1d3b1e13a82b09d8b1ffc3ccc7f30f313b0e20a8ec1806a0f6a75fc5a10d6a19ec2914ebd8aca1bda3fdc5d30c051c163fd87050f6615ba75dc36b07590f361dd83cc9d73015404b46798d6a19e275bc3bb0b520fd41e64eb58aa615f233cc6790a451d862d483f90bdd1d36192874d0fea1d82759c275015a03fa758c11502b503562b183a70db10346068801301a91efe1cf87be9d5f1acc2ad86ad0dad3ab61bb86230d7d10fe3dc87bb0ee1080e0ed8202887310e427e843e9d57149c269856a895b12b41dcc7070e8d058e0ea856f08e207920aec15d002a058a1dbc0330b820bc41318226813f0ee41a283b6813b027c008809c9d53015404e4ea7807e0f5a752c5711d471b24750c8070f611cd63f987349d3f0e9436d4e9d8b6a0f5274dc5c70be13a6625b83ee9d2f0b641b14e9585a20c42749c01b032d1b6e35986da9d23010400e4e8f8b760f52746c5bb07b91c9e3fb87269d17170c02083d88efb1ebc3be4e83822e0d8a058c1df01611d0e74187429d1318d415b473f8a7a1cfa743c0fd056d3a161c281f09d0720243d84e8182a6050400e414d827a053400e4e7f81fa39f613a82b683e314fc0f84e7b8ac2076c07e82049cf31acc2af865d0db139de1bf83b48e3b1dec3f7871c9ceb39d437586e716a939d65c986e916a539b60ec8e6c8e531f7c39447d78fde1f5a739c6770d1d39c63fb87788f3b20243ce4e6f8e721eca3d0ce390f651c1e38387a09cdb0dfc0f946d58d661b52735c7790fee1f32734c75f0fe61ffa733c2750565182e2ea86008c1318242ca860a9ccb1c2c4014e638166186472d4e61900e1fe272fc37d075d397619a8e2c85770c641ab82ba9cb709d414c4e599c960eb272bc76f0e731ff439c4e5588aa12b2729c1210cfe126a728c2d11c9f09d41c083629c9b075429c81e49c9738e43b74e498706051c7144e4783e607bc1c1815e9c8b0cc40e84e438a721af2720c14f03a51efe0ed817f04051dce3fa874c8e1b1c343b946fb8df61efc2c94e3f822a007271ec1db040938ee22d849a9c731ff43fd4e378eda38d640487428e93203c3dd8748900f20244034e3381660a62718c3af068e0c42717c3331c5b0dec1d7473f870a07ca385c70b0e7d38ae46580bb120107c60ec814903e138a60ec81f09c4f0754296836b03c938960eb8549071607e22bac09303a515ce2ba84f90ae5) (ReplayFast.packedGroup 6 0x125a846c6c51989422e3ae880ea1130e5c1da5087872e0ada241c4830a45421629e8fb0a0f7154483d508386de14bc05d9081826607a283fc0eb101115fe274853b0afd41f619c809ea0f7136c2bf50798066026a83bc5c1044541d606481f28e671ce439950738b3e18aa716c395064e38b2248c4910c6541c601e8220a0df059434c8312a0db08d4158506b8b6e088a834c53d1cd9419e11182210b2a004412050658a7a07ca831c395065e0eca830c5b720bf00cc1124f9d88263e7282ec04500d538fe02d8e3ea0b7172c0248f78a0b31f442f645af88e616ba7f6c05d1fd9415e38c87d120ab172c2f75053806e3b2c0b0505180460fec803504f880617c281bc5c3206d18f601e863c9e8b00dc7a2504d8b860104801504b855a0902824c03d0b820bd4113490991ea0f7c48450478f3e12a2822c03b07ad410e2e1804107b941061ca8e5ca01b1c64806503f8ede0eb281ec02500e140ee0109039808a01ba81bc04107b51f4e3e9806e896b12d42588522a06b06b40395033891e3a9a802c25d20093d462da8f50888f110c2234f3d8b9e3cf2818c44f0c7f1e3438a463d84ca16dc17782268b1718f42c5863ea05f0b44189502d9dae08c2815c5d72053103c303502780c24012812c5e504810a461768290a047015c04d4eb9837a3ae2810c7990ed1407e2e08226a03b0b441ce83129d9f0b1476785f0a037141c26150198702396a80bc5b7082640562eb8606a02705ec08f501184ce00cc02b9004a01f16dc112500d8fa217c277ac45b1de9402e288857ca013023c0468a96a00f11bc1e74291852208827d3c5d31f4d40162ec85b72007090411382ad044940062e182269fff0d4414c4ffd8b8608927fdc03304413fe62b082029d93172c7644ff78b96093c1184fc980563f227fac5e501de09027f9c90b121e3fc626389049fdf04547c48efe9fdb0abc3f94feb803a062407f4f979f2e3b52752c39f062512362468ea4851f0cbc1d740a9851e18540544fe9872a0ec27f3c56f0eb61eca7f2c5e304813f8e267890a9fc309f42d04fdf8a2214642254fdd9cd617c27edc2a70c75125624a83dc9fb3166c3154fd7863a238a054c0a904fd3f5676a84310be53f4e73585e88e3b0e6c1da40bd8b5a028c0148287017a1c741e64fd19326133c5d54fcf8a763ad27e6c5d30b6219843014fcb885e3ada2f9c5f3089d3f26237822c9f8f0e841b14fc58e72389a7e1c34903e53f062d285e89e9f013c7a74fbf8aa61a4a7dec53b09313eee3b982089d933b247be4fb9805e04227dbc143023d3b560148ed48b5f16bc1e746fd8dfa03727dac5130b013ece2ea86069f630dfc7144faf873207fa7d6c44b1f5702ac0664fa985a6047a7d3c6650c013e9616b811e9f47071c18a472188e62dda37ec7210df91dee289857c8be71e343bd45f18be6161c2f84fa18aae08027cfc59507b13e7602c87ba9f3700d47c94f998ac6081a15dc39d05753e5e7358f749d933b247ba4f959eea16a401587cd1ce20f3a7c9c5b507b13e0e212844a9efb013415185cb04613dd62d485ec9e8317741f74f1185060b7c3844ed588623ada766c5bb07b13b2e05f801c9c8f1bb404f48098aae38f23fec53d03dd1fde33286088feb3ad42a98f848fe7177c12047ef89e613d43f2c53b1e2d1f262b083a71c791ca6394800e8f8f065c1cf87c58ac238f23e1c5e507dd1eee2eb83ee8eef067c3bb41638a5a058a3dcc40d1f051ebe0ec8e468f5b172c76647ab8b4a3dd23d4c5cb1d951e9e0ed8f7c8f4b01247a043cb87523c420f2c1d503c907ee0eb81fa83cf07540f341e983aa07a20f1c1d503c50f261dd83c8845b0eec1e541fd83ae07f20fcc1d703f107de0eb81f6841308241164231841208c2117c209045d1dd61fc8ed48e971dd43a547418eea1d023aec7bb0eb91e263dd87b88ed71eec3c447038ed61c0a391c76b0e451c6e3b5871a8e1f1ebc38747018f5e1c02016c7e500591e1e3f287868ebf1fcc3af475b8ffa1d6a384c7fd0e111d9e404876680a3202402844218fde10823c6c7ef0f190b3e3fb82ce88b31fd422c46ff8fea1bfa37cc7f50df1164e3e485928f271f1c2c947858f8a164a3c1c7c30b2514163d685048ed31ea428247678f4a14123aec7ab0a091d6e3d3850488b31e4c22c44218f061082387c78508410d0e3b483428e131d9c1a142cf8eba0b3a37fc75b059d01463878050805b1c24016400f8dfe003a37ec6fd001d1be637c800e8e031c0400747038e06003a7adc1d91eb53e4629e8ee49e37136c78d4f2580c63c9222ec6b508b93c563598f149f1f0e5c72f473f83b21cfa08fc1dd023d19f635a867c8da71acc36946d78d661b5a36cc6b30db107b60ec81ec83df07640f741f583b207d230bc6b70c2d08060ed8200840f076c10341ff83b607fa721c3791c853a7e2af8e9e898317842604eaf87423aba06ac6b301a93e361ab835106213e2e0bb801c9f13037c00e474d87f21d327c3c53f02bd08ce2e582091efe08ca7c2c50b08953e0e01a8f818b7e0f627bbc64f0cd53cd609081cc852f0a5c1b14ed580563cd2766c2491d99394620884b71e590ab61ce8e5085573b5415582ad05f13dd612985ec9e9f09347bb42f985f20d8a765c24904123a6c1528eca8bb7176c7ba4ecd84120a947664415806a1054798474d8056)) (q (ReplayFast.packedGroup 6 0x12645e9843108de3f341598bdb054a2c024f2d15717aa16c40ee850f0a3a077c4f28243048e09445f98c8919063a4431e902b190a12646168c8d086211bc08688fa93cb2f548ab85b103ba077c4f28bf300922fe43a68c3300de1c443b98f3d188e301a5fcc9e517fa07740ef83f71d222fe24f2cc0b17aa175c1f8852106ba145c1a981df03b6181415989e50895318e0248e991e7918168ab85b103ba077c30886610c5a1814108801c98172f548ab85b103ba077c3a68c0b188f1844330862d003a08447e64c0b8042302c024806f0e221c543b9878d1e7a333c65e8431089d302e0ef81dd003a00f40108c89190a30b4218903100e601ac0d48c471e4632325eac2f303ba077c6018bd5199632446318c9919c60124123802108620fdc03787130e2239c43b983cd0b0e1e946054c998092091c01081dd03be3cf43a7871900de0fdc631ce91196d315e08188b2987707740ec803d05de07140ac4c33804200945fc4c2786960d4c1d748d791ae23b415f88c89817112460f4bdf84ba180a179c2f303ba077c7488b7796ee0ff48af4b77979e0fd45e549e5821a03fa3bfc4df07dd0bce5e0915705e62f7c12a85e703ba0764287851d03be302c6638e91003a32cc20c803d1daa10c424c8c3b0efe27945bb812b0e3601ca605d15717820bcc5ef8c0b04aa07740ef8e91003a00f462b8cbd1866309c74d459f8b3e18c2613c0210f9a1f44738871900e601ac0cc9171184d315e010825518c61f343e88e710e32315c76a807300d606648b88c4c98c73db47ea8cce981709548068c0a98af07740ef8e91003a00f461b8ed51865309e0ee81df189a3a4476a8c4898170084039903b00de066402391710892304a5efcbdf17fd2fae12a85f097bf09540ee81df0b7a3a4400e8bf9003e00f45f58bdf00e601ac0cc917117dd2f7e38987191ce21f442d78f6d1eea302c60385c90b9618446078bf30cee3b62179c2f318c61d360ee81df1d210bce3a68255201a1d3412a90351fba095401285a90eea0f3c79c846918be01cc037819905e601240ec8c991ea630b2179c1d900e606640d18bdf060605741798c5697bf0c0c613474da06a16a45db8bc700521d341218249178645d43ba8f39177a41245ef5175860a2f8c2e48fd28e9b1d342e485cb17c60c145e1474d805216a40ee81d90bde1d343e68bbd1ce20f3c79c846917be0bcc01e8160a06b094c81a87cd0be140d612981dd03be39c43ba85f10fa21c6481a8bbd007a00728b9c6111db145c60ee81db0972065a8b7c5c90bdd45b612581ad00e145ae2b48b948b37166c3184a9988de2a628b4c6e11695459e21888c6a2af455c638406b808e066c03545f38be60f328abcbf1050e0d2c1ae829903ba077c748915715a51f661e6877900dd02f621a80bc8efb1f643be83cca2b700cc8ad516597f20fdc5fe51638a9244ba8b0c5d90481457e2018caea2bb12dc189515b83ba077c00e515987160eb28abd157086610bc5fc515797fa10d4657515582d607da826c5e500ca41328a9c0bb03cd4546198826aa29f053c19b81cea29b134c47b514b8b7616e424b51498dca14ac72c86bea28f14fc05780a70a460d340f951458a5a39a20c8c18b032200728a1c54703aa14b43ad514188b6137424c513f84f60ada89ec39f0aba064c101513b8a8a151c5b55139873e05fc0ff51378aba060410051358aba06041015133873e063c0ff51318a32144c261512f83f644b63a1856ea223137c888512b8a8e15245265129846a0ad2893c5950b3618c433551258166035c084512380f2042a890c55f0dad447e283850b21b544761a49116a237023408644278a06109c23b42b98cba0ad615c8351056944660a48f5aa1e30e0c878511781de193c15b509d80be0fba756c529213a3ab288ac6e72227193488450f78d5a43da888c1490931443e36e8f16a21b16dc114510b8e1a1412884c3a50db1441e29e8e48a20b035c3fa51038dda160a880c39b075d43fe09c90fd88c6047a87dc031013143e61bd83350765435e86b87fea1ef061c18950f58726153c36450f3884a02c2878c14703d942a609090a8a1df0e5c72e508386ea420c3438741100a437a876c53d1d6943ae1bd90889d13035c74450e986f6418a873c53d1e2d41ee29d907a9dd30dfc774443b887614042b550e5846a0aca871c0ef056d43862628582a1bf188c29a86c0a1bb14d475650db8c9e03bc22550d98aa2160286bc79908f1430e21290c2a1ab08f478050d38d4a1aac868c6290c4e1682867c38d0d8d0a3e1ca828ea19b03bc15850cb86e61a1c35e50c9865a0eba859c385019207b409c814500ee023477090b2a18b031c86250c784ea03bc32e83a5056d4316060801ca187038c05850c185a20bda1edc5bb07b542fe34c8165062942f6373858285d30dcc17486bca17719341d282b300ba0ada85ac385216942e622f811ea16f1d043cd50b58a7a41d2859c0c903da0a640a290b18b7a089a857c3790a72186435f50ad86fa4222855c3e90b4142a633f82f6a14f138c75a50a5829e0bda851c53b214313a475a509f80ba0072839c59920e5426e29e909aa13b200c3c4856aa0f3098c83c509b8dda3c5a84cc5570f7d41fe1d1907ea12f0e4c36390958e9207ea849c0b30c320a62734c12903c90ba673482e8a1230554714508f9d16) (ReplayFast.packedGroup 6 0x303c8594c3d8a7e30f2631c24718c52a660248a98918b172c46244fd83b2451a213c4fd084d33561b6914899a701248b64ccf84ba409a665c3f51f2d331e1fa8ec897d315145f44cc58b8e3f02660c5a722dd32f61d090f6996f116c8884cb381ce448a657c54d22a901ae011806a994b153c84b4ca186e239a264ec02b200d11661df84588dff083437f42cf841a0b3a210c3bd08411c3e1de870e8e6306743984c4986ea3122616c54f18592f6e1bc8bda9933018c8b84c918a62432a646c3fb1e8516be01585ae99130ddc86f4c85870a41d2641c53f21210a4601c829098e309247be4c6d8732202262fc37f03e1081e2b08206845316f411444958b7e125262dc0411ff9316613390608f8701943e14c5780823c1a628c5630f7d31361c98e35100e153c61681f90d3205942614c498a6e454a623c537075a395c8a94c439c5207cc0538e80987b2f0c2de82271877054c0fa4c378a9e1fe471a880703f630ce15390f4985b0e4c3634c1f86f214e439c8e3903ca42a47214c1b8a6204ac1bc81e4982b08d47804c138aaa0e8436b4207874603f410344bd8bc212f41f74c118dc6151c2b74c0f819243c2605c6f71cf1301e2a2852d0add2ffe6008bff0a45064e0c987a6895b12b40fc4c038896142c2bd4bfd870607c209bc0a3004e04da5fcc54d02d607e25fbc0d703f52fce2b08bf181da38f25f7c56f1d421b1a5f4c4c71ca92f9e1ce906c97c705fc1cf830e81ab192c06a4bdf85660adc053909e97b714e40f34bd58c3219b236ac3a50c9a1b525e9c3a71f3108a601c8295045101d601b81eb00ea3d125e5c0491fed2efe2de82930449125601f849496ef104c7cd4b5983ba077c3624a8d9efe08c231fc5a907f21eb21edc053177d010e021805922b5010e0218bc086b3017c00e4043808631c454683da80872a3400f8043121a018c02f863f06b20d4c187463f98e209947e6863e951b004401c801e91272a34440812b11252a36099812d10f91b1601c801c8c0b01243d64043808600e40218c7107b7077c0ec829501a5010e033801f00ca2d64135805f00c6010c0088a8d07b6307c2018c1a87b70fc403386c518e218142018b77080a31345fe8c8907b6331c01082a3091e3eec61b871100d518166018c5119221814665802108023eec66b8711187601ac61e4a8d80be019402186c51796300c60f8c910c0a2a325e5c05f00c6019402186c517a630546098be900422f2c0374bd380ca1b145e987110ee63df462d4bd3a0762fc25e5c7110ee63c7a5acc01f00be019403386c516b218145e5805f07c6041c45b4bcb880632241518c1a96b30d4c00f805f06ba0194158806718ad1b16638824317962d643628bc300ca007a5e7c3f11d152f2e2eb82431786007c2d883e30c0d2f0e01c8bc2801300240b94b5996b22f025e3c18703992f0e2de829504492efe080801e96b32d64008802f003d2ede2d8902a96b3090c2de8225052a016400f4b4d8ef23dca546ca8d20752a6612382a303424174546ced7041127960ec81df00720332486c1dd03be019400e4909806e034a47ec257034201ca479c54f03f523162d2824f0bd9225e29c83790d7d1d6671b83ac8e9b019481247299c56227a362c24704aa324231fc5210a2e112a09bc729026d18b621587668c0b307c1518c908ad323cc44b80bb1189007e0ef81dd003e0bce019801c84c303bc083401f85e631b43029157003e09747e6401fa2ae16c40ef81dd0c0a007400f85e506ba145c1a9851d0e9a15a41308303204a40ac18282b70db6130c3dd8ff50c5a18fc6678cc7189a334c252890d0d8a180c3338cd48c7f0fc428b851d09860d4c36d863f197a32cc6608c49094a24244868667211918fe28b851d098618fc5ff8431120118fe1f883530a2e1b6c3ac8c0f18b210c402381a3089e18fc036475987e224042188c0717de1294484890d0cce1b14608462d8a2e14742618bb7179e2f2c5df8bd317c610c425288fc8ad3455c2d886050bca15a41f889e50e9a15a428b875906960d4c36c83b1151a2f3c5ed8bcb178e2f9c1f9843107562f4c5ac830b0c592a3654c8a8d19660fdc6634a8d87f610046574759a2ca2eda2b4c74d03be0774302801d22ae0d2c28b83530a1e2d342078bc317aa199c2ff83b10af6409414d875917fa2fdc5ff8c1104a20eac2b48a8e8eb32f7c12887591966331c66f843107562a323acc251035a01cc38987151ce21d6416483ab19aa3314218803d1f92310a5efc50f0a2e15ec6508c9d195a3294218916a97ab455c2d886050bca2f7a5e1c74d22ae2edc5e78bcb08622e645e3834b06a6199c5f383b107562d5a5a6c74d22ae0d2c1a98bc3176e2f3c5e58bc708622de43338be707620eac5a64bc38a2e1484225860504ba2f0c1288c5e978740945dec0ef116d2a661a9835906163c8c18949e58cce1802316c6c517c518160ee81df17aa27943028e91179e0d4c1ac8bcb07e62f4c1858f23063118165f989e5179e2edc5ea85d722ae16c40ee850f0a3a077c5e186110cc23a4400e8bcb007a18143168431177a103c1088bd309322a625e1cbf313ca2f0c5ea835d03ba0d4c0ef82b317b60a947488bcf176e2f2c2188a7f15f617fc5834bf393ca2f0c5e78bb717aa455c2d8835d03ba0d4c287851d03be090c1228bc71d2218f48158bcb177a))) (q (q (ReplayFast.packedGroup 6 0x6407f524f81f60ad2840c3710a664202906c1792419463e2b0918ea0c3157483051ff86fa0e5c8ff5131a2621922926c31d16dd30ee29f8385019630ea925c687174549261cc8ff8a4030e749004d71825635c2923c559189949161b686bea3773c0c8dd801c9d7f178475f516d878611d2360c3730d812e4e1ce82350726153c60a916d06212b765c98adca48706f410151a38bfa468a920c64b1e0148fe2de862aa47b0dc409491f1194148ee2af85a11db2195c36d52398d5a3cda91bc6dd215948d611a839d0e913e162838f84a46708d4918c39d1ccd47861c691e0a45f119433e522d90221b22864c01b01990ba671a88071d1105d63438531025a0ba20b8c3952191001e0ba800702e148ae8fb8e65192120461bc8810a4530c7c8de8ca09023202c4089227a3f23a92912c02f0199197e2ca865e9c9b1fe439b83711c9a0b8c7215223873248861be83b4a43f1ab474f521d82d606ba90dc5ff0ce146161d09184a4330e5419683b0a42f175c2d05215868e0c4a15dc2350575484e1d09212a42348445f352138dba4522908c3571829483e3279128a3a3474439d51f986f247e2906c2d71829482e1a483aea413035c5f3412f824a04bc38152038b7a480a903c23d0561481601c85b7044d480e0198226a40338d4403906f06ae3a228ffc2751cc6202c3a28e88a3fb07e425286c6a3f7061c2ac8f36a3f31ce471c8e4d05cb0b9472151f786e214cc09981e49cc70de429c87391c72398a744c3931d1147d62ca86909cc72f6c73186bea3e71ce40f25001808240028f8c73b0ebe0b9a8f7c397076147b600a80190129471e01c901e8cb3471c3b646538ca619628f5c03d05ed47a62a7839303f123ce1c988f29e1300cc784518da31a26428f3c6f31b6547961bd8ede9727188c5c951b181fa46c28f1c63501ae0ad28f0d1710d9143ce13d90f2a3b33dc48ec51df88463bd284ac3930a9e4252784d1cf0449196e78482888cab195432d85a0a3bb18d487a51db831e062400e51d9856a44fc11e801c9efb1ad47be51d78bfe19ba8eacbb30dc22dba8e9c4630a4545fe2b0917e8e8f1d1c8e8c735035d42ae2258423215541be2a783931c6a201c83751cf8b820bda8e6c38302a200e40f651cb884a033a74cc2d11d31472671a8cae895b153426584aca38f201c6165195873646528e2c39b0dd243e28e1ce4b1c851efe2b087bea3830e6c8a451bf873239728cac6e9229137c68ca8df119fd46862e991a0a37b395c1d647338e6606d28dbc533236d46468d2802f232146ee0be87a68faf1f5c3e751b98a660dac8dbc12b03c943560c190d4a30346045b751b58abe1b6436b86511db145b634c816522d946ce28980c3016146c632782b49be309541238df09a23091468851aba3561d1a8d7c3791c99409686890250b4112b622a84ac97ef15345fb474987261d22689cd13049234ba8afc37922bd46b6168830ea3571cd40d951a98406016c71e51a78702054406581eca34b00bc04a4bc99792094c5eb51a38bee16823fdc7fb0c0646862ea86da9def3acc77b8298a33f00bc04b519d8bc60174120519b80a602548ccc01301fd46568ca824d0496341a8cacd9d04ae33f25f1c17f232a2f8a8cbc121039d45e62b0820322f238f28cac3130bc6090402e81fea1270de4849474984ea0ac473380d70c6a1d24479519380ae3f928c8c01701991d263a490f49d0f09d47434e4f8746393a743c3a31d0d39562658e54a31f0594101518d9706135c5d141558a7e05528c5c55907421ab48c151898a6a10cc35f518786da1af28c2c6ad0db5460e32586daa30326441918aa89de33bc46404e878c9e3a1a8bfcf031c7945f62ac87c2a2f70cac5e3517982ee3c0a8bbc27d2049185e21186510c2d45263259148a2eb00ec24c51719d4a20428b7c6f30cdd45b6616874903f141be616906f03f145ae11f8e669d1343d474488f2a2cb39945ed515f9c721ce429c8bdb0d7e02cc30c90189cff197473f50939c721ce41c08539183e2f6c35f83572125456e2928e48a2af1adc13c8362a2ab18d43354f8b82fa3e2a8a9c05301313c0e07c8f02a293157c36c514783a6073402a80988f731ee424c4f1989be116c78c5123871e07ea7b8c0fb1ee144460ee82d31c9d43de29c837921ee079281ac0f7206943de7328e42a1bf086c77150cb80c20902859c1df0a42112c1f180fea153132c5d1509f8d1e0bda84bc13f02a20072764c5ff1d9142462fd8ed8a11b316c24e50759c6e07ea7cac4731f2941b61c4838b145541860c88202a0bb02cc5ed503b86ae0d241ae8ff6a06b03c400e503182760072815c2d50cf9409e17b803d044939fe1d28e7ea04b108c30b500785a6007276cc6ab1db13ff67148fc903e53fde7f083629feb00e48074fc9806e033a7ddc1f31c5200dc7794f9b8c96157c1d090d30db53e66325855f1f2f0e8436c4f7f874a39f27bec2d506c53dd61b182790b413d1601d83dc9e871b7473c4f1f815a09fa783cc7f05590bae17583629e03158c1d386da82ab05540fa46598cb2168276cc6a50b41310e29f8c429d9308d4049826a9d4b1c341d64ea18a9a07ea74dc38b03f53a661cf83629d2305940e64e698706320a715cc5b044a00cc20c46438c86191c2d04ce385a23a9266fc3831c5119262ac844a8c8b191432485a099af) (ReplayFast.packedGroup 6 0xb442af86b30886354420c83d31e0a42e400e515388ce122c07d8a210c9619ac1d28e670566185494f909188320f4431850318b7a38ac9504a218cce424494f448b8c96157c818864b091619ac30c80430d9e17d4374859707022882245c5f50916467420991528917192c2af848b20614676009801101fd122e2fa84670d9e467424592ab060e3902245d25109164ae27f1cfe311154ae68c59283032e46b2245c2ef05e23d2c24e44838916120a2fac3a70abe38f42fa864b256f157c78083a70982080a2fac5f501fa4ad6374864b0cd64ace7cd85968beb03f432586e90bea17ec78083a703b61acc16886a50b2e3dd61c08f74a547374495185c71ba94ac61a286daa55b1ce42b4cb57159231244f04467a55a119c02c929e88cf119c0858568a55f024408552ad8ad2119c056864b0abe112c212810b082619ac042810925373e6c069446788ce280c2b444678ad2119c07180ad0122083c10a80d302194a462af8fe5206149e62de867b0c613d1608c844688cf15a42338a028fb738e4922467b87020a3410d929a88cf15a4325867b01de1b0c233808f02021d341ef8411254a1f6a233c565015a15a433d864b0cd6186402185410d6604347a2841908ce111a7a2c5bb1e89119e1ef856901de1d34325855f0aca3ccc233903187421b6a33dc5690cf6280a45ac36d1169403e01890310135280e074929e93ff27fc501467b8ad203a40718565015a1504209810d0bf617d432586b316b200e400e8447201e1194145902488cf1b3c33d8467065605e48d6512d80b200cc04c4d51a3161f0a2b4c0ad0c9615a42b2855f0896108c28c90431aa2083c10b80d10c6219ac93c85d70bfe097462c91670b4213dc277929105aa12dc17a867c9aa3192c2af85690896108c6a88e9f056a08f494f8ed90b7a42426a8c569208649e432586e9015a157c2cb821d0896109410d80cd1aa23e6c33550758a9244b40fc4d518cce175c30383f1081e35446e98d3b017a36da176c38b20e90bae17682ea9f8f1acc1688fc6a557072c17781d0a55324cc26c8a96a54f12ec10152a5a4f626342638986a5134a2445452a39ba236dc69d8ccb1b854a8602f85e10b421a8c1f7529f8c96157c8c583a107de1aac36d421f843e2da23edcdd51b360a943ed529d87de167423348d185a62342859c4d509b22df2468c13b023d15a62b280ad0a82157c325918b07421b6c35286ab253a15a485988d121a219ac1078fb38b6e3eca859c275043a40922b4c0ad253a192c2af83a10db61aac8c590b30ad203ec1f751679ba634ec6e18db7050e459a2b4c3ef00224a0c1eb832b0ad14a0e02d805d235915a62b284ef01a246649418d051a76370c6db83f70ad142ce37480ad253a192c2af83a10db61a948c585650a82035c36186dd11a2424433380d10aca14ac85984c509e20cac76488ef250b44bc94250b3853629cc3edcd3b1b8637546e8858b0fb639c48218ed51b6d424632583a10abe1b6c335917721212346325855f0d66494485988d0a53b076c325855f07421b6c352918b0aca02b42a086b304060624468c467088d231e6e18dd51b360a94468844d11a5230646982bf118d165e4608596a537401c1b15299919e3aca6cfc2a70546367a94bc7890ae149e6539914d87be3fce8a6890494e715947f948cf87164a322cbc8cf24f2165c5395295869e1b6a347c59d0b2a1a3a949c05b00a6073a77bca63098e297a759c8a711520b044514a218bc2017c7598ef71efa4342501ca0314420af45085291866e074c1358f2303914a3e71a876d251b0db41d6528b9c724372944c8a5057e229a943c54907161d0e2b8874303f54a1645282c3114547665b084d3169d3fde86e8a1a990725bc26a8b60916b15241c5875903f5165e15e88b4843f131c5b040ad8706320c0568ff70abe192c1d086db043e0e0c35981d905a20d8c2cb813f23b24a1c942827ea50f02b42af864b0846112a2cbcff70abe192c1d086db07061acc0ec82d106c6427c1948305056a165c8ab9285843a3b627fbc4251fed165e13f8597044902b60ec838307420b44325855f0db61aac35280ad22ae08742d051cd83ea0074284811e815b192c2af83a10db607641c186b305a20d8c10f91cd027e02b41ac5283a4f64a028e6c2d10706427c1838329044a165c78f91d9023e142466f421f82a2087c7fb850b19bd3fde325855f0895087e10d838302a2087c79581ec843f0e0c325855f07421b6c16886a50d56076435991cd2506087c7fb52838022004c07f80c5021927fe9418a01057e27fa941c2c105862832897c549071644ba940c98d099a25e284fc2f70cee427a8e7c2d32171427e8e7909ea4f7133c26a8b9e918349ec46082c3116549fe48090dd119549f62678b68a39b0e9c935855f0f9239ec10191a901e6473293dc2bf058222c293cc2bd118547368e68feaa4ef201c71a8e8984ea0e7474452758a7e3212939c0ed226d49c600c801102c149be046810aa4db0e7c5f94a69871a0e2c534526b81da1f22934c299007a42c2933c37f24c54996197809ea4c70e541da4bf18ac20e645f85261846a433292fcf0f20e207b28d5c16b23551c761bf871ca4bb05240fa423b847609aa92dc5c10d2132de29f8cb6a4b314fc0f9519980a6466404b5257819649560a281eca4a700cc04a52518036)) (q (ReplayFast.packedGroup 6 0x3aea812c2a711e5230e86e88c2a027018c1f74feb8bca16827dbc9951ebb13645c34f3b8c920fba794c5a104f24092779c59507dd3a661ba81e4901f4a5c4074e41803600540674d39886a34e26eac38121be0a626cdc38d0fd9311e745849c82ab0e0c0aa4bef9b3623da169c45f05a52266296852911310b5616a92529793076c74c4af186ea311a520cbc904a209546534a03a12e38a24ffc5470ae123ee1b581e691cf4aac45146318b7a18c2466c903089a23e2463c0391de522d61c19097200e473233dc4630cf522a66248741100a4372345c5290a4e23ea2fac1872359167e747866a8a4316e479d863089eb230447344dd89ba25a42678b5a89bb1354263896a8937233446d82bf11e1122e5d784c7174d120e2a38bee88cf0e0c0a8803b03d909f62cc859e82af022c2b286f2828710bc2d685f281f30e0c803909705ed02b604585651c5a1bca045c14301f2022c085807901224a7a045c14304fa022c03e808708ce157c32580f90896053c28c850b084a126c0de88b48117157c3258467028603e413e80ad0116159402c809702ae00d422585190a16126c24f84f50d1a1a2c855408b848617fc049808b08961094206841107be0334520430782ca41d213ec14308ce09f419b814f0392390425c84eb1e461f0c135427d8286083c325855f01f2112c211814304fa19ac10b863084fb159423380f9028609f48258667015a03441838f5115e2459a183c011253d09f632583e30bfe157c22584250846142c28c866b1f36424410a8409115103e6056814301f2280c32580e3012217fc335810d042a4a6a07cc0f904fa050c23380ad0c96157c2b2848b00a63d7418384dd066e137c0438ee3003e014c2af8f2d2562120a26ec5f523310c1e1d38f0124860c1a245c467028609f42b280f9231613d40a783370392016c94f4307a54e13d207cc27d0286119c37486dd01f2104432585ff0cd6083c30c80430abe137427584c501ae1acc2458e9f0a420c1c11a826a8a43110c2468215239e3dc2245c52b13fe4a2207cc64b028617fc335855f074e3c0407980f904060c34245808b23b5122e30c80430d6609ac245927884fb050c10784670286148413e8337029e4a4c94f458b91ee1134480427d8c96119c0a185210abe4adc2c58053012e46640ab8035074a1274346868b21ca0e94359827d207618c48d0866a8b17192c2908143118e3a7c11a858a9b371364445458b874a0a6c12186b30d860acc2c58a210d461aa410b903a8b1734146ea8d9b0092162c3a88f3c918f1484463805d253d231e3258521118e2bc68c58a208a43050c2338521066e053c2ba45218286083c32580ad028617fc12180d10a420f7c2068a419fc64a8a290c64b08ce050c2ff866b0a421864021855f0d66424420c84230c2a3c141ef8a41074a4392520c05f24a2065c1948f0b111514862af83a71e0203f407980f90406083c18683a70a42022c7f545218c32010c359909104d6122e30a82ea88bb00e406941438c96157c245852108961094285851908ce159422e8499028619ac5e181088287175c7a58f29093e053c0ab814309ea0fac00e44998822042a22ec64b0abe1484225850b0a32119c24c846709161484325855f08961094211850b0a320f841f183df142219ac8a5845d0c6128467ce810a93ff15248b1912f071e15bc578894723921ec2496ca410f732844624899e8a43122c2908a028907157c359844307de120c2f0929505ed148629084110f7122d600e82d385a63eda454c631003a1a340a1849e8f73122c325810d0f722f0c33547b9881e14862908a0309151b3e2de905e8cf70b4c809459b8b2a166a290c64b0916038c07484670a420214209840d0cd63e6c112868d22a5117622e868b21a1148624585210f722f0c086445d8c32010c359867b21a20d3c367845c8f73192c335452188ce14841958e408a43192c24580ef22ee199c7a586dd0dd202b408685fb07c20f7c07180e901da1484325855f0d660b441d086db0d4a1ee45ac8f748f730e8406b80d313fe005495c831b116a49f4496893b057a251a290cdd51b8634146e98d9b1b6e091c152842f14fd126674584988917122c233864b0abe112c28c850b0a420164950849b082244b224dc7b9093514862458467115240c4290864b1aa2157c225850b0a324a040a788bd1d16127c1788df0a5031594825d18b09e91486374848b115240c41f1864b0abe112c21284230a421acc335904b0e9a0e9493c504b8c9619ac15a92b2a063175c20788eb8b6e181a454c48b08ce22a4325855f0896108c28585190cd6452c7cd86309153192c2af844b0a1614647a584988beb394474f448b8c96122c37485f508ce1acc36e9031074a3a7c07d8699250219ac30c80432522178c825918b098a035c6a884eb0a564a144548549225e15bc44188eb0f6205ac3ce84aea557229416188a8a523186402180f501f60acc30a9278a50303ec1858e9ea4a71a2c22e5031a56a40c4245517780ba4a42818c05f081e4a7a510d281099e13645bf448b88ce122c07d8a2125423a7c32591770cce40c4182830d039a494a818c3a51d3e399c159861520614a860a78157012945de3258e9f0cd645dc2db8ed88933126417a8496a2a712740a1801c9443119c24580fb144203d474f864b0cd618640219153061a) (q (ReplayFast.packedGroup 6 0x10cc66287d70c491f560198217044a0a042e385a518ce0d8421786250faa305e3e68fc097bb319c30c8cb9085e2f725ffc49708da2e325eeccb90c6a0d84286851b0cd62de42088cd917ba1704673849717db11b45c54bdd86c22de431a821706aa3fac7158c931cce0a9458343ed9ce20fb25e5c2a517952f4614d82a50e9a2f125e7c779251123f61238049205a4a222f5c5eb1bc91d8679c8e6b0ec118c635b86308fb330841248c168f231adc91f478f99b62f0c5ff4731842e33ac5e18c0c8e3700a47bc45cf98822f0c5f643cf837e13ca001c5a90ce617a43e68e711e920f3c1e4800317b10fb63e68cc483631cd40d8436186c22f3c63243618d6e1ad41b085a107da0d8495383f507f20ff41f88bd1042e0d7c1ad851b006644b41128cc91e623d9408f801d078343148614361a54e0fd41fe83c107e2085c1aa835b0b822f4460e8cd10066016404d8f311eca071c6278c3906c2328c3988c8a86c345743e1421786c2173c12e82170bca4a8c38d878f196a2f5a3c7c3fd18e91c6e5e68cb11971086602381a11849085e2e78feb042e08642e080650bca1e443c7871b17ba096412e836104861f646668ca3189e403447e47d9999a334482d8c390be239ac2d747aba01a01ca3c8cc650f1f32342e7471b8b9e1c6c2e08fea8e372f742e7825904ba0d841218cc318aa17947f592a30b46086410b871b0f1e17b43e687d11ce21c646548c9f11fa312a3c7ccb918a6009421780470fb11c6e7f585a300ca1794121905b0e36329c64f8cab1f2a30c238dc71b089e30d4217871920b232e238dc7910f1e1c6c3e880730f5630fa61ac44f00e610bc0d38c34a0b7143428d8115003a416c24b841902be061c1f7505b8a2a0d5425c81b91dfe03cc71e4ca9804a3f2a62ac5cf18aa32362e18fea98ab32346618bdd0b9e0964121905b0b7a086410b8ca9197633ac94f87cd0fa239c438c8f490b5e23f4039846918824aac62a505b8b9e3fae35b86b51fd532362e7825d0d6e1ad467085e51919330e5ee85cf04b2097435b86b50b8a4a8c82d8cc3191a3382661c2430b9e097412c8bdd0b8a4a8c82d8cc30d6e1ad42e48bbb191b16f42d04bbb9952379467585f10f9a1f447388719191a23f466d8bbb18a9416e121905b1987327c65c85c9198617c43e8871911fa0c34625505b8b0e17ce012842f0be540f63c6844e97bb173c12e836104861adc35a8bd70bca4a8c2d08bcd0b4616f42e0821717b22f842f887cd1ce22f4421783c90d0e2cea001c61b00063d325ddc4bb0bc50bd617a82288bc71ad435985e30d6117ae35a86b320b5173e62e824306c24acc2e585cf0bd61f2c3b98c71177608bc1528bdc8bd7173c1b0903d2566172c12185eb0b4e4ad45f0505b8bc212dc35845cfa0b61dcc3e592b30b9640f412186b524b617ac82785ce9e9316a41fe8f48a56b1ad492d4f698bda3da4944505ba566090c82d525b85e2496a959d03d04ca31ba61fc1a7187d4aae0cc8efaa07b40f4953cc6f242f16dc35b86b5242d40f61b085e704d52f762248bdc9963100c6584f79886a0f3265ac3f7199931d61fa8bd0984b0ff481e436186aa0d6c12d8263061e0d841f8826304b60d541ad84c10621307660e83f907fe32c260eccb507ea33222e7c5a719a10d861b0826704864a9c3b9825b1926173c61082098546013410445cf84ce096c1b08243254e1dcc649844919ca173c152822e86c3090c2f887cd1ce230742e58360983b090c9538773183a3de412d8c5c86c30d6c1aa825b04c60c4435b851f06c2145428685e11ca23afc9518c8f0b7a17046438c8b192a4a8464d4c1d8486096c95385f10f9a39c43b986b70a3e0d8428a850d00024aac2f08e511d7e4a8c2e08c1d191e321c79c8c9a983b31c411782a518ea307460c8f39184931d62248c74a5570d6c1aa825b04c60c42953c7cb04ce090c2f88c6ea5471adc35a85c30b414a862d5846d085e0f2294fc7ab1ef633aa546c04d04920a8c546529b80ae00cc12d8098a52f16fc71d52958dc6433a949c62311fd4a461bf81ec91db232445d82c311d92a362e58a8ca3a304ac8e891b6a38f1dbc3b887391c721e240b1c1631c853f6e2ab839904051d4617891c684630a9c12285cf04621d447ed4f6780a6025a010c0211ecd4a260248f67848e01ba3bec43500521df47b3480f901e433a942c12109394a061bf9258a4f32b543118b8a91eb23d422688fea4e349c487d50618732418271dc53b09b638ea2b5c5390ad61e847215253a35e3b440fc524399423b445fc522f866a397404f839b0ddd4296168832b214948361be828e8bef17dc33550d799221a1c86b51cf86e207928b0c05d22c107f61c981fc9d930cc47644cc78492331a8a2c331241943ce1b891449fdf03d4879435d85b648ba1a5c35d008618641a5829880b7016c7f7477787761dda6f7c36b1bdd47362a38a6ea39303b40854c37871230da751c5471d4615ba8ccc4b9202534ae8cc80d29a3b34741fa8d2aa35b250c2678adaa333006c0ad516786ea079a8a9c3450625452e86e89bea1cb005c00880d2a1bf286c62489ac9bdf46f40f3467b827619ea688cd111bde091c68a4d1184a23442848c5470a921514532505f8a8e1524457504b87162fe281dc73917b602cc1c0829906ae307a719cc1f17b60d5c7194ebb8716) (ReplayFast.packedGroup 6 0x323468382471b39323612a824919f9322e195901c990f0c6c9004c79859e1cba63ac0eb227131ce34c8be8887f14b4608843f0e6131be7e287b298d703ac1d18e7c98cf0d9c18f83ac98cb44bc62ec2a71d45315629e910e8e630dac3984c41872a3102629c3271d29313e1cb8e6698971b7c86e4c41864e40ba61fc39317f130e607782b4986b0e5490a828e98631c1435f4c2f86fe0a3a3bec5ad0ef9308e047810c9843398486e4c1d8a62115409690d698330e54910442788aa04ac2138766982f07541a14c0d865e3e3a604c6e31b352a6e1bd8a9a936326c487947d781d61f5a602c0b302113006218842f1a792ffe19c8be097f7035c5fac0b3020d2fb66da8d391b8d2fae047810a97cb1bbc844428786ea0a1c0f34be186fe0eba5efc0eb0f912f162968bc497bb412c71b915897b30dac8e84b0f870a2c3a5ebd1b702561cca3dbc7870f6d2f46372918696030e945804bcf887e0eb25e6c08b22912f162b68e6f21e52eee1c79242977304a40d74b8b8006400a587c0c91cb511e68fb90b708f12c1e1e18d62960711bc6b34b018c9a0ada57dc333013d2a6e1938fe894830dec5204a93874e44d2543c08f03a529fe72b81e494830b4419382f693670b441938395061d26c6737857292571ecc71c8c9091fb059471248d38a8e4a523f1c3971d8d1c8e3f1872301b923162838e2891770df47b047d98ab6148a3ebc3a31c7908c602682308c6318c48d745f5865617d23d4c20b041a1c223c8c37b05a20c9c60f478f824246ba3bcc73b0f3211da398c38d07591c862198dba8e370de432fc7391c7246245ed463f886210bc31246319cca225a312d165112d0bfe76a83f51fa50be617f82f88c0b04b409489b28be72a1c4d8812b125517ae02b8f628b9f0114201806e8b93012401087790a35168e1bf90888a3f0dfc621451b8b5a1c6a237c46f1ac611b46b6446f88e211bc6de44978a7615f21f6c7890add0f96308865f0c550d860208003121a41321afc3791cb2225a1adc2a5161d085e2068e8a8007085c00183e12545085e745800386b63fac2d18217242e000c633836106be17cc65c435f842e000c633836118ca32a473887cd17d50d6e10b92170006319c1b0835b0b4a0d7c6438a8d009230643d68449197d0d7e633821706c2000c90b835b195239c43e688c518b90d6e65c8c93004a16b42178bcf0799085e90b800306c20d6c65d8ce1004a16a410b8c95048b093c2e58f68842f0d6c35a86b706be33a42ee85a10b8233ac0018cbb004a485c6708361042e3fb41228c23008a01bc38c87d1198237941828bba86bf0d6c90b821706be0d5431a83e5192a1d34122866b056e03bc45d43e586b632ec90b8ce10b52000c1b0860486b70d6c90b800318ce0d8410b86b5178616f43c8863121a23fac2ee83e5086230146048bf50b5218121f2c5bd1fd6485c001836119720f9464380490f510d6e10b835f06aa0d6c65d83e50b7a18d47f582450566321c1528a7e86b7485c00183610d6a00941ad8ce10b7a1e4431890d11fd617142ee8c9319ca0a9447e435b80060094033921718ce0d6c20c83610b523adc73887cd048a0fb47b5849687db16a4122836107da415464a43ed848a0d847f585c119d633042f5435b86c2085c5498245a42e000c35a8255048e338464987910c6217948684003a42e319c10b8003048a0d6c5ec8bcd178616f424b8bb91fd6171c1f68bc486b70d6c1f28c73092f319c10b86b70d6a2f0c2de8feb0b4217142ee8c09192e0fb61248cca87cb1adc35a8cbb197e16f42ee85a086b70d841ad8cbb0b7a18c47f58281190e09241528ece86b7171c6338361042e16a41ad85e90f9a39c476a83ed0eea0f9439890490b9d0fb610b851f0a2a143428d878e87cb0d842e38c670b5217a43e68e711daa085c79c800118e62f0c2de8feb0c7e2fd21adc033042e0d541ad8624848b000c6338361042e1adc1af86b506aa143428d8ce119722f5c5e185bd180a3fac2d084311926177467282b3054a2bec4698a7f08220f94047824519b22c0c4a48ca709964ad424b8b008007000c1f68c6f18ca00cc10b835506b61724312c0590822394404d8f31038e0c4a2e4c5c90c4a3fac2e08c788c4b17247f585c10a36143424b8c67085e1864312866b17da3372312c62508da31aa312c2170e9a193c5c545c998ce10bc30c8361042e1adc35a850d0a3618942ee85a10b82172464d872117fe323a390cc9b00b2143428d84111eca30bc24f87208b9309242e447d5838e026a3e7c7d5254117262e5842f0b4a17242f64625992e19ac1248a9a87db319c1b0821717ae2f3421783ed1f82172681e87ce87db2f5c2e585c9178a2f941828a411539000e63383ed179a10bc1dd8bd70b8e169431a861906c2085c1af835506b6146c5e8877d0cd62c1c5dc8a9b056600e45208303060a2f7c95a811f17ca2f8417780030d0e2ce21f6cc670c6a18641b08217069a1434019805917ba169433587d7085e1df45bc84110fb22fec3128c010b820fb460647d9953618d41af8355056e1d3458382a70fb11f5e2d280590c6a0d7c1a683550a1a1f5c5fd82b718321d345468c8697f704040538ee3012a007409c8e288faf18641af834d05322fec219828715a10fb61f692a08fab39c460b46258066085c11282810b4a319c1b087d517f6))))) (q (q (q (ReplayFast.packedGroup 6 0x10bc2188d6f1bca0bd469f406d804636840108dbf004a01b46aa80dd1532363a06ec0231b42012412580211b7e0094036806f0e221c7c6aa8f2300c6376406e8d6f169a161c3d240dd8046368401e8115003a028415180dc80db008c6d08449196237a2027c021245a36fa011c25d049e0934686802318f637340368db104a2095c02e9161200a013c01c810d0459095e6e6824d00da36c46868251004600846df83f7049e042c45b822d90fe103c0e9406d849a34341818d8f008e00846df83f7049e008c6b7802b00da1c4c73885af1bd608b43a88d3e845b00846df8431045a11a41788632849f093468680231ade069c0cd8488849b31ec126404f804236fc1fb8bbc804731ec0328cc48043498401180211bbe00fc7a8402180421f546d0402180421c643e8824f1d160fc401184951bd6169c82a40219d160fc40108d3f0046013c17782291bca169474583f1151a35541279043091e376490b87aa809f3a2c1f88db104ae179c0338023009e34fc3ea8da104d6172c010871920922f2a027ce8b07e2008c3ea85e700ce36c46d0826b209237ac2d3804f151a363c3968d5497971f447bd8dea8fab3a2c2048dd907e209543d581ad034612269148db0842f1094782406b8486094c3ea4023842e496c6aa923f1bbe35bc63d8c7d1a1a008c0358bcb07e2101481b8dd9091212042234bcb9a1a36840248ddf04aa01bc3888773179648ea827c2551b9a100c3d5406ba47e377c12a806b0e321f448278dcc80d748fc6ef8d6f1b9a0954201806b00e6363c0d383031b61496e6b7925b0046498292dd25b24c3085c686525ba47e377c6b7825524b6069c0cd8db11b1e0c0c6d08c710e9e1c642e78dcca4b7095474583f10f551f563ea8db0a47f01047a8523b889237a291cc4491aa948b61fb8dcc9daf3b5c65847d38b8e100c3e9804724530c0c6c7404d8486096c14a8da11e5601346aa52178352068c6b7872d1b1d407e178901ea40f043c0ce8172a04700cc81151ef992226928f1c1dd218a0d2a8e1d0f31cde33f28dec38d0a8e48b28b9c39d1cfa193c8b951b58716319a8b9c27517ce2ab2808c55b202108ce1b5876d0ede38d439c8e25033e0792027c04f04650226001808899530d9c6544ca78a66329a662c0031989393e0ed8e4e8433095c10c516587e64a82010c049004140460c39238999f000c667500580064012658c04919613b2e1be91ee98a70e9476540f9802a03e22f5c39518a5097e12f85ea83fb153c0fe424d80064042119c24d046542ae2ac90aa94070e0c5014f298c863ca28aec3a1247530de3708c3685d7000c1755115874246d233ec2d90cf92f3e5e7856ea21f0d145f94ea586363a9286bc3a506c513e627c87db8fb61dba85bc53524893f967f291589aa70e749304c33986623ca6a7cd9f1aa60a946a7505b8a6e37ba82cc4ed0b05415e2708eb4a09b1204259468586d614dc0f246838d0a1a0c2c9503d899a301a7bcc67f1ef13e663738f98a05b115423c4ec786523b1a801c55704053fae37380d49fd3155488a4fe58eda38d44038fb29fa703b43e34f398c3249120bacf39067e05d25e8c52b17a13f168e183ac9f830dac8de91b89f6723cc8f190f49f2b152429683ad1bde1db40598e3503f6035c0834f79824238ea7b5c4d519a10a7e403872f053e1b226acc2a7054a35627b4c56f1cde459a7b0c0eb05613cf61c686e11e7332447258c6699b715340b58cda9e6305948f44f2186e248a2243c487088d3b8e1a2830e8d531aa43694c9b873a09d415b81d9070a0d8c16b82d919363b3e06180cb00393b2e32686da9d8f08d474a4eb7a5262322739c2b722e60ac2735d035056d033600b801101991d663ac81f89c0f005c0088e069caf0b4419582f69ca714c43ad4e3782d6133c83a4e2b81da1e9a70cc3a301d607fa707c4770242337a703c5571f16039410045b38b6639ca6cec3971c5d366e267856e98db0dfc29e906518da38a26a6c5611a7b38f48d48c429a73151466840f98036006407c4cfd899e301a675c52d182131b67ed872d18d91c162a385270dbe1c146484ce98dc6319a328c6e30ca1326e13a82b11936396a673c5550dd60e6c36b47238e4618ea53fc36b14fe1cc2672ce351c491b4e2ad86d299c30e341b385390dc248a266ec557101238fc1014cdb87161d1e3a381f899b31ce471c91af1ca61af2328c38d090511e6299813308f112b60b584ac8527195c32885a081130a34149836280ff022403f801c9963091c79e4c258b520124127905718491cb60538cb0859f38f41a281f2809b013479e411382260b3c396817299a3149c2b74137a35e04dc5ed44238abe108c328844a8d633f1c3584ccd84ca3eca664c035081a0f62662c03d20092d365a69050986314ac2a38c3099871154660c53121ad32fe01a83d699773f941894b399cc230b255dcabb0c462ce265cd28b0edd32d629c8dee996300dc71f41b7806201540db8096995716543584ca9863e2f72653c12b03c5328e1ce8275055a44440ef834b007200749419206993f03147654c8f9b0a33fc0cd8d608c0b24cc545831f152117ce30285f289bb13746474c9b8b7a45ca5accb59003d325e00a8f20992b2e6c3718b569927324c64a8d47085e350a64ac433086a381a649ce191a9a10c47074c8f96ba2d94265896c991b) (ReplayFast.packedGroup 6 0x306c41c458783ae0efc1de85050e9607e227fc4ff0b0d15ee3a28739237113fe2e284ff0a9e21ea27fc57b0b8a16b436e84ff03ae0efc1de853906f21d9c3ad87370eda1fe43a291af236e328435e81210cfe17042e3816b033a456442e8e3b10bd171e8f481f90716218a2e0c1210b8247a4520885a8b830eec0cf819b1b6e103468245af8a7a15f22bdc4ff0af621e42c186ed10c115ee27f857b0b05169e04781ca8af715ec2d384ff1d6a14f429285530d261b740eb83bf077a15343b387370ff2461c2d785c10b8b1b9c43c45c190da20ec23891ae8b5f0ef40eb84ff1d6a14941df854d0eb61d14405838b23f916b627f8eb50a7a20e22bdc57b0b4d16a604781048b4f0f7c43945a5811e073a2c3c4ff0b0515ee2a681d7077e0ef441485a50f3e12ac0b285870a0a1da43a0879909fe169c2bd88388b4f0eec1df910710b2169c435868708e9169e62f8e850292218442781cd06620b0c42545a583ae0bd42c3c53510d115ee1dd8db7235e103409081ca89ff13b427f88288a37153428bc4950f461d2c61f44178cde105c08544ff89c2139c27f88730a9a21ac0eb83bf077a394a27fc4e109fe153443944ff8f3e13144398495877e05ac255447b88f613ec23f44898abe460a228d1d50dca11448ea446d85160baa228c6df16e90fc61a382d70d8a396a1e6c39d046a0acc7f2835706362e4a1e5c53f1d02127a1e4c3cb0c090ede8f7899c85ff38d44038c3285eb0ef41df875a85e313546488cc1100613fc3c48f6a85df2dfc2698b9e8557017c3dd40a3993e3f0c058406b80d6028a148c139193d0a369258b4484bb00dc864815a84b7155c8ed820284af1b9487b4159803a05640af80c324b1093e06b9286849b0e140f9424b874a399a122c25b204508de2dc86130b4108960448224845b18648aa42198a7a1f7a0d0c53b09e5037604580d4817b0d4c28b86d88147300469b40718866373a037cf8703d901ae5f68c010e41015e29d84e70af5013e2768eb4809b38d440391e9217e30b2023c45b09b6130a015c1a503423412014cc5b007a1272011c237249d008602580a30df900060118ddf004236fc00083f51b99000602780011a1a00846df802500561f4438c90391aaa1f3473880291b42008c6ef85a91b9a3b54224806f00e634fc6f480470fa6363c6d8872d00d501164628202805700ac6ec804f0046377c0108dbf1eda37a40008d0d004a3734022806f0e261c54738878d1e9211a422885651e6606648274045808a48e2015c0230042000402684c5083100a60108dbf0002343401280231bbe16a412240019b9a00046f280291b42008c6ef85cb009e00846df8ccb198e34fc6aa82951e5500060118ddf005236842e5804f004236fc2d485ed151a1f346aa8e711b9a3f2c00087ad247500a6027804d0046377c0108dbf18f6015c01485c5082237346ec80330056379412d8b8b0b8237ac7ee91648057008c6ef8dcd009e00846df85f10f9a39c476a8d3f04b62f0a014c04d082200846df804f0046377c01485a90bda37343e68e711bb21d8406e8dea805300846df80291a7e096c5e18de5005610bc6e6402b809e00846df80231bbe16a412d85ed0f9a39c40158d6f209237ac02683c908da10446ec404f843234340278de500e2368412180231bbe31ec63e80330d9e2efc146825305f236c2038c0230492377a027c2430046377c0108dbf04aa09241298d0d1b4236c40278d3f017a1df46aa8fed1bd1013e1db8deb009a008c6ef80211b7e31ec63e8291055637a42e38411009e3732026c04d1a1a01c410cc02304aa377a038c0231bbe17c403880211b7e013468680250046377c2d487d10e3237342e78d55089237a412287d31b4101c60388023201a377a038cdcd1b6200846df804d1a1a00940118ddf0b52173c10c8d551b1e11246f485c70bde0bfc3e68d3f1ce201c46ec90510e5a35ba038c04d1a1a008c6ef80211b7e12e43e18da10e5a3094035c1a71add01360268da100ae008c6ef8071045a00cc035422d809a36843e18071097208b43a680332536408c077917319160882116c04d04b63682038c04d1b42096c6ec8033009a36843e184a322fa015c0108dbf0046377c2d4874d013602640c391fb191603bc6c784c31aaa012c2318777003a35bc8298fee80db0b5c87e404d8046377c124804c809f1f3c6ec404d8046377c2e580211b7e01b46aa804d009e01c2036c0211b7e008c6ef8cc71b9901360368de50046377c2e580211b7e11246f48f6d0f961dcc02680719a7e332c6e6406d8066008c6ef85cb004236fc2d485ed0f9a1f2c73887730a3634fc02782631b6231c47a78d551b1e04043968eb91ade1dd46ec404f8046377c0108dbf225a04046e68cc71aa9008e0278023202e3432027c02304ce3432024c5b72029008e0108dbf245a008c6d08247009e36c40108dbf00463684036824b1ade09940388049169a16b4116424b809e18f46d8422d9f9a3792038c0231b42091c6f4806d009e36c40118da1009218f46b78ed71ee501b60368d8f009e36c40118da1009200846df80250c7a09946b7819b048e01c438987111ce21dcc2d78cb11bd637a43a88fcd1a7e17246f2406d9e463762027c0231b4201240108dbf004a092c027806d0e9e1c6466980711bb206847918d8e81bb00846df83cd193a)) (q (ReplayFast.packedGroup 6 0x159e2e782010dca0db426384d308d2066429583bb001a00141df86cf0ff21ffc3cc856708fa119c09a82dd0c66410c6de44678b220eec2c685890e4a1c9c3f587cd0d3e17a4000858f0cee119c2d98db888cf16fc1ee84670d29163e1dd8dbd0b1e37722b3c52b077e0ef42388c290ece159c6b246cf88d21af433f85c7a08611ba2c7c40b1d3915762a48848840314ac2e785470dbe080443984c70b1e15742e3852b10e6163c36185f11d0a317c88c80b30d9e213a2f8c873098e21aa2e3c8671082205c88781f08b1f133c414455d877e0ef40eb908b0726163a100c2010dbe151c29583bf077a157462f81f11d0a446478c834506ca02cc33f91350d7a1fe43b381d70be1157610085cf10d644f42ae4181a26e06040a390f10cf6072c053807f10c915762a3852b098a1ddc2ae81470b8e0cd40e68165102a0e4c2c345c79c92141c28488490dbe151c361852b077e0ef40eb83930eb6202c3a286c70d32130c0b285c68eef13143bc855d8eee1b7c2a3852b077e0ef43b3855c8ef3051c33d90f1193e061403b81ca8eef075c424455d8ff2324442c42018b9e20a426c820086ab1354435420187be21920c8c55d08b605040a9819109fa0f9c00e41918aba116c29f81d9040238f4167819106aa3dba2e7c5cf095214ac36f854707760efc1de8fe718c231a43bac4091d151da633f8a408ecb076477a83eb084a3a023b0c4412309173e43d84a90ec2173c43c919510c11d864248751a4d6207a3a7c39b0dd239da390c6d70db6192c37b418b88c6062c09f8fa88b9f152429585ce8bdf0eec1de85ef24891c660bc8183193d1c5623a8ec519111b3e1dd83bd0c4610f43c3880121ba312c37288628be30eec1de883f107a210437285f08c2703947c445cf8dca173a289c3a3206a07fa051c0e5073e14fc0ff8e3d0312144c64f80a30a2d039607291328b9f0efc1de81d71fcd172e1bf8d4c8b8b0e7c8c745c18a561b942b7451b86362f8228bce811eb513fe1bf83991a79132637183ac895321dc06ac4a90a62035438a86ce81ab3c5c2c184c509fe145c06a853d0c26160c262887b0d9e339c1cd91950d32206c5f988470a9a132228bc6cf0b9621d48ca886e89ff035429e86130d9e172c27f854b0a9e1c8442244ff89fe059441c84a9077e0eec1de87690f3211dc099851709921a643678c4110b1145e2e5887289ff172c2e788728953035443084a910d621ec375853b0ec913261df87188953172c43986cf0b8a1704264851b10d613fc62f88650952212428b88288b8b132441c45c189921704367451b8b96152c2a7883518da2112264c6cf099221ac29d84e90e2a3d7a264c6cf03aa172c27f886510e620a4264854b0a3621247ed81650a721712390cbf11031173e2a585c48b971b3c2e58bf1103d172e3a7872109c6173c2e585cf0d9e1d3c39084e309b620940948e2d10a9173e3a785cf0a6e075439084db077e0ef43a888430ec221b42a787670e6e46ba3b0c6cf0dd63aba3a8c74f0b9e14dc39084e3098a0eec1df84770f361d044148c1b0e9d173e3a7872109b6219c29983bb098a0efc27185cf10451d3e41c86cf0e2a439a390c7210d9d1d2e37585828e43160c38ac6ed10f11b3e06a88608c2707540eb881310622fc441545c5877e184a2d6ce390e7246bc7bc8e42808f154402340d581aa21a22c7c5870463129461640d590f208c406a90bc8a5f1b9c2aa864b1e2a300c2f0909c846308c429d80d51d69132643984a989a220a2118c4a9213208c2254c4a90d9e08c406a8f90895308c4435881f09fe219425484ff0b1d12a693984c8846321ec118886b0a5e12a2264c4c910e5163e43284d7105114be29e84ff10ca135c2648829214e21ca254c0d50b061b74424883903aa14bc1c680d5077e0ef42a787670b0e16b4390873702ca20a418d8f350d0908c606a84ff077640dc6db40d5846221ec2c7883910f2171406a85370b8a1c54262884903aa0efc439854d05ea1e7c254869918251c6617a90468e2b08c443d84db09c61314367858f843221e2118c4c504621b8438a858f09b621244148557071a0efc439854b073e080c0b284ab0f3e1e8c3868c6710b239a441c81d50a6e0bd238ad09910910f561eb83d500223bca2c7c4ff09e608c489e88488773408423b42318dc2153c0eb838d098a13fc1dd83bf0b1e0ef41dc874b0e9e14f438c876705ea1db43ca880b0e8a43d4479871508ee048441484e30ffa38a48228365075a08c43e18d968e2b1c54412474f87721d3c29b852f10651d3e1dc854f03ae13141df83bd0ece1cdc3b6879507760efc41c886b0d0a312439891f708ea0484427831b10b219fc1c090c08e970ee426281990e961b3e36788388e970ee42a781d7071a0efc1de874b0e321d9c3b68c6710b11d2e1dc87190772153c43583bd077e075c3b387950a7a13141dd8e0e8773131427484db077220a2390c1d7077e0ef429a910b119d0ee61dc88728e3314bc435471589d221aa24ac03500b2025a1dcc54d092a0ee48254713827246ea388c6f10b0513fe27f884924da207a37ec19107a64502367c86b10520eec1df853302561de48dc46c585a20cac65e461385ea1e7c25545f1a1ba188c2f7c8010bdb1e1c21e45cf82561de460d45cb825620a22e4c6ed2441170663688388b5b0efc1de87670e6e) (ReplayFast.packedGroup 6 0x240e2b28c0a901f151c40748dfa3f21eca42cc5b70c0120ee1ef88ef031620ec89e8899115a15242b787b30f7a1c3444f880911c520ee48184c5031644f442c852b20be237c456858b1075240e8c5887e91f317f433548598c66216443f856523161bca46fd05f0a5622bc48188a111ca23e422688c58ae222de3d987bd0e1a202244dca3314860bc4493487f9d7a0f7c43f4893888212d243fc8f51b9d21ee1a28ffe90f307748e948779126226c443812911bd21d6359827521ad21ce1c2801d1d9e05140fa486f920a238c178888a90db0a6401e8ee090d70e840c04869870a38a23a1c5490e850b6e16d90fc8ec3156c3b041b580ce06d2433c83314bd21960ca818d0039218e3258f150d521a8c8688f290bfa19a2430c6f71d5d062e0c5885f8aca0ef242dcb3b13020bc45c6484b9fda2112423cb2f0d0e2d820c5c3df108e30ec0c58849909232da0c5c84707be062c2958bef0326417c734856f0f7a1c3447788ad111646d4471484787be062c29584a31fe6212c0cc913720be211c2b787b10f6638d471c88ad122a47a4025880721ea002c477484b9fe61594379884a909f142480d418b870a213c0f8884f01ae159437983df0316216a42ec8e31922241242dc63310b337b442ac9050d0e238a427c05f070a310c26a85650de60f7c425c4f71bb521267c08f18831714ac7f9818b108f417c2b787b11c6a22b489788f311e1135626a8904908b0b4418c44d589aa222a421c38d19d10bc609682f0830b134c2b940b18a1602c20bdc18502f521062b787bd0e1a20fe4ca8c67169520f61c2850908c6093471480cb02bd20ee2b883e70f61002e4038c2d1c6a38945e892450ce616ac005483996a2324459345279252319c51d43598a4e14a452a418ba26e1f540c590f101860d6241ac68714a920ce3438a3a9063113475540d58ab603520bdc17b003920ae36f891490531b7c53748258d0e261a411c4490cd5207e4c690f31681206e9528ba88f6f1e6c4c6456d825e164a21cc52909a60f0c2b687b7087120661b5836713a5205e0b9800f9e3a003a40ac6f51b9d204e373864b1e2e19bc7c285ff055520261b691f922b11fae13a86b3074a193473383090911144e8fc8730808b0e8c13a83850faa011428990351f1646cc71e404582ee04e402247e986e2079a3eec8a915b11f6e27484968d9f0e3436747d5870a495a3e9ce6119211f46061850923763e2c08f47cf96821a1c5cf47cd8a92298a3bec70f0ef91c06380877c8f970e945e647ad8a5615c43d0c7a121b91eae39c8e328f4b437456d47258c9e19b4392866e8f3f19cc3cf47a38c9e0f323cfc63b0fba1e0a3cdc31f16811e562d5875d8d121fa43ae47938d6a3a5a3c6c11f00391e161c6838b14c900863708bae800b00140104683800a1a0a09bc005026d04be002812e801f00140074703800a1c0a37cc0050df1002e002800a8f0700143c1477d800a1e4a3bbc0051e99164e00285928ebb00143c246fb800a1bea380c0050e011d461c58389145117a61c285e88e4f103c33742fb872e0df413a82fb1f1d1c9630c80430b620df47658275189e189c2ec85a10d6a0be2035c06b17d91b0629886870d811c8609592528dfb14e465046cf87122c6a078c275070a0e8c0ed821d1efa086c32282b71cd603dc07891110a1a280a358c6331bad1a7e7be86b08d2b1b7c5d74677967e43cc4f745f182423ba22f7cadb0bdb22a45c845e98a7a4194714803704b5173e1c190650a7a337c0a8825b873e096c05388088b8f43441f845bf872a0cb45f045a589e2376a116c52b186208b475145918dd639e2014c22120ee00a22c7c2d106522e4a2c6c0030559141629c87370ff20a1c44b44fd8dda168a254c745101630b48f4869902ca310223ecc9f24a9001623e875100090efe39b87b10ff22f6c8c48570877b0e843568180800b001442442f5811a041a002c00506f20014254852d0a920ef41df81d509fa1d744018897000a12a42968549077a0efc0ea85050e82079c27e82f50f6615c4219886888fb11f443d458789d616922b3c4c5226111f6254854709fa001429683bf077a450c3d9857103aa1d74401847d0e820de45ed918910d1157634c912089fb21e427e84a90dbe465443d44fd89521b94430447d800a12a429681d5077e0ef42a3850488cf17b439e43e788b6491a1ddc6131c790d561d086a50db508061c58dee81ab1ab4629400581aa001443b4191815600720c0c55f0e4104d61c280c903e900363ed8c66800b20e42e78201000a04d40c088290a7e1364267887b10ca2184439800d08b6156c4248f3f0f92064427e86fc830304d429f81d91cda3ec441484d9099e21ec43288730d66116c2ad852301560f9c740413586aa20a2006c6e50a560efc1de81d70a920e2c3b385870eda06944674005800a21a44358e8518be446405988610a561b942f78623109d00162e7820110d214ac1df83bd08d2159c2f88005001a21ec430885915261a1c4248c770a921d744018879191222ec427400d88d2051c2e340058b9e11a42f884d3033214ac26283bb077e0ef433f863305ba0e0c8788181000a0034630855d0ecd003601d8eea800b173c26384d308d2080429583bb001a00141df879508fa119c09a45678a561b942b38121028e21641dd83bf0d0e32442c4cec508f9))) (q (q (ReplayFast.packedGroup 6 0xb1e2b987b31c72002c89e8395065a0b1c86e8e5f14350b1e005832d0ae61ec41ca82490dd20b1c32b83ae858f0e547174111801644f412486e902222c942b9913d1c5a28bc3e087b11c6a23cc06b810901923c3a088c5730f6638e439c852900160ea425189cb145e075462485490ad6225c8d78bdb085a1d6c163846b0cea044422c87548f8316fc51785730dd20cb43d987390f620e541d789cb068e0df4624906f156d195e1a3906f054330944ca42499b9e0a8432b860925521d3412446578aca1bbc0058b4d0d9a112432b82450215195e196839b1c610a963e082a3854e0a946ab42a18aca1bbc00182a103b2370c27b853f0ec23bd2150c00b17e2355432b800b0aca1bbc36686090a522e4c4a7874d0492366450382a10546458a5c9c39b1725177e2ef90ca9aab15945a6cb4d0ddd30061be91008caf002c19685650dde002c6e18b4d0cae4664366839b242a0eba4d8cdc9054a36624a0d0dd1281253e4a789cb13622baa5c9cb93064e40bc32b90ca919330044a8489d8546366242fcefd1f4d208644e8c4911911f066fb82a31ab91c0685987c080171c0437283df227a1c04005885f104226046aa8b9b14b214ac6328b0898df06746374d5589b22dea264c38d099111f600a847c8e27051438942258b7a0892119c52d046505d618f817491f318a447c47258dda1c9269cc4c71a710f261d483c8887f1b8c21f4d3f90762ec269ec53d009d34de16c890a892b103424a4d1b84ea2f9a686c39d1d8d3306133901686670ccc31942eb9f1e09d41cb834b05d532061b58fc48eb30e2c3ac4c3186f2471a4bcc3a31cd5249636f8c308be706642f9419387120e2c512400b8e021b94294800b089a1c042b2897903260f7c5288aff16160ef45c38567186e319438d9187098a42cc4f3867f12492c2e1c4838b145d2b2e1c4838d071628c2542c44d143f0f7c5c241938e02064c16c8a01997a23624e9c389071a236a4bcc00b089a0f7c4bc492588b614fc847483f8a560db45e7482187120e34585480f8a5a0dac5e7422d86da08b22b3c54910161d143d98c2d21ea47a4479856f0d3218d40b280d70acd1c065ab800b07be11345a7465fa1ba24ea0abc3790cbe1eca005c9d30015003e6248aca8017217c41f8d0d094644f4295800b001e2084492838b0a9215c43de870d18ce2c24576854902ae1eb455a415787164a1c06b85490ae21ec471a81f902ca15944078699181218d40ab80c902aa1c02492c38b0a5615242b887bd0e1a319c5858aef0f5a233c55b8323041e2a12410c52b144a28c41c6854706da15c43d687bd141a1c3463384c9143e0c8c1078a008017254c492838d0a8e302494385710f621ecc71a8e3903f2012c005400f8a56003c517854907162082007c953001e2492410c5710f621ecc3de8e350e721c340fc8cc113951c061ef8c80801f0e2c2a489491042245c2948571250e1ec43d987bd1c6a1ce438681f91c4e23ec398810f0096481c01380b7001d19ce721867317b6225c05c80b70c36187c3804d0d907e2bda660c36b1c4e06748ac483f8a5633041c4913d107e151c2b887b1057e0b0417f85470ae2286c293c527141120fe660838910be44f453785490ae21ef438682bf058220fc5738ce9841e2aba660c52b1981334e06481549983330489e885f225615c43d883c785fe2dd21e2c3c7078a1c02665c06d193d1f063e08978998f0afc50d45278f7a1c341078526998344f45254a33933e3284519419381da064a65ec2bf119532c66248ca11571327618d87aa99370a8c6f94c89a18a04220a8c38302a207b2058ce3d06a202c41674c8189ee44c2453c3731e250b660ab88a705b242b211fc275047d0b660ab8c81114e0b644f2c9e5069532062b288a718fb487c3774bef864e4792549c5b70ce1229e0ab920d10fe24440ab8bef238220ac54989150a56417c1be856f0f62201c45388ad11b20e4c8b180d724321d346ac4a9397de2a4a63dc7b30f5738e43d54bef8a560f7c488815717de1b74374913d122a0e5482f837d0ade1ec440388a70c6a22b41c9916311b20ebc6cf832d0e99229e75190f50722229a63bc06b120109266e282491b311eae85787aa98e31adc8ef4c699f0a127a630c37d02e1091e12a82471bf5314e36f8994989734a46c8819b1afd30a636f8b24984b2d2c4d889fc980719bc33685b107be0fa43034c0189b22bfa5f6c37117ad2f2e36f8b86977f0e543c94bbd867209aa11fc23d047e2d641b145c78fc608f464d42d98c9e0b6407a8eec85b30e5c13a837d0c9e3bb4627800301f60d8c11fc2d9047e171a5c9c6ad0bd52e2e84f8c408fb31acc3ec4b4d8ab64612581cfed22ed11862308b0280db06340364b038d4e19f254cd20505312a4e9118156951b36a46788cff03563412532c5951fb1058e3a28e350e7238e43d88162949f2c0c6eb84731b6d28d60ee8e828e0b28d4527870514a528a62de8298907b116c41e415782ae274e36e85651d5e1142493c40507f2346a41dc6e516e11aa632b86a882af055c477418b8ab6444a0abc83b0316055c6408f068317249c0ab818b09ca162c6e7418b922220ec493918b098a062c44c913d20be15bc3de870d041e4a6445e83231115249e41d892713a6053c8bd49d382ae45346ed492782ae376c43fc3df17dd055e41d815710fd) (ReplayFast.packedGroup 6 0x201c71a818b001608bc48a91e911e643d4616816501ae18d434c82bb0aca1bcc4778c7d06da407418d84c88ceb0e7476d422f845e062c16c86750f6638e46b7467586fe002c1cb87b11c6a201c16c856523d230b417481650d3209ec33a8f33109e3ff233ac39705d209ec1bf82d90a7e3ff212fd05f0a5221fc2b7422f83160b6433a4209864626e20c5c00b0aca097c10486dd045e062c69f422f8412097c2b28450841308bc10486f5001629ac29480d50c56286c514844d058e294a514d1cd0ae118ae1ce81d9070a09d40648e5b14521e4c868864522d508be11787b31c72082437a862b0015275e1c68a6e8c5714a43b98ff6845f082412f8a4a84130824542800b04be1bd410489d70a920e2c3d88e3503f6035c2e887b31c72159437b8eaf045e35ba308c38504ea032461d8e5b145242c431586112465275e10486f504be159437b8eaf150a1ec45ba800b0aca08ba4dfc003047d0b263fc90dc8413002c06a82090dea097c164800a8ee73ce458742c98aca1bcc1c58549059235543d887b31c6a38e40fd80d71ade17461ce81d9070a09d40648b0f0f2628a473942c9871615240ec8565045e1db43d887f918ce3dac2e8858d05922cf22e8c4170b1e357220bd0dd15790b260ec8385161e48d42c68c3c8413002c06a86f504be0822117c807185a1a6487a86351c6a47a40b288f301ae3ecc1ce822f240208f411a82e9227e0cec1a4909700da327c0fa884f09ee1044083422f873a14fc71a880705d23ecc1a4827b047a3a0466581f48413002c5ba85290aca1bcc1c98565041239a464191631bb63a8c06b84f70c6a105a104c29b18fa090c11a82c91b461d543b98209045e1744652423386d626fc11991590e6e0694672499f8e72267c8af8a32937f389c1b5823303564562430c73913c63284731838116611bd612f8da110763684535800b243e002c1ce886104be15946d085290dea2a143d887b30f7a38d440387390e1a275c16887b10c5e379c4df831b20de188c57249bf8f7a1c346d88623119e26fa6d8c7bd0e1a1ecc39c83791892456456349d798fa275c11a8fb290c3002c12f85651de2368443086f518fe0ab463e82751aa536a63d9873921bd1dae084810b084a1daa6d0cda10015003e00789e29b4303bc327810b02120f7c89483eb1b3f00bc04d4d9987163f024ebcabf13c646d44eb4d9781de483a63ec33b1b662d3630283211e19097e5a6825f00160e5c73b8c7d00153646033810a98fb159463e4d8f9c5a16fc45ac2751169097e0058397169a2f84077864f1f0a0f7c08582b504be3ec2627c27505d622d41cb8be11cee2c3c12c8663189d35fe1bf92811dde327a6b7d0dd15cd0bae06482ea9abb193c6014d599942312455e4a858a9214a4542857094a70f7c5294d57994231245074d558a5215bc1ef8fb6877f0de429483be957f32846248abe984b22a45714bcb81de193c8948c02972717343394b4d80162e4c36e86df169a3abc5da4b4d8dba42b45a64b9380162e4c1cb80ef1d3e197415c82b706920c1476f4b93801615945c986ef215a18bc6f3862315c52e4e005843b169b0e5c077864f227e2bae084810b0ed700bc069443b872e09d488b42498a521e243b5843a822346545cc400b8016092408888f5a32a2442088c111049220aa3b2c6430cd9092647a8b9911ea1d94124800a956f0ddc3118c4901761cf43a98288940f059492949b197e229aa47ac1110eca23d45da894f8dba3aba47ac00b022223d48ca8bf1105123d600581110eca1b741ca8a07153639dc62989fd169615241ef8f5d179611345e248b586fe032493492908ecb1b7c0884249a32a2e6a088c11104922402346c68d093909260888b990016465408882491735150e29689e88493002c088898117e2296412485431c5a216a2a1c53f00061d947d842498a56159c71c873913d243cc8d78e43167604843b441118222150c12483df11e909262a18111001609248ca83df119909262a182490e0b0ddc311887f1249150e55b800b0222113445a800b04922fc4163c52906ee43743118e39124a159c1634249929e150c591854300160924005854302222fc45178bf1089a14a41c985670e36272c38289b08a87150c55bca850221297652e82f11471150e08885430015281e3748eae8e0b032493a87048a87150c22689b093930fac64f49b187be2b3a2a1c543089a22d68ca83df170d150e22685290722150c06492752522042408680310e0a037c83047058e0a0f7c3804705a5220434018810900a6035c361916307be038c3828e3f1169150e2a18bf113620b1e1ef82c69363113426a85290e36159a2a1c547089a14a42b787b30e3613561ef89e68223002c08882d9129e43743d688030a8615243c4857309aa22b427f8674929f0b6446548c9a1ba2ad244ec74d1b3d1f0686e8a1c8ceb232c32bc8a9113d116686e8a1885432bac87989c882230f7c0884249a32a2c92088cdcf001609243748529227a0444262870111923edc22d854707221fb42b886350f620a84163ca5109b224a2150ce3511e631348be8d9e8223002c89e82490dd214a408882a10b7e11642df838f0cae1d0a150c1110016092416382a1227a1ba4294845994de0e4475186350e9a26c2150c1110016092437480ad08b20a8232bc74d113911662b982ff0f61)) (q (ReplayFast.packedGroup 6 0xa6c1c083a900c2083c001828b17923aca381c52918221ecc1c685470e061a0e2948c110f660e342a3836d0d062f3a381c2c11c720db435f8bcf0c320c6c107903b111d08b62948569099e194434e869b09520ea42b2833d045901861c0836d17a21afc5e7867f0c320c6c86080f9053221b41a88f8d00c240ba116c52918221ef438687b3045a191c341c31b064638e41c082810a520db435f87ab058a186c30f8757041e20b43bb422d8a520b041688c110f6638e4328869907020e342a3836d17a21afc5e7867f0c320c6c10791eb2076265c0ed839f19c608b433bcccf1d2915a648585470a5215ac1f886470ede1dc43c485711ed615a4064862b02aa2c321f8c32307e1191e1c6928c8ad70b041f845698e3627c21f8c20f154508fe33f8bd081ef186407b41f5801e14a411781f5099e30443de870d1086238c0078529045e07d42678c110f7a1c3442187b31c72105c007822f03ea133c1d48565067a08fa1b1c20b041a305c417423f8a52133c60887bd0e1a210c3d986510d3a1a6c2a389d510ae0dac2b4871b0ad6249430d861f0eb907d61c68529121607d411f8b3f001a3cf43118b9d24ea2b62016c53f01920e14016423f8752159437987b716820e342a3852906ce478431a8bd5001907d65a08ce113e1057e51a815e81ef09d41cf838503b2396c00180c3047e0d8c15880f707e1003e00788ef001e07d448a462d8c5a11da0fac00f03ea08bc485852909520e544568e2d06fe353443745698f2e1ce4267852908aa04ac6539143085611da0fac00f03ea022426785470a5215bc3d9871b113d07d60448e2d099e151c44f8bc511c50226117890a801f003c0fa856916e62fc4117837f0aca2f9404445a5899e4872044c529011115a62d2822f24da14a42b445a583ea003c2d241b381d606ca2d2c565072a21fa28acb2d22be2b1a0fad26d001e08bc0fa8bad16e6424429484cf0ade1ecc39c89fb194238b45a441f5845e4244007852903ea12a45248529099e15bc3d98739095226ac6508e2d147107d65b38fd103e907fe3ee89ee83eb4244294856f0f621ecc39c8a61100e38d48f48c2d02ca1a64620867683670e7c71e81ff0a0e06ca0dac6470cdd06ce07280a30312327c3d78103006207ba016cc3b03ea05040168e811dc2430a016c0e900f6041a007c02d1cf608bc007802d03662da45ba8529036906ce0d980eb0fae38642838fb11cda045464f843b80aa042a0d9c39717c20c6c6278529212210ec267856f0f621ecc3da8e351c721cd428a87c102d632bc0d980d71b21145629485148877424421d87b31c72313c3d2402da4da00b219ed2750de61692016c529045e00b419e856996d206d62548a4a805b003c1178bf10a5242440da84cf0ade1ed439a802d011214a484884cf0ade1ecc71c851589523fda0dad0910a5206d41d1843b8a5215942b7881b144235fc12fc0e904bd0e8e3d98e390f4906d6848856524ea206c2b787b50e6a00b6064929102420e545f0831b036a0432007c02d045e003c4f08bf113fa4244294843b13e2133c254856f0f422662007c02d045e003c28a8529227649f42b787b30e72328407583a303b615a413a8e7d165e08741c08f7d0c8914565f8800e85f738643eb851503b60bea007c02d0a5208bc848868324fa15bc3d987390e06218400747038e7214a45b484a9133e1ee2341c68319fa1c0c3d987390a5210ec3c88abe8e0733f43d987390a5212a421d87911aad1a0e117843b0bdd12a61c98e36867b293457c816716d505a64e589f102ce26b20abcbf116d102260b48a6e805b14a4117802d0112055c25440898a5217bc67e87b30e7235643c88568805b08bc016808902af2fc44f0408981122fc45ba40898a8e14a40ab857101121ecc19e83910e7238e40f28af71942390c090876915d9055e2948bf124fa055c2b740898a8e0e7c0ed85650ae21fb43d986350e7232845f886f3165e0b44044866c805b14a4117802d095312a44f989cd02ce26ba254c9ad072638dc4f8402d845e42440168a6f045e4244016852902d32c945d78167871e38da016c529005a059c67e8a6282cf1ecc39c8ca114961eb451d402d911214a41c98e3716322da443888150c7e0de440587450f6612a461690f523d207ec2b78b41103e173431b816702d203640d1819f0e7a1d0487b88050d0646240168702911314a41c98e370ae21ecc40ac739103e2da43d6c32721251c1675780d50ded08ce1b5852d0a920e2c119856f179e31bc83a422f845e002c5cc422f9b4208ba163c9e919422cea117c00b1201062e22987668017002c73d818b045e24a212fc07b021508be0c5825f1112062c117825f00163d0c16385490e0a431c005425f84be08ba382c7ad128508be117818b18a508be117818b058e08bc382856510291c160c5822f132a1c143d8800b0f6638e44bb4a19928631244904977872e0ba413a894090ff1bbc73b47058a9214a42b882c7889a0f7c4bb422f83160b1c117800b0aca1bcc5e5422f845e062c163c88d05b21c144a1422f8016062c2a4822f1aaa1ecc71c90dd128a0df46278e63124508be163843b1285062e11786dd001639e40c546f58dbe2ed20c5c22f031620aa15dc6231431097e06a800a845f08bc90f800a845f062c12f822f0f6638e40c582d91fed08be3de870d0f62) (q (ReplayFast.packedGroup 6 0x14a42a284cf0ade1ef4386805113960e2463389d480a314a42a284cf0ade1ecc71c92450c361e5c39c87b103aa08ac71388fb194202e405b8123085a1d6c22b8aed0a8a133c2b787b31c7249145e885ab0f120db41c4836300a103c6325890b218e06bc294879b01e23c040768bd3061a2c641c482a519aa10cc6f789f081e31e6c1b68751075a03c43b740f98a8a133c2b787b11c6a412c1c482c10a4d03de07b800f045e07fc19e81ff02ce03dc117800f01f2133c29485450ade1ecc71c81af21ba2b1a07cca451586152407c90dc83ff38b40b3c0f7001e08bc0ff816705e20cf619e85290a8a133c2b787b31c7249ac461433da4d6242a178c52905e203dc0ff8167001e1514267856f0f621e742868a4b1d3e05ac34c84ae85e303dc0ff8167045e2da207cc8030f1203e20b3c00f045e15940b38563232a13fc31792a509e2374c9358eb682cf003c47a837f001e0bc40b38edf0cba03bc74f83050569059e3a785290a8a133c2b787b31c7211640b388c885e308bc00787cd0e9e3f4429483a30add07fe07b822f03fe0bc217ec23505710bc629482f10a8a133c2b787b30e7238e4658914a85e3276c4548ac283ff03dc294822f001e46540ff84cf0a8a15bc3d98e390e7227e46508abb112d055e86e899881ef003c359856501ee055c1568c7f13ca1acc156827517de478c85d86f682af055c07b822f16d2003c0d781b30a522bd40b38a488367083c3598381179209dc1d082d103b6455c10e821b1db2476c780884b17a506be1d08bcc82af38b407bc00f0a5208bc07b8157035e06cc2a284cf0ade1ec471a88ef0c56174430880d701d632bc44d41b3845e242c594862b0c220bc45ad41af8d66363c2e3890b01ae1514267856f0f6238d465781699cfe22b20abc0f7001e14a4117816902ae1514267856f0f661ce426c8529099e15142b787b30e721ec471a81af01ae03ac6578a32835f1ce413a828116020d0c28a89ce82d303dc007837d218e279443a8f8f05fa3a7a0abd0c7121503de117816901ee055c2b4800f0742146a0abc33d16d103de0b480f703660c6c600800e81ef003c117815701ed05a61178169035e2da42b4c8ef099e159493a884709e21ac2286ca4b02ce2bda0d7c22f001e0cf40d788f487e3059c46c41af8a52133c2a2856f0f6a1cd4064874f25024a4409085a5035e059479f8a5c867b159448580c92502206c27886330f9e375a0b4c00f0a5208bc0b481570a8a133c2b787b30e720cf41f884d9912a328446e43f18a521514267856f0f661ce41f8919511c10fc6879889e868743cc4ef433d82d22fc40d9422b83aa1154653812b0c5906ce2948545099e15bc3d98739165e43cc4f0415782ae242a0b4c0f702d206ca0fac9ab194228e20d9c5290a8a133c2b787b30e7206764d68ca1147505a62948545099e15bc3da873502ce1694576812902d103de07b87cd01f314a42b7927d232a3f4207bc7b301e31ce440f89f080c309ec33a400f845e003c03080f901e214a45d78545099e15bc3d88e352096245407b81b314dd03de9368a1d057e28c2078c529033a1514267856f0f621ecc71a8e39209603dc0fa88af041e22fc16088db01e2244a0fac20f04561dcc0fa422b81920e148d3824d03da0394286813f1dc22f220faca310582282a07bc19d0a521514267856f0f6238d482587b31c7207d411588af11ca0d9c35f80f7122508ae31585d101d629b20fac19d0a521514267856f0f6238d482587bd0e1a07d447289d318cd07d60fa8c67071249d40ba8b1283eb49b451e419d921607d4115819d1686083c55282c1163618ac5d6422b8d9e1e1407585d083eb49b4848419d98ce1dc43c48367063e14a45e78f6b09b22e840168b8081f301844fe8061001e08bc07c8baf0a521514267856f0f661ce40308c4915cd01462a284cf0ade1ecc71c8bd10f7a1c343c487b107120eb40d3819d00a103e607c8baf0a521514267856f0f6238d482581f505a208ac4d78343139908ae2948545099e15bc3d987b11c6a412c0fa82d1070208ac19e83438006393a19ec1f5164908ae7318a3083eb0b0467440f983ea14a407c8545099e15bc3d9873904560d0c3d88e3520960fc419e8c6a87e326bc6508a3c8687239487988a0867b193c5a490f313f508ae57790f3139903e629480f916361e147438bac83eb14a41c480f90a8a133c42040518d121f9c37d86ff0df20d0c115829d00a103e65a18f2113e501860fa800f00c203e419e8529099e194434c88cb057e0b0c46c8d0d11790cf600780f90a52133c60887b31c72437403080f90a5212a49368a1a85170d5c1a482f681f301840fa800f045e08b458c8adb058603e434c8c2111a508b615f8ada81f334345514061801e03e40fa8529045e08b4485828b099e30443d98e390ca21a64254838d0a8e1cf4030422d83ea159400783a901f208bc11684cf067a0a2e29484cf18221ecc328869d0d360e342a3836d0d0624945e782c10c320c6c81d820f136d08b614585290ee21e24116428b87e2191a116cfd1182103e60fa800f045e15a429484cf0ca21a7434d84a9045a1c0c3ab806185a2133c60887b31c720e3475186350ca21a6425483810a8e0db45e88bcf0cfe0c6c1918061041e03e48f5828b116625e445147578a5230443d98e390ca21a641c685470e7b) (ReplayFast.packedGroup 6 0x13ac0e94283811a3912087c2830e5d001608781310009049e09388168c8f2fd40f34641875217462e88b448be33d6418c43c1878202042f840df81be023409d81c88c5b040c13b861b81d2007230bc719039118460778bea87832fcc715835102ee05f41e08f8a8be338ac076817702fa431408145ef84f2185a2bac3370ae9177e03b801c8ba34934554414b87423a5481785df0db504ee09d814b0039172e0b291968b8f0cc4908427784ee430a105c20b041a1cba2d2c37306f224622b4cf411f09158e862854380660432293c6e70fbe42f43258f151f0a19bc074830a833b0e54374864d033a1b5228ac6ed24450aa615489910a2a264a28dc32d1c8d145e1378ab68a2b1bb454d83951cee1f94319815d124225844128d6d0266261a22bc66d176e19ba154c99308ae0aa4445850d84ea0e7488b42a993020aa44b744798d0e11e221ace8b086a36d2244c37919b10b8e2aa86e70742304c36c90d30d4a1aac32086710b6e1682154c88b1322264c22b82a912a20b0449942a989120aa449483b9018e096a154c38d216a075c29a836d0dc225444908c3709fe1af4342820f12c2037440882e30eda43d43978e35055223ca27fc2ff0e6d12264ca84890dce2652244c8631025115e4c889930912115a26cc34904f63ff2244c88b09122602267cc870ff112264b78489128512be7478e9d0ce112b66248737071a321c578448986d241fc244838d0dc243743fc88050e1a0eb418d9201125112267f48994827f0e0c66f813f193e07ca22cc6e11329115e4a8896f057e250a21fc2ff0ed910a68b890ce884f3b6436d43c98a6e23ea1dcc0ed02110ece7048e1707f634921d8c5d708310e9e1e4896e826f043c09b43a38636233a0a8c1d9070a21d2088cecf0e7d03761c6881121ea20243a29024801f0374028800f0dca2d5a06ec00f02220bc2051c52b179d014606e805101460bc40a8800f1201054679f80e50f92062464f81510c250cf629592448147003c0518900858f1e242e040a380a20374051800f10b501460078b99001e08bc1638b910a560142163d19505e103760078b99058e0cf406e82f0867b14ac117800f067a2e44028c0510f6238d45ab904b14b10cf6295800f045e2e4402887b3058e1e444f442c78a5608bc00782c717210bc60078b990a560cf41784343857e2b4a178c00f17360d0c178800f045e0e342a383a903b215943798b91099e12a402886511d461ecc3de86990c6a38e43868a5910860db45e89245073e2cec5e7867f0c320e0c168831b0cd247ac33b902e8687003c1a18b9a86c720343838e5486870bc41a1800f1c5a2d5a1a1c00f045e2e442548a59073e2d5c2e5885a85e3003c2a182f10752003c64a822f001e0bc44f48b9117360db402887b30e7232848dc8e39099e0e3421f86511d460c8c34d869d06c62a741a1820f15a50d8e42989250d7a18343ca4343982224943d98739050d0bc6007854305e1081e103873685e30cf400782f1058e2d5c4f480510f221eca163c0510f661ce4163433d801e1b7c5cd42f1845e003c5c842a1806e34aa0ffc31f177102de21884290771003e0ff80b71076003a115c7370f3a2fa2103c79d1ca903e639b80f90e7507fe0d980b717e224420facc971df506ce00780b7036607d441d8a6b001e08bc5d5816b099e15241bf839b0dba157c73c86d716460ecc34c838f063612b43a385f1174907d60d980b7001e159469f822f001e2eac36e852914d607d43a28a9b0e7227e46508b4683eb1b745fc838f1cf22c8a0d9c0b70dea003a05bc0b72426003a0ced089013e0d2418282b28147039405180df1886145c7408347018a327c8ed90b881f31e6407c416781da3e1207cc1d5084d02de007822f016d03de13d8aea816f02dc2b2845117e220aa05bc695016e159422886dd24cd02de414856508a21b7454d856508a21b7429486df13fa2d2c6508129072a2eec39d8c290e6a20ac2d2911706360d241d840518a8a366a007c0f70752003c028926b0aca02dc07c86f71cf2235a07cc0b701ee0ea40078051074e15940c08529045e49ac48584cf0a8a15bc3de870d0f6638e406e841718ce0e2446491b1061a081a05bc0f7001e0144294822f24d6242c26785450ade1ef43868e7f11b20e241608c67016d014602880f7001e14a40b38545099e15bc3d887b31c6a38e48258ff70a52133c2a2856f0f6238d48258a6b070a133c2a2856f0f6238d482581d901f21fac517416781ee0ea4007822f0aca059c0ce86f71cf202e456d419d845e003c07b816715b6298c05c862307160e9466a8bcd0f6d059e5d5815787423e6c244864b01e319ac35586a50b6e3ca205cc2bf163102de45e820f11c5014602880f7001e14a411780b901e227c42a284cf0ade1ecc71c81231cf602da091c2bf138903c605c83a70bde33f43d987390a5230945e68d58817314a405c89f10a8a133c2b787b10f6638d471c904b02ad02e611980b91b5233f205cc2331152285205bd0dd13750146117800f01ee014429480b70a8a133c2b787b11c6a412c05c83a90aca1bdc73c80f1036628b2078c2c1041e2ab205cc5290a8a133c2b787b30f7a1c343d88e3520961ce40fa8e7f05420e246338b46816f003c11780f71756014607881af0a521514267856f0f6238d482587b30e72014473f819c80a3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e0c7f380a508411e7e372896e8c3b14ac494909103ae15bc4ca87b3072638e475184830b9a250c1bb89250d7a1ea430e85ab0f3d208e36e82dd21d605da40fc81f0b1e26e240fc9fd01aa27c240dc16518e51ede11787b6902f0dd48e84815a3e61eca409c3fd1b6d091e1238d128f9316dc81346e392461b8c48d46a9943226022c3c3750a5a07922b5c329242106ce16e8e7b02ed06ae84b81ec82ef38b40bb86e502ee003c005879501be159449481ab03662654379852b186e13fc73492450dc626046e7843311f506ce1c484a3254a14ac6328994835706bc045c00f1325002e0d5808b0b0e002c007898c8357037c045800b0aca48bc5c781b31319002e04581ab2082002a0d5c22f011606ac045822f066a1aa41bd856b120247143e48e5d069e14ac4f48b9b183e159a2b5c08b045e3c9c2b2856a8f9319ec0a390f1017e031464f817b00ee07223dcc4890e89177e04085de8ad71bbc874422d8e5a0742045c08b0f2a1ee42b5822c8f73022c5b4443980a225fa1e3c2ff077d0cf615f899881170f1c37287b9078e1e542a482330aca10e43e4881301161bcc19e83bf05820bfc674433d8a520e3c4fe8c37067a186433686350fda113426a48138a9208bc65e86c51026131440a82bf15ce27141f383be902b0f7c15f879090270b042a485290ade0afc3d98739071e458c06b8c65138e29f41e4808d17e91f2611787c9045e19ec4098cbc88730f1c3ca84390582083c54e443986861e521e3c2330aca0f1c8c58450878f08bc1e384df0f721524119843916ae462c4f083bf07ce2dd23f5c3790a92458c83a856f1cde02d221ccbfd045d0f1e3ca87b90a9208cc21c8b5713c222a41df8ac901160f1a21cc549045e2d5c3e48b6111de2b243bc90f10c4613940598439169d1f266078d368f73037c3e480df0f2a08cc3dc852b07121fac3548cc7135a1eac1ef918b14a229bc22689fe8f570e041b687b30f7a3a943d546a981be2962351c20f058228222e0c80f06361702045c08b0c963c54354866d0d4643423f5c22f0cf61fac409c9c921e11fae16c8cc682c70de40b147e7974e134c5c347d78a560e3c63282bf15cd1f36053801c8f931b9452547b780a2262a3d2ce911c49044e089872e8b971fe44018e350e1607e42e591ae846720ec1198baa84ab01444b542338f2a1f242a480df0f6e09545b887cd098a27e429682330fae1f9c4c98b99057e113457187a50ae20e0419b8c7a8fcf152411783df16f20efc1608e35152a38943eec08d02ca453a3ebcba509a6287a3e6c54913f214b4897856f01ae1ecc39c8c0511f51f2606f8a6a8f73037c525425584aa1ee460787c180a2263212aca6b04aa2da415f8ad884ab152412a822f0cf6051c87887790a56031405f8c9f098a05ec03b856f03921ef418d870d119d09562b286f7045e19ec0a390f10ef2031405f8c9f09ca05ec03b81c91a1e0cdc548860904aa37823dccc0f045d1ede48582d911ad1e5609b8aec8ec7012c0134475950e023c0908a0703a10f161e284748b830e0463d85c08daf0b441c1814721e21c6436b432587160db42a481d70a56131c69c883f20ea1ec43d982c302da38e41928bd1067a1d8c340828518f10016296838b0a921ec43d98e350e7238940fd8e27000a23ea21cc44d0871161e19a80ad013d04de3ca9041026d06ae36e90e8826f1edc06f8a2f15ee1e5409b8b110356272c1b688510a9214ac0cc858715fe2c241df844d1c6a4a1c2b887bd0e8202d47124587829e23641b6838b0a92023c5848f95077e0c6c71a88fd0b0d04de09b84c709a62c641ef8afe835706ac5fe8b10835704dc26284c716321de446c413787161524295856f107e1ecc39c8e3917a20cf433f81371396049c1438ab4826f0c6c1c181472181049e1c0838b0a9214ac2b7880f193a1eca05ac04b026e0792013c37522ce02d40f28027024d06960d581a524a51ede3728af68f6b16748fa40df8f7e037c007896081bf037c62880df24d61e36007888a82ef003c4b740df82ee037c3c647ad96d213345a7478d82ee1e348df88ee8f2f131c4f6447d80a225ba0bbc1770f1a0bc45f8896e82fb0bc4629417785e2222a076c0ed0ac22fcc715834502ee05f464f847d016246ea0bfc7391c721e5a06fc39f05a244e4195817f17c6039406f47a585822ab236cc6d911f51dae31a876b08951e36936878d11b11e5e143833c8f2b003c4a8478d8f1a238a20bc41716751e4656b84d3159d1e3665e82c1041e22f2371c6e300a2248232dc36f0cb5185e88c81490c2d1e167f082b28cb7188c05d865b21b90dfe1bf925e8eef02040e0878c8ee71b741d091491a7d0cfe19f923c820b186c082475d8eba1da63b4892707651da61f983ff0802347a0d1cd671abe068c678475d9a3a348a3abc063032d1d467ef8c6880f7021403d801c8e8f32ec187473d83321cf232acb6d163a0b0455342b581de195415a473da152206a21fc38b087e319a381c1cd03921bfe04784ee8df70f0453346f983061be211dc5a1234608ea37cc17921891b7e2ff88228bef3ca432185f68db7023490146d98166446a36bc1c9011a3c22367c80b0e8a30ca355c64f18711a9687280d3029a45d2344c0e1227d1a0e16b813d2171196632c87308cef31d458f467585860afc54041039e1e3fec0814669811e) (ReplayFast.packedGroup 6 0x330a05ac7b30e720afc49640ad924a18842104061822604dc05682dd00c2037c42d82dd016a02b60d9852b015906ce089813797fa05f2056c2dd00c20a1409b80ad057e197a056c2dd00c2002c0d984cd098a04dc1c7817d0226053c23485450332271413d8acf0cfe127456983d1077e2b8c17f80ad222a2b9a0d9c52b022605f45fe82dd00c2002c2a2856f0f661ce409b838f20ea1ec4142811308d205f40cc8307057e06cc4f04307871e0b740be8199138a06ce1bc81b2850b0b740308137071e05f4089814f06f60cd42958285060e0234411428582260b740be8c5f00c2002c295837b026e0e3c23485450332429433f865704f727141bc81f71c85044e16e806101be044c13d89ad02fa1a0416e806101be22b413dc28504f60b740308113001605f40cc868113da271419289e0850b0b74030813704f632f4477427ba08205f2089c2dd00c2037c09b828514360afc52582dd00c2002c25180df050a3bdc60387b30e7214b450d8e990242044c0be856506f60cd413d82d1072a29040b8909f0d1e432c188428582260b74030800b0a8a128c09b817d071e17d414284c5099a131c5be82bf043e0cd423a42858bea0dd416e80610a5a002c1428c068beb0b7403081370016128c2fa8ae3035e210c3eb8ac88beb078416e80610016128c42188530f661ce409b838f0a5a41d40b2811302fa15943c7827b866a1c0a089c2dd00c2037c456852d05ba018400584a3026e05f41c782d10656232c5398c0720ea1ecc0b287391d320afc09088ef06f62e2a05ac06101be286a030c06102fa044c73d8bfd135a02d40308e7b10ad02d6417806182fa044c0308bfd0dae02d413d80e1058626e213dc17d02262ff44e280b5816a1b5c1b5852d0716018416e817d0226075c23481990f0614142fa820b04f613143f5478386d614b41c581d708d20b740be81990a0a082c71a87eb1c4a13143ee477997ea23ea05ac6d702fa044c03080e1016915d671a850483ef1fe44018e350e1607da05ac52b06da0e2c2a482dd02fa053c2348199016a15bc262908d0cfe1af413d85750ff102d6295836d071615243d887b31c6a1ce471281fb109a02d236bc17d02262ff487786a99592197e4f088a916ad17d6295838b0a9214142bac1b319c909ee0be814f0e8220143c18bd083ef07e40d9ce3503ae07ec10580b481c30cdc168914521aa085400e80e104f62f9a030c17d036601840d981f71c6a232c282889e83ef05f42a4833705a20e7411a914521aa0c3c10a801d02ca09ec90481f680c3000c0304163899a279a089c17d02261a0473d81631159018619b838305a2451403090d50ad7085400e430783a60724262830682c705f408981630bea447c72441638a5615ac5398575022605f432f838b0bea051c0b145758cbe0e2c0be81130366367419b856b028e15942ba86f320ea376c0b284ef0126072232fc1b31b3a17d42b5890b0a92087c2b787b10f3a1f2c0be83370b1e206c5b1456b82fa15ac0d945f582fa197c089817d0bea15d4340c32b0dad15d62ba858f036515d6262817d0226051c3f3848b0ef215d40d945f582fa044c571884116e22ed48ad838b06d215242b78bcf190e1ec22b5c39d0be9044e73d81131436044c4e282dd02fa066414d852b0226212c002879107be210a002c38b06f215240eb856f225e41d43d987390f52001405a41139cf615ac4d6856b022614ac73d8681103e22a443687b30d5121b61ba820c903f05f4877856b1cf6292a340c7cb1cf629ac2b5c1130a5605f434090ef13c215242b787b11c6a44bc71282c301ae05942b589b88d03044c29583750b971524143c56f050b1ecc106c7391c720a1c35f416382fa0cac168907522c6059406b901d16020d2484f41139cf6044c4d68e7b10ae044e089817d0f2e43bc4fc89e10586207a089c28510c615240be85651152044c42086f3120a2d441c585051c6a201c0fd80d702c61f9c195920082c7023c08380b30c4a186433691dd174d044e454828506ea15240eb84c505ba05f40cc84c709a6058c6188841041a2d5c1c585051c4a0eb40fd804b05860c6c08990090b95083648a8f3104190a163e58862841b13140be8ff303660cdc04981d0804f15240b1837503ae0e2c2828e2503f6012c08980d710062c04385826d0e5e0834013411386ea390c44b8681050a044a431c8a9173121861ef91d88cbf43bc32f485b935a215e4548a588beb08d42fa481b85a2343440d8c149087210c56d4853980e34e44e1485191522402425c8411591210e2638ad6836706cc4778841a1de05f2417ce7b143520b616188bc836706cc45e48298de6380a411c2d11e111e7e45888a91171195e32b89008f0719fc84646a99822296a32fc5650f96302a030c1df00c1187626684c716f906ce16188ca82fb0b740bb817d0366187491b879e8c3b05f416e81770aca187477882ad18fe3af43e586f28c3b0b745f78176836706cc02882dd02ee159422887cb1a7d06ce411805082fb0b740bb808b0f9605f404582dd02ee1f2c0d944838cbe259a0d9c22f0906003c0d991ad130222a47348920836708bc0d99091090614ac2b787b30e7239a400786a88907022c16e81770f96003c16e8177053606cc11792a50c3910860eb856f0f6238d43d983931d46120c47991e90f5218342e6869b094e)) (q (ReplayFast.packedGroup 6 0x2b40b982fd120214a42b882bf0b16244446c8ec9105902b63df8369000a09ec0a481f1068a0d241ba838b015a2e4420e86230842131449240ad8f7e00140f8834506920dd4848852b0716052405690dd0842200c26283ec815b05247ad8369173602b45bd8719011e13ac0e5437586ea1594379862f1bce188c52c4421a1ba188c3fc8cd51c6a0c6c3d2427b80c2159413d86f30c661f3c6f6427b80c21efc210909106d2159429586f308ea122c2638271171a1fe413d44758aca113c37f8dda889f0e2c2b2912f20ea2f3c06b816506362fac27781d0884342441ac8ef7067b0cf42b7441d857e2c6c16180ef24de2a921e6c0b521b90ede1c581d71a72115426387b10ece31948978ea30ca241d420e841f00961734391437b84e21db21bac2bf222e28ba19ec7b31c7243745e88835146d0c96307863b0e1e1f82183c8bd2422280217ec3690f621ef438682bf22b20c6c48a920111b10bd609b8324859b0e345e741238d0e3244762847e800b048c4778123000a035c07782cd0a92197c9568ab10e8a448a166c12306e905fe1c9838f15f1048e091817f1195048e16681230a92001406b838b0aea07ea166c7bf02fe22943df812302fe22a4455417f82460014166854901ae0e2c0fd87451c6a1db40bf880904e50b360d987bf000a03bc01342b982f21a0a0bfc52d02fd048e44f800501de048a0c5d0f50c6a0f32002c00511de001446582fd000a0bd42a482cd0a5a062c2b88307057222a427a42b985860ae411a879e860f0dac29682c3067a0c1c62488c10f4622e219ec2c3119a126c76488be85fb0bd41668005067a235c17e88ec867b14b44898307104223fa183c5490e6e1ce471a88070f66159c71288d30ade129448542f58f7e001445642cd800a227a0c5c52d0f661ce439488fa82e71efc456410f83161222002c0050d5102d631187f904e22492056c4cd015900161668005084202d4087854902e614b418382f5057e192c2af8fdf1f0a112c2128273116e15c42b7844d098a2b3c35285a885eb22a455a41738842048a087c4210f7e043c0b98cc7115228320b9c7bf08420dea087c33d133502d621080b5011e05cc18385290246043c15f8ae709fe1de2087c10f156905ce3df8cc7145d02d621080b5060e113c0b982bf15ce0afc29484ff11f602cc17a8343089a0b0453a4173956a2c942948c490e6e1ce471a88070f66159c7128ceb076e2c62087c79506d615243df8acb0332312408787371c6a201c0b98b24889f272c15f8529138e27042268343a50e0a9c604430786862c2205ac4210f7e14ac22780b5198e1e545188a0d1446151c2268306816b14ac4d08999133626bc22680b513fd113e3df837a860f15c43d987bd0e1a1ce447d8e2703aa31241838a5a88430b345f586ab0c9e2bac00b84250bca3cea1e8c1650eb10ede81e84a511a62e1a166cb7115c60b3415f8b22859b0b344fc8ae3173231241618737155a38d447e85c686f7331c51242cd8f7e29aa0d9c7bf1435009e15f8a2e800b001401389d9158222a45a84027800a018401382cd0e82201491581b286eb1efc52542cd88ea1272162c73704e338d44038231846247a2013c9e1000b0dd40028271004e0b3413940098a5a0e2c2a491f702661cdc39c84ff14fe38d43d9831d1c4a07ec69c82c5009600243aa42cda4562b5a139c0611579009e138802703cb48ac0f241739c4a07ec0b986c683cb22a45c64173894a05ca087c36b0a5a0e2c2a481d7101e15bc3d887b30e7207940f382df021d009e1388061004e22a459b40278332018413984d3098e009c16682bf0a5a15242b88795095a0dac296819916660dec04787370c8d009e01382bf0f29009e0cc8061004e2d2a1bdce3506f50b361b5852d071615240eb87b10f6638d410587391c4a1d8c0fd40278a5a009a139c36b0a5a172a138c9c513da0afc2958549076e38d43d882c30ade34e426989cb09aa365c4da4173900e012c0eb86c90d8e1734138872f02e60b34350427184e209cc39143b79c4a0594161842086f70e2c2a48e2506f607ea0b9c1d70e5e0b2c0b9400586ea15244fc83b7000a2b4456a91f70e721ecc69c883115b20f7c5664005800a0dd45d2852b13f20edc2a491f70e721ecc15f856f1a72134c1e88afd07be2c5a1e8c38b13f214ac1db82bf058647dc39c876f0a921ecc2b887371c6a38940b281990ade134c69c81fb06f60dac8ac831b095a2ed432e83a50d122ab404681071212073a1dbc061168d0dee025844f0f16002638f872b00110dd63df8375076e0f42002c7bf00c21314295800506f6292c2a4856f0f661ce423a8ac1093b47dc55c44759892161c5a88133164d0dee4f080058a5613141bd8549071615bc83a87b30f7a0594386800506ce2f3c18e880908431084091c123139510862e389b8800b131429585490ade1ecc71c873903320184210836b03ce02cc23a80050f2a0b0417a8a70800b0a6c002447586d60a1a210c06113a243744de437b8f7e0f441bd83b7a456284c4548a5486f71efc2628061134a268c1db85731a7211341bd43b78f6638e41db43d180c2283c51b88a913390dee4d384e513410dd63df89ac866b47e4264430786de0e3478884c885ff133447b428580c22752137c26f0cb509ee86e8ad6836720e486e8ab8826f24ac69c4113898e) (ReplayFast.packedGroup 6 0xdbe2b286f30a8e0dbc1e98af707cf0f1c5ab43d38a5a0bac31a866d0c320f442268b09186e49121e8c5470a5a23121b7c5470a5a296422685710f661ef4386836e86eb1e54296834302c61134266800b16750dbe2898a4a86cb11343d5857086b313340058a3a85df001417882ee867b035c6a882a485fb053418d866885df27a417e800505de0f7c1e08beb01ae14a44d689f106b244bc15c879685fb279c4f4844d0a5200141e082fd24de035c4d6928706b10bf600282fd0a1a0cf41acd20d13c10a7e1c8829e867b272c16089b886270cac65143098cf20d72183c0c10c350bf64fc800505e303241c281ed02721f5466b862c853b14ac1c5854903ae0d9c9438571053a1ecc3de87091c721c348c382e122b10bbe611825f2189048e298812284ab08bc12a404b8bc6012a175c6e123790b361178438858f49ec39e428785d622d2142c701231905fe1c5817e84ef303c34042738a560aa2056c281015905de16e817680170b74005422383320bc2028c19900a103060608276801f0664007416387123192092c36b1f29012e1ab8308800f31d406f4005815a232c00280070096023c27582cc809700140b19195015a00143df800718be286c2958ad3159e152422685710f621ecc71a88070e7238e413989c5109a2b9c8d783930fda23cc8f48c2d024a012c5c9416395c602b60568851000a001c0b180ad800e02b427582ef000902b611180ad10a1088e0568005000e058e62f889e815b02b40b188a916f5058e16380ad0a5a00141118549000e22a443687450f6615bc81e832f013e1ba40b1828507260e3c5924285898a14b42a481fb01ae042405991670e6e2e6c1f38b9082c70e5c88e8ede815b0014056808d0672001c62f8285098a058c0e8818713e10a160028223000e317c056907d0dd227f4142836f050d02b6002800718be279c0028223232a01840568005050a001c62f836f13fa0a1e14389e8850b00140038c5f05090bd626287688447218c17a40298442088c01480110b2a1dfa17ac005000e317c4fc42c7800a001c62f87bf10b5001e0038ad7000e0b1c2a482731922200c09b878915b633441ef8790830b061476f42c78f7e286c003c007120a00146178061000e238c915889e800f00146178005000e13141778005000e0b1c262806105ea0ce4046911b24de08b611681d285eb2df4056c4c501590b1e0028007098a018426982c705df023c166cbeb021a0cbc047822d150d0b1e1638b34830b0d240c242c7a456279a003c007000a46540308005000e0e6c1638bff06fd0b1e0308b470147028c4fc42878c462492003c005185e001a124c549102a15ba003c52b000a001c3df832f030e0e54147834706ca0c4c34c828704921524163856f24561ec48378ba6858f1a5c4fe8b390d7909263df8249050f018451d89ad14be420c52c424980c227540f88b3a843f2aec6f3418581de421a003c1850a520cf400287bf00c230bc00341f18a9214a405d8f68830b001461787bf00c214ac0038549030a0dbc14389e8830b018459d40a3a4562e92003ca3b14be298c4d68133022500160038ac9000e0014477402796c20f0c5a74005800e0014051818502923d6c062802703e21eb20c2c0a3000e218410f40a3800a06140a48f5b018a028c013c0271091061600280070f7e018429581850c66211c6eb80a309ca0cf41248a3e8147001c0c2852b0f7e028c17e424f8b721a42124d0dd10021e1c40187890c460b1c2268ead049215240599119148507c604781491eb613ac38c81ca830b001c5ab40ad98ae3fec8358768814715142a48a44800f028c00388ca814702b4003800515a609cc0c280a300c215943198ad70d0e37b40d9c3bd0de50616294836d0a9206cc3b887890ae215bc22684c51086061456741b384e60db48ac8adb06360c7409b8a7b15ae064e0468616830b023c0a4866903960c6c1e840ad800e06ca013c149196e07c47ad83d3017e05ea003c027032614a400380ad122232e41b491590586280418d88bd030e3b24183858b049d02b6003817280e7061c72240078326001400385490716437405687f91c6a07ec06b810b021201dc1484007800a064c01384a30f7e066403090dd057e200c3c482c3030e07c43198a09011a001c51380ef0b8d001e41981851b1a342c0398717000d07c60a484df08b607c47ad81cd03960d1c05f80770eed06162268184858f113429483c31062140421b427b8a8e0b320c9c901004e00140518061004e15943198b3b171a1a1c6f686f70de60afc06a8b088147052426f8cb71eb600ec05f884902f6169a013c0050f7e09ec0a480a3004e298c2a480ac804f028c13d8005004e15140a480ad871643742108803098a0b1a013c7bf115a1efc056802681472e4413d80050f7e1514177819312020ae40a483691eb61c6464f80770c2e072c18d84c501450bbe48080ad800a09ec05683a503e20d2488b8903015909ee13d852b05ea242c15f83591632184417743598a920da422782c3011a2a8a17ac52b04f6066417a837506b20fb4263841d857e2c421f6c54906d2113c16182bf011a2a0a1baca73071615241b4912f20ea2f3c06b82c302ca0c6c1834359867a131c266861116f90cf62a482fd8f4215ba17ac2f5171909ee3df8a6300c21efc77b83590a8a0cf2056c7bf2122))) (q (q (ReplayFast.packedGroup 6 0x55e2b280ad08a104963e186aa8227115423c40b5816a1bd436e871d107602d636e8565016a499c22840db8d0e1c5205ac74f015b15943b9408b8d5603bc5f587c28017001c0288993005a4654005402d800e02b4005808b072e02d417080070aca1bbc2d1802c816b001c0be805112c2022c003805100160b8405a8c4f130226544a18373079902d6005808b072e0b84003802d80a215240168981132a09d417483bf1241022e003817d00a2258405a800b000e01444a885bf1266022c15e8942816b0b84003817d00a209cc2a489511302265441389210b4a0efc71a880704e223cc87a8c2d124a092406d80d90c7218dc34d861f0ad9022e003817700a2002c93a80c9252204844b08113130d00b60288981132a24844a181f11431002e003847d011600b4481800a815b08bc3e0408b805a0144003808b12860b0c6cb89328117002c863802d805a001c045402d800e01440168943057e2542016c157001702b4003805112de001c0288981000e05f402880b512be02d4003805104e6002c17083670f6e04944a0802d0ff104961b382e100a2001c91a92770eda456418e8930816b001c0288273001605f4170822f024a25741b680b5005a0b2449c4125800e0144005822f024a07ec49f8d97058624ba0fdc007045e01440fd862b123d07ee170854924ee0efa092c00b016a0b841b3800700a209cc4a1802d059102d6286800a805b09c4643827a8017001c0be82e1045e014400580b51306263c4a9897112c60afc09b829d128a2624226802d12f502d6003805104e6002c170817f02fa04944b3825512aa251c09b837312d207ec49d80b5090507ee29f800700a2259c1178c3b005a04d44b28141089a0c1c15187ec824b001c0288273001605f4170822f024a25244ac897f057e04dc0b1893d12fa13340168972824b002c170800702fa08bc028812503f6257415f8c37053a24fc648844d130a00b44ba41fb85c2002c092800700a209cc0be8549057e07ec49c8343076e11344ad802d12ad07ee003805104e60b840058125057e058c4a1800b000e05f411782e5005a2882092c00700a20b841178795129a0d9c09b894b24ea0f3449b40ad80a2001c4ca400b85c2001c0bf817d0a9208bc028800b1306263c4a989711246258c45b83bf207a38d4160897b03f624d406b92ae80170b84003854900a2002c4b38947078e246a005c00705c2002c295817d045e01444a6891f059a2064092400b800e14ac0be82e100a2002c4a4895904722472005c0070a5605f4170854900a202b40058919077e09c40b1400b800e014417080ad0a5615241a1837300a2002c37140ad8a921e541778917015a301a0f8c2c503e10b86003926d05c1002e1c4805113021c6c005903e85df1ef438687b306e6251c48b833512a50b9611780510aca4a9427886f30c66209471042e180a224a20a6c1cd03a201dc0a6404d8e9a0132151c7c305450b7e3e1804c84af19f48ae423982c60dec06e400b86d60754005829f0e6e1fe41728e2680170b7c1708256800f002c3088006801317fc9024007800e00241c782ef0016023c5f580d7067904961a184ff186e462447d40ad84e20efa004cb23000a00249068af6801300143ca800b01820bbc003808f015a06641c5812506360c7454185ff046609ac1088b250472002400e82b91621001e002920d000a0f045178007000a0f043518a4a800f00141e0800714d60014119800a800f001400383c1145e00141e08a4b071229bc2a38359000a002c1e080c105de14b412f8c2301660f7c6f782fd1ded0d961b887b3244e1ef21acc2ef0016023c296856f0f661ce47a387e8867b15240fd87450e72417408642338c96157c7cd83550bde19ac2fd915c83ef1fe44018e350e1607ec5fd87e8824f023c5f5810d01ae02cc0fd8ed10fd1002e0028359218e08cc5c2833d0a920bbc11983590a5a00140cc88bb15fe2d3c1c7836b06ca2cd40058127098a131c30e81f7029e390c33f8c4686cb08cc002835905de22ec5a7836b071e152414e855f0c962dec38d87450ede0b040fd9159152e035c18d808d11f2108c1e8433d84660d649358a5084670d6400290c7046508ee90680048467001490682ef000a08ec19e836505ba08cc266812716e10d9611d8b71067a08ec5a38b2306ca0a7219ec23b06b249ac535423b85de001411d800b207a1ecc195909284770d64177852d04762bdc1b78a4b071e192c5ab844d067a1d0a11dc359000a0bbc296837507a61e542af864b1676113494382c101ae2a2c2118355011a0cc4109823a87a70d641ba918b07a6133458c829d089a2e421e9c54905de14b445b856e87a30d5411d437586ea001e0038a3a86eb0d641ba84cd09a63144531901114bd0dd61ac82ef18a22c2c9158a5f2022298c2a2903d11be20fa1b7d26b06b30dbc1ac8b8486df0dbc1ac8bb486df0dbc1ac82ef000a31d42a3852d14d60dd41b2857086eb49dc3d8436f800a48341ac8bb506b20bbc9368b7114d60dd41e88365889a2e621acc0050a1a0d645c3835906ca0bbc2a38a5115fe0f1c5bd4365878200121acc0050a1a0014906800507820bbc296836f06b229bc5ba8b9b169615240bf836486b31e542a3835906ea0f9a1acc7950722151c52583590b8228ea1b7c00507820bbc1b78a6f16ea2c945cd844d0539) (ReplayFast.packedGroup 6 0x2d1c0028527168902b688d926f0166035c5ed8ed11d41018600286c300c21bcc228813713ea2ec456f86fb071a204487a86350159037629c866d0c320d7c44b822b011a07da056c005172a2ea42a586c30a7219b48b78dcf0c3218fc44b8dc116ee07da030c6c300c245a44ea8abd168e02b41e08a3a815b14e40458aed058213fc36c8a8a80c301844e286e12456428c56b40618d8608c403089f1004248ac8518b9e80c3428c1e086e10116152c1b38061106e27b44d689e9139614c434384551922075c3fc87ff0ece1e6420f80ac80c3152c1c6853900c248ac58880dd024e0b043b682df06622a7a030c53903aa297c52c813308aa32443fc88030ece1c2c030908084630e3436186f102ee27e45d58539078229ac9158811174a13a42bf853b1bb614443dc82308493431408640df82d2242c89b80df226908fe0028633051a37b211dc75d05ea204c1d983f71c1908be0028633051a3812115c0050ba1088e0028b82841700145d841fd8cce2a620fdc7d3185906be014853d02d2429c485416982d205f6883802882d305a447140db88aa14c406d416982d21b74873802882ef2dc43708bb482d300a429e90a10052241442e84550d0e14c43ff8799120214f469e8eb511ee13148b64163800a2aa20a8c00515bd051e0028a66826f00145a2412f9f42080c06fc3451f7503663708ba6815b201c616869b21ea18e431b8e3508aa15340eb829f054e0b2c0fe816f094a0f12044c3c31b7901862988687085610b42c486c080972b1c3118b54808b001458f402d800a2e8a014c005121d003e0028bb2801700145b74007868a080a002c029000a01840be802d21de15947788312800b08ac471822b001600140a88fe2800b0364005891102d2001c01480050a8a00b40148901077e09c474388ac801700a400580ad001e14b401480450a8e15bc3d9873921e6222a022c04b0111003e0568045001e2482056c12f005205a42a380df01b214b42b780ad0a5a151c014856f0f661ce4879888281bf03640b48029000e301c01488ef015b0e341b2404b809600a405640d9808a227a056d1c31329011602582230089014613a839d0f2619141ce89bf1ccd0116115888b008a00b4014800503b216344714045805a00a40028045000e22b41c28169073a014429f81fb0572030c439823d0e91014601481371209001e0148005000e34da016c04b044600b40568950805b012c111802d00a22fc444580ad8f7e0142016c0ad01b2012c014802d0f19036606c805101be051c0b183910052001c0028d370096159444f86f305d60d9431a8ceb05820bfc8eb88bc82c700a415141478052001c48840ad80a208ac056888a81b3012c11180d902c504be014823a81b300a4003816880a308ac45688d9028e04bc02881af045e00a444c8469095221f406c8884825f23640a38051025e05a206cc379071e15240eb8029077e082c06c412f913200a40028d37033211a444f881d120203661bc838f0a92075c01483bf1c6a201c13891e911e61b243638c07124a1fac0b780d90c7218dc34d87b30c3e04bc2c9414791b2051c1174163809626520a3c147005200140b1414780a2051c62f816384e6222a0a3c0510f1a0e140fd80c3029200a4295816911de0d0c15c81630b163b3c262827100fe060c3b683a3039d01460a3802900a21e5446a922b112101460b4802902ee001402841778a56092469b414782a2242c0a3825500a230bc11f405182a2242c014805102ee221c09b888084ab00a43ca813711a908fe0a8868b005229cc0b188ee828f0544485804b005206bc4838005026e34e41c288e50f66051c71c8c2f1cae08fc4784249871e00a47f88c5d22c506be014805100962232097c73906e2473c3d4812e82d32454025c04b035e05a2025c0290016012a117c151121505a611589108097012c47140ad805202b40024151805208bc16c8004809700a402880290016222c12a80290492001c16c829d02d20e140a881d90aca302c1d2864d1cce012c74f4169853a00a400382c504aa09d416c890b0a8a00a4480889f077e38d44888b0101ae3a6c0b4429d84aa0a7405682c50052001c12a82d9121615142958029113e23641c4891106ca15bc11982fe853b0b14014800704aa00a445688d9053a2444119858a858b00a412482a3800e23ba13dced9030109260148051049109ce295802907e109261248029000e23d212ac029000a0926445822b8052002a058c5d9062902b605881390e2602b400b8ece81631f548bc834f070a07b43e88e28815b15840a281390e263c0c0584029815a00a441541fb8a7e49720f7c055032d02b601480ad122102d61b882dd20024a1405a40ada32a02b206dc3c301b5055e787907103dd00a60ab86dd0dea3abc0148baa82af07ec11781570dba49920fdc0290d2a46540abc56508a21b940ab41f982f643fc00e41578dba00a47578b68816b47c48e7402983f61bd47a18157005205dc0fd80b5132627e45918b470a5a2eec4d8402983f61bd40ab81fb0dba0e6c87c8b4703f6055c36e8b2317e229ac1c7920d20fa0e6c87c906703f6483436e906315c641f405a89f9068e0cbc87c854506220c3c34c8165045607e45d287450e72161c0908669005108e61a39152845708ac8fb41fb801e055c36e92652382314a0f8c4c52059)) (q (ReplayFast.packedGroup 6 0x3ae075848305f603da24ed06b048d126e24d86e90415126e36a820a867f1b747578bdf0a720c6c7168137028e0bfc19f924289070e740758faf06063d821bfc37f215a040c716832d04410f0654f868715150dfe173837f0dba38b409b922b00590dfe17383738dda38b45a383c117490b9e1bf84830dda1b746738103065a0c6c71689f9050e41a40f280b302420a261b98b4717322b8c31190dd0ffe20043af875305ce0d04144437386e60ddc55e44838b46120c4fc422184423c3c2a1448b992e026a241c39d223a0ed21bfc103065a38b4089828706fd0abe11e80e708f9040e0c28e2d073a3b7c1a38311055e0df411a810288ff2e643118a7888fb0e742f844798bae449a23ace9d0b3d11a63338c76879b2d1c09483cc88c72d3c3708b8688ab18cc0ae887710aa35ca227c34f08a2479a1b4c3690dc232e41d6423f88a208fa117c4510de608ba0e7cea707ae00d40e7431d8a6214d418e43b18c060ec4304419b9b2a34bc0cd8d82835b33e46c381ad1b091136284900a88830cec5a68c8e884f0e84213406f82ba01ba21cca5916ae27a46cc8b8c8853362c2148d08886f0fac1f184f2885732641934429833635aa063c5bb018d10866798cf507ea33da0d4c4b52539068e0d18421033606a46c344219a0a067c67c441f93c20dd45b443f18a163ed21f6c50b0ef50f9e42790a687bb15ec825410f8a7207543b6810f0edd0f4e3fc88031c6a1c2c74d912511f50f1e10583c7122227e485a8a6b15c6315482587451c720f4686e8b98879b2d1c09689ea878f49b448843c5871a10a21e0c6dd24550efe29c8f20828b381c2ab853d0522051430982ce8733132c1cc43638a960d8c867422d820208b21ccc31f025a336a15dc2bb14ad0c9e6158bc1033631120c7c6ed211103ce89e83991ff22fc448581690312063c3e38bf1121605a40c4818f055231b428f80f325223b3c7958326834f36b468481a71ad50c9e2788a8d064e0dc2079c18f0a3e2fc44858169055231b4079909706e313c4163828d0d61038601480e11b2e0dc2070c34f00520c6c16890d501c2478c2c640e180520d3c0708163076f0b0c0a8423f8de608fa1a7c2e103320d3c005831f026e083c005802903320d3c10581511b2e0e8a1d9c15100160e8e15f8044873714d4192417b8bfe09aa09ec5b50b7619c209dc325022622a40a840c7807e0f72056d20d018e0bc4056817b027a0304085810d01d2431409d817903910bde7a08fde82f703042ef82b9011e023403b80c1241a335c06380ad201e0e0409e8081200e0bdc34783ee818f04f40608559018e177c33d83e902f504f690682f1027a0cac056437b8cd63b9c338413d86f6031e060810d0216031c06480e9003a478c001806d08c604f42a0844687230a54086437b8182023c03b808d0bbe3d8c036417b8182177c03680c10bbe02040bd8cd7029a15041c8850d06f6118c03b91e3011a045c36d80030a461104336866b1dc607f41a8830e87230304040817b029a023490681b31a7e08ac117414d89be05321c7c1bb0eed0dee03b808d0481050e1fb814286eb15340b58720800b00148364371800a19021b7c0050ca90d9e002867485530014154428d800a0a321b2c00514d10d660028adc869f00148c04343800a39d219ec00515650cd60028a2a864b00145ca431d800a2e22189c00516b90c1e0028b6485ff00145d442fd800a26a217ac005148d0bbe002896c85d700145a942e5800a2caa170c00513210b7e0028a1685bb001456242d9800a2a82166c00515110b2e0028a768593001450242c5800a2a3a151c00513b90a7e00289f6853b00145554273800a2a9a138c005160909b60028b1484ab0014579424d800a2e5a118c005164107de0028ae080df0cec30285f31ac10066008801900de09320f8c6e113f9079637890850ddd06862aa8583034216020c0cd1b089248ca099c0a70202489207cc38d0dc232d205bc12b1aca04ac29984cb08aa15340eb80f9016e329a093c6b50d6e1682089c00513e903c622184b481bb14f466f40ad80c2002a052c54b03aa14e43708505115238d440391e911e630b487a869d094e1d9c052832480c30014030808913ea2ec40028ba9015a049c0028ba9015a2e54002838b18922adc15f873704da2c7c5808e3517ed02b60028bb1000a2ecc2a584510de602b45338005057e19da056c005071a2d1440890f50c6a0372044c08900c202b44f88bab1fd22c6428b8b90815b155405680f1046215547f490bd0fb613140f8851702262e32078cb471fd2036e15f8aec815b27544fc85550dce42f43ed9059098a27a44f680db13cd0226030808913e200842f6408980c2022405690a303ca1b742c184c502260362056d16911522cea044c06113f20afc04589ca80c301840568baf175600145d485550dce1f6c82c8b910c662e7c3e784af01122dfa056c00500c202b456f8bb301e22ec2093cc5114cd03c61d081810c963e6c07840ad824e018409980ad24d60f0457340ad83ee02b47f490c715c508c63ed8ba50d0e48ac81686dd21c102b658580ad0a4e29aa056c5550fb602b40f8cb23162242f434381f0815b15543ed80ad0dba160c26281130a4e2e92056c5550fb648ac05682c1153d07de5378bb5071602b455782c101162c92099c9f90a4e27f2093c0611696) (q (ReplayFast.packedGroup 6 0x50e1c181aa804b00940a1417b812205ea210c1991699051609c814488330ea403044178a7212221f9c1271ee90d9e3708b9a86c30c8c54e419f8a9e14e40d2819f14fd0cf61f9822285970d9c19e82c105950b4e26b822284b30634169404184b2170c6648041021600a2020c5c300823a2c2a98585081215f212cd043000601044868417090e0d8412c85c319923a2c20483b4882f3a2c204836104b2170c66484930769101e3968a8c87a7112433743d18bae0f2607883ee878723bc18f88e28107020c03c801c80ab015424543b583a62a3415443b183960a8a1c7c38f13c50ebe1d8823b8476106411142fd85fa2da21c7c12b16c50bde0358b98823f0bdc08f437f80c22dc21b9c0771db90da622f849e855f088c3dd82ae83c714dc23381e28683004400a8fd3032d0cfe2dd8ec286432e9c3438b4a85fb132c5b042fb994204a439942b3922a1b84477406980d2088a14fc3c30445081e10391b6808f0e34633876d100e0c7c2a78ca9185a1d640b28699008e242a111c223159e0cfc52882fb170e0bf45a78b7b071a0acc1b4422385f62e1c19f8a5105fa2d3c14f822315fe0d04367422385f62e1c17e8b4f053e23dc19f8a51044642d44f3837304ea398c1a2838105d20c821b9c80b0e8a3a221a4c39d1cf90d065bd88f7044642d44f3853905f62e1c17e8b4f053e1ce471c871b079210d4922433fa4da23da190c76d10122cd217ec8f7072a088c5c286ed01462bfc73b922113ce2b3c28b8b7a85f7088c7cc8b8485cf1b8446742b38dc20c6c86e82bf0ff2480457f42af88420abc6ba84031aed0abe1fe83f71af50a8e0d182a8853f0ea4361846285131ab4271818707cd0a1e85a81ae85030e341b4427387b24a5c1eb425381e6002a102c0ad0051036e8fb8e650d8102de29e87fd1c52467c02982048113022436e828d21ce2d1c1468089016e25841298273108d02de0cc815d167a27540958b47051a022435c86dd0b062cec05b88671fd645a4423851517e21ca40688d30816f2cf409580b71ad61f3c2708b351d1e2c1a044cb47051a0224129909b13aa0a345a380890dda2cf414089608113238c9368847168e219c04489d511c60a3485a8abd01b60a345a38219169642d455e838b1676105c2678368850305746b84253851a2d1c128c6ed24c9075637690588113238c423838b167a0a34044896123723f0439b831b03aa0a047f49201169502260f0853106da02242a884e3089a42f45a58b3b0a9e31341e98737235e079c23891891b85075659e8531108e0db414681d520fe219c5a38fe922d22d2c93b92350e6e1db43c087f916760f048d781e7236e3aec44b843304a609442388473016625842038c23166907565a3884715da0e2459e828d050e0a240ea88668513155c84c839f200638f44b080e503123f04309824901062d320eacaed03aa14c41b68f99169613fc3678c370a9e46bc0f38897167611ac2168e52850f211c139828c85032bb442382bf157909ce7cc9168845b2d1c3438ba4843f153c3ac419f833e1d620fdc2a305d622a416e418f86da0ddc16e4103874a194c3c240eb815e1232073c077071d028e1cb80e701461b7404f83b5060a040a051c0eb0b22028a0c2c5991955040e1a490cc8147061410f8e2d01ce03ac83f8699014607ec1968373215a0882051c0eb20fe039c34c80a30ff2201c0c78bb5185a29aa051c0eb043e14e4051818520fe040c5d58bb514d60e4c9218993181a0f445714103820603aa10fc22d01d627e40c7c21f1c8d028e075822d030a0e5c83f80e70d3238b478d81fb065a063c05141fb9c8e2ed453581fb174908b6075906901664214090839717c20c6c2df828709fa38b4144418581d641fc71681851475087e19680eb1c5a0e5c0c7c5c904410616073869904e638b40758397030a0c1410f8b4b194a035c1588349031e2d1a10fc273045a0a040758e2d0dd63fa4317821e84e7039c0c2830501d60e5c34c8e2d0dba0ed41a482b3056218d406b829f04e63fa45a3429f8a9e0e4c84a86ca84e738b45a5422d9c5a08b413a8abc845b039c0c28305055d06160758e2d1c8e2d1a07bc4ed1846023c116810a81d709cc17380eb24ca03dc85681130a7205441a082e081ef38b409b40eb864a09cc36e80eb030a03dc0ce8113001e47fc0a340eb84e6039c1cb80eb24160a7a07bc7f9100e1b740c280e70d320e5c07b8349053e003c6168146853f38641868f6081ef1fe44038273030a039c34c8e2d072e0ebc14780eb01ee0a7c61682fc84e7082c073839717c20c14355419da1ba05420c2c185013e06740c280e7215a0e5c73b926505f638b413982e1067e044a139c30504e63fec24e418581ce1b340c283051871061607386cd03090bee1968397075e0d246a942e7872e0c6c1d783491aa60b9c63a8147072e0c6c1d78349013e3e3c073869902a20bec36690e285f71b740078c2d101638e486e832485cf38b409b82e10642058a157c3972199039e07382e682071bb43f240e786fe3efc081832f065a03bc084810b1b3e039c21d82ae85cf0b9c0f08103065e0b840758e2d093604dc17386fd0e6e38d40a3800f23d223cc0b280d7055e11f4081831b05ce14e4716813705f605441a0d23d06822adc19242fb84ea0df48f182f980060be207bc2a90a72200c3858ca1026d) (ReplayFast.packedGroup 6 0x407418a874d048a043408580a7041e11720f8c1f113c109660a7825900b241e212cc329032a04f429d819f0af23abc716810b0892115c0bb860904ab37046f083f51b9d065609e853b033e039c0ca82319b8636dc1fb8cc11a09065609e853b033e053c15482d3032a2e320cfd045197e04320cac13d227a14ec0a782a905a6297c2c186dd1c5a004c28380e700fe27b41c5836b1152067c56b8ba705c6083c0c6c5b707421fea0aac101080d053e09e853b09c60cac33d8187039e053c0e8808d0bbe160c07187f50fee039a0a7c13d0a76138c0c3832b039e07445e3805921f6083c62c80e782da039a09ec02902aa1b1482086f30cf6082c28583e907d604f4337866d0c9216c4071856b0c0d04f610581550d8a410437981870026141c09e8f370a8104f635384b70c8604f42a0814f0d190556105850b0a0e436c00980170e9a06341c486f302a906364d984c10bd50556009854115363abc22880170416004c12c8049153619bc22483eb00da32240fd4017802e004c71683890de5005e1948eaf1536113a009c53d041614f429f82311c5a09540be828509ee0b4482183bd04c20554194850f00260c0435786a7060a005c35582ca802f08741f9401384aa14fc29e82311c5a05f427b831b0a0e14242618195031a327c009801710c9098637984511c2108f61a7823c84ab14f471683bd0a7a38b40be853f069e114411ec28509ee20a2118c53d00510556189829f05d5005e1de84510de60a1427b8e030652386c019826106ee34b41b7844907ee11d470840139c5a0ef422886f3046209dc0098017017e038c0aa837707be3ccc142809b0652380a118c2771c5a0d3a106c2cb04aa0b7415e82c483ef38b4669821d063a04861b691870d7e19fc30c84610de61d92082c39d01de1aac327913f047a3e1450140a580520ea40f0807100da028414d8d9702a20b0c16480a505b10286089838900e20bbc03680a102a2044c15f826d014a0cd2036c02907120bbc1b2811300da082c15f82c3020a08c46cb829c820b0dac282820b041a1dbc1d6831b058609c46cb9201059101b601481130a720e24177807106d607dc16f87370eda1fe48d78bdb0e62390c35f812101660c6c33f806d051643041a283592186445c1658083042a041216fc38903ee0b7c2ac80291c6a201c47990f501ae1daa138c8a9057e09c2106c539041901c6177811307120d943798325005202b41a7905b00e20d7a1c4c27900521dcc056813a85db0bb475d427984f20e2436e83a504150e2613c80290e0a431c1548e7b022607ec1a78379028e0a665ee82fe84f30d3c17082ef022609e414c80050a7204dc3b98f20853314e417a83bd05310bbe936802885330bbc12a82e517760c1a13cc279076509ee1d1815084f3002c0228773022614e41c4838107420d7c6f7861901660a6410e827904f50f46020823a874b0e948a442ad80be0f420afc275073a0ab40af445988b225ba1fccd411a920fe46a3416982d2242a239d22106fa0d4454c446f8f862ef21fdcdc507fa36d21dbc5531e823eb2126ce5104990dde083802885cf024c000424d8f860c520ebc42f19dd07064808623119506ee480889f120a420c46541b385be0afc19a416f86f20ddc4e240a183ee22a4126407f85a62d82000c32f00010186901887a8003028403081c703663f3c0e081c700020edc03f40a1876e00040d981c7038211342068fbd00ff0cac3198a5f08de293a000c07f000201860d985530fb632fa000c00100c201fc3044001814201fc0d981bb038e01641f78595000202041fd822680033cb4000890b02da120a050c1c1036601fc0e380a100c2182407381c1036601fc0e380a102db05b41fa83f91b8505b66db83ff1b69039e6e88db9067a3712050c03504e50186030807f036606ec0e381c11d6a14247d280a111de01dc23585de814306cc0e385830dce1b740e081bb1d6a14247d2806101ce0c6c4278699014211cc44a40a18b061b9c36e85531d6a14242ef80e3021202cc4f08bdb0e6e31345ba406181ce06cc0dd81c703820c6c1c585531d6a142429285831f4a1b743738061109e1a6405085df01c60db41d681090eda02cc6268def13f9028623988a10a9e0db41e240618366071c2c186e701ce06ec18d80610142242a030c3fb00c1028648a854d06da1b840b7407f81ce06cc0dd81c703820c6c04783df121611f482c84710dba11347d2807f014205b4477416f85ce47843b686351c6a441474d416d922a0e2c2a681d706da0b9c3ac83c523c21dbc44f881d02da05bc253869d0d361ce471c853906be32043ad86730b5618343be44839ba212946c4447d811e2442239c8ef0cb22452238c6e720b111ae7a080e30fe90fee03b808f1d6a113446885df01c615a2073c1b3035e070429e8e29068e1ff40e380bf089a039a1dbd099036700a40b1832f076e06cc1978eaf227a0cac0dd81c70636002c0a3800f07f6044c66b8ffa87f7114432c8ebb047e1a643b7845b07f5119e64f8f5a876f0cac197800b0832335c1db43fb909e105a111c3fb04450ff61fe822287f30fe411143f787ee088a1fac3f504451006200822288c713441114405880a088a201c40304450ffe1ff822287cf138c1f3443b8cca217a00cc385003110d613a84d884af3b6412b41ab87ea3f520bec27702f9))))) (q (q (q (ReplayFast.packedGroup 6 0x5e1d486c300521bcc5e58451071a005c10680ad00e20d3c0fb8e4b2519005e22886f3005217fc1948061002e08f41a78cad18e20b548d140df87520d3c15483a90d86114401486f3179601141b6838d01da396406f40ed85820bbc164843f0599037e2fe839b0752114409040118f7600447c94087806a03ca040c2ef028d00f6135803d221901f62dd8ec080e701b478d808100da01cc04384e306622f1c03e810500c244f40d785831d6a037c0a780ed02c2006c8a280ff0fea215421d8ddc820b0a2403640ed80da061c27180810662073c0b640df80da138c75a814f0c65020603680810026429a040c06d09c601840c3808103a22f1c0d79270810301b427181870002072c753808107cd018603684e30ab2061c3ed83e70506067c03080010103333411d40618ab201b42718187214e0f9c35680df032a0a0c1b985af0fb6160c0e88bc70102058400d811700c1037e1f680a321b61c42030c19f0b5e1d1c1a28351072a1c4403080d303fa039a030c061044101d633380e680db01d401483bd00da1bcc5e5820a80db01b403a80df024a00a40468077077a061c3a38351020a03b48614105824a061c0a685df0cf6036a076c06d00ea00a41de80ad011a082c37980df010201dc0808c030fe603b405581f901a503b60c3806d024a0c5403a80df005201dc046874706a6000c1de84bf1ca206545e380db029203b206fc1250052023403b855906ae0b4416b85df084a038c8618c9f0416436c3a680ec80eb01b40928187072a037c014406d805201b4906832f020a137c0c39041051e072403a810c80db00a40568105077a137c11f83bd08a205f403681fa820b04140c381d1065e0cc401480ad0016082c5e582ca820b061c082901103a20cbc3794105820a0742058c609066216dc05840db824a00a406d822e81bf01dc04680a301be0a3a082c32f00521bdc01686f2816304140588600824b0cc400041058b6e182a06dc08d0455015e4888057115a0e4c014825105521bb454d89010a6e078447192430252242c83d890510aa18cc0ae80db08c235f430c842f0cda19c46bc85b50c85015e01489110dda2a6c1bc89010a6e07842ab8fdb0a2a44f484c809f02ca146c465890b05520c6c05d88e3117a06ec094805703d2118c03481b10e7503ce01d810c81db0e2411584510de6011464d8d5a81bf0d1c3a340d585ae1d1a05fc39306e9022e27682a8805b465443580d5005a192c2af918b0742022c05f81d90706037c076813881bf192c2af91a10bfe1a7c09280df0556108a05fc0d50742452436e813a811746541c4864b01e619ac2d983a10abe46848a486dd01aa00b48c581d907061a7c1ab87c906360354016808b232a063c8c580bf04ee04141708299036503ce06a802d0c96157c8ca861900860e241c180ed9f8e041430a80df84fe3c7c7c1408ba32a002a016c0d5231603b43a7802d01160eca016c0ed0e9e462c05f828d0c6613c406f82e1005a0bd4189830705ca05ac0968d9303ea3602016c02d028e0bfc1cc813681db46541c440eb87a6042a06fc2c705c10356056918b09e203541d09195071208cc7cd914909ba032481b8c93068503561d483890192462c17884f104663e6c81b828519260c92002c0d5000902fe9358028800f03ac07682870aae14f406f81450ffa38a406280bf1f16001a076c0eb01da00a2075c2ef0b9e03ac07980c91cf604bc1658252825f031412d40f3805217a4079828081d70a443fe873f077204bc08a853d055203cc77280eb0922054c19d842110aa36ba148c3b900510a0673d8596825f14f42ab812e84330cec16e40eba0ca0d341a285570a7a0b3c3fe81db19ba03ac3d7414b8202112433582f6827319ac105411f866e106205cc3f71a11014e16890c707020e842aa834b021a04247e3915700a6087410d820f084e3b64770814b0526407c232902a809f2eac027909b16d1013e027853d190a2b6c08f879b06460a6c5518cb30171047e10c853d190a2b6c5d782811721013e4c68bab009e04e417180bf0522177c76e404f8a7a38a41a387fd017e013c08085df011e01dc87681bd023d013e29e8c85009e042c02f844908f20fba171c139021a308c08480530bbe070c235421984322eaa16ac6a705a90afe11182bf1a020fd468342bf88060afa16ec2e305ba0fdc1fa8d1885c737f468b83fd1c010b6667f82d91b4d0b7e6d38da5086234d216ecd15080637fa16cc3f71b490b1619380f0857f36e41fb83fa853714f409f407389c601ca139c22d1ad90986204903304e60fba111c3fb1a0504f670f84031c35004e09e814f04b20a6c29d80130af23abc111809780b200cc04b4223844609b4130422387520aca009c13d0a7640dc009421584463702009c13d029e09640738013042a160c14ec5b71f4d085604e87f5042a3d9a009c509027a14ec12c829b0752160c009814f0552039c283829d0346130c12e86ad08d21bc214ec13d0a76004c0a780e7053a0ca4024429d85522a3401e8eb08537096409e814f055214ec14d8e2d053a15e47458db705a623a214eceaf1c5a0a6c12c813d0a760acc130429b9c5a2d5c09e853b04b20a7c474428b955e1b8454842239bb6088c687427186ce2d5a136cdcf07ee343a130cdc11b9e3a7465f8de10806343a12cc195029e004c25b84b904b2) (ReplayFast.packedGroup 6 0x199c0068075014a000c03e8113037a06fc3e18f2504d637c42598447021622f2006c075001a0aa404b807d038e093204bc20500ea0034154807d012e044c1178667038a0724091832b0c6507163e181c504d6062e6f888bc8247044c0e4832b00fa199c3e1915101e232341e040f1847a36f204bc075001a0aa403e87c306e60fbc2cd85e11f460e42006c097040a032c36e8075014a199c0708235022e186402184c5000612dc25a841b084a0fac07883e91c560424085820d0166020c006813b21a20d7433f81230c4a14d435d88010f0e10f414f89ec824718944f4400d8216042401780b30c3214840698a03001a062c423823d0245062e59d81751719003629a8237053e297c11e8847064242dc1b6838b0ff230dc006880703162ba211ecdcb07ea3772091cb51164e04b409142378a6a10f43c38801114e1afa11ac00300ea02940cc809709e618640218233062e01642cd80c1046a111c14a8108846b117c17942338c32010c08580e9088e088422f82490b35025e11782050cce0afc0cc8096845f1dd403a420594ca18bc10289108443017c1e44205840a01d405286190006010c378822102160c5c25887610fb1081642c80750242029430c8003019241cc48880a3040a04ec02183e50442042c225831700e6083411b81170552083c0ae822f079a35a41fa8d62845f0574115c22d079a35f2110c0e90791083602c831700e6026c0788fb880eb01d4106821f8bae2162106ce8b01cd01d67458074841701c41514205810e3b320fecd4307ea352a097cf9d0556042a063c0f30089026601a8059081a0262039c3df00e50106020826a80fb041406181fd025e01f4063810507be039a03ec20500fa04145e3407d825e01f4082800105ce09a40734205825e08141ef8e8e840b0414061823b03fb199c2d88a6507be1802040c0ff010107ee5af829f17310016130800480a7014c002404f809e00120fcc29b0009022e045800483ef11c400241d583aa00120fac3b7000907ce2f48004808f011c00240b7816e001207bc0f7000907b686c800483d3173c00241cf8b5e00120e6c3f10009072e226800483771c4400240dd81ba00120d9cf99000906860d0800483631d2c00241af8a3600120cecd3d0009065639280048327440c002418f8b5a00120c0c52f000905f67f5800482db415c00241638fca00120afd09b000905667f4800482a7339c0024151892e00120a7d08500090536723800482931f7c0024147a0ca00120a2d07b0009050685e8004827742d400241398fea001209bc7fd000904d67c88004825f3c6c00241298d260012092c551000904862bb8004822f136c002411389d20012088c4e70009041627180048207138400240ff8aa60012079c53b000903b6276800481c31b9c00240df8aaa001206dc5570009032e376800481931bac00240c38b06001205ec581000902b62be8004814b15e400240a18a7a0012040c08f010201cc7ce4081800a023c3ed819f01cd01c60e681cb011a0002036cebf0611019634b808880bb10841d34017800a0e1429e8e29002e01940028111000a42d40d7838503b200540a0800302bd011675a8004805b3c5c0024029a1ce001200cd0ed0009005e00283850a7a38a40c08005002e032c39f4017800a42d40d78017067600141c2853d03e6030c13a839d216a06bc1588e3f061e0b5c02f8158802f00141c2827503b242148348397215a030c0658bbf003248c43f18e3f088a005c2ed831905ae3dc200cc38504ea3e3c0ec82f8802f001485a81af0a7a07642a8883d0006148a002c0050415003e370836d043d002e5e18ff50ce100160028e2d001e001401480a3008a002c0a883950dba39dc08985170649003e002802901460114005800f022604dc192826f02a1003e00280290146011400585bf02c60af40a8400b801622ec014800b005a49d41c4400b801638b4002400b800a002c36e8c188017081417780050016051c08980290146011463085390552003c09b8ca10e6e38d440388f321ea18d444e400b86fa0e54014820517c203242df927503da043400c82a91ec60f7c1b840058016005c0078005005200b41d4802907120ae40a4837308cd00161d4834f06da017400282a905320202002c32500ba0ea400b800f069e0db41778005075a1dbc71c8029005a01b429f855b03b21acc22d8523084a0fac7408135033901b61d4834f00ba0db400b800f05de00141d6876f0e7200a4089835f17b61864059810d06f62ddc035832480bb017436e8017001e3c5413d86dd002e003c3258017001e434c336405d8752005c0078279002e003c36e86d50052193433785d50cda16c48848507017a01b41258f7f026a0174662406d82a209f41618103046a058a00bc3a90d861bcc22880170cde19c431a861900da0d3c1b6838d075a13e48f0406d87521b0c014806d04ee0284038823e80db01b41d486c3005211441778113014a1062050c02904ee01dc06d82b9193e4462038c029021a042c15c80e9193d005e177814700e2005c1d486c308a200a405680e101be028420c40df863600a413b822b032608fa056c54f07521b0c1b684510de60e341d691e10ede18d471c866d0c320e6c35f4071802e0ea4361836d08a20e34014834f075a1db471a808111e6035c5084017802e037c036c3df00d9)) (q (ReplayFast.packedGroup 6 0x6640b381c703510336065866e805f00bc039812f0f7605a4066402f805e01cc0a582bf00b202c2017c07300c205a403080cd07de1eec2ca8f55047604cc01781f4837f0e4c42a8c81113d06f60708f14836b10cc0eb416782ce0afc3dd82ab057e03fc066890100d601f433081cd0895069605080cb03d9067e1bc8bd6833734842018e14809f013c4854075873e01d4101418b807600fc09b405780ae245202ac049206e0152090c055082a0124822810c80ab015425c8049024213cc045822280ab04840de8f2f005e0ee40de84b900a90486754812082e301242794121809212e41e784b90f86062a088c8bd00d30c8c477405780ae227a024c171022604440348113022205c404e81211a02012468383f504450126088804880d301a44454121822205c408982a900d2044c0888171013a2f040b88481091e058c0908003036a066c088816302e22404089809d033e003405c81a5086633b20dac0f303b23d6c43485230076472a0cdc03b03350696089811102e20274681419f82e224420cdc48101e63eac291406980d222f20b8c113022e04440b1807d025e05c40bcc10b021201646cf41718892055e3358004829f18a454940b19e82066c0b8408b829e055c045810501da06a407681a4811703b40458609016202340c18179021a042c01c87cc8117044c076819f0115069e08980ed033d022e0ab808b020a03b40d381a9837a09320d3c10501da043408587c300be344413583ef0bc20c5437c8a6508fe02e20abc0ed038e042c19781a70656112407f800500b6055a0d3c0ed038e041409781a5821603ac224819b80fa19aa0abc10506fd022e07681050226022c1fa812f0f860dcc7a083ef0cd616742ca8b99056a10bc14f8df906b6388a045c0ed0226041403e808b053e055c03b8ba502e33e747a0866e82af03b403e8105021604bc02f83ef07a62992045c0ed00fa04140ab810b025e022a0abc0ed00fa04140a78317036a29920a7c0ed020a04ba045c3d31731016e05080bc809701644498f40804b10440768111009600940ae80a10276055a012c05b009603b404582a90336040c088814f05524004012405b81da022c154819b020604440d2804b02160434076808b0552066c081811102ba00dc02d804f0276001c248822d057605ac67d404b821a022c025819b011605c407682a9020604440d2c14f079a33c2012c3cd0c6608ac11680251af105c60d2810d0116069c025c0ed0222057409d8103009e07840f582a903360f1c0b8804a834f03b404582a9033604440d3810301da0aa40a781110c6608ac01284091af1053e0f0804f029e04ec1e3804a834f2d1c1e6812d027649e20d2c08b022208b2045c4090116066c07681a7035200940d2814d00ba36920d2c10d034a0cea0d4c10d034a0cec02e8da6834f1b7c085408b821a022c0d2c0cb24364814338408b834a022c08886331a16211c67f831f0111069608580ed037d066e0d3819b01da04440ae8411021600a406584490cd617fc19d81a4834f022c208810d0352066c20881a70196053c90d8671021611cc05380d2834f1044076810b034e06fe36f833a8353104408180ed2392325c21441a580ba36b20cdc1110c6608b46f140b98336069405c8d26834b066c1fb8dc683373a2c6dd41678552052e089810507a9048e0908162823336d46d383ab03f503a65ba8c3f1495039e422833a80c303fc0308151033d00860108b6880ff16543f8406181ce087c073812f00fe0184154407f818619940228f8501ae03bc0b380a1018e032c36e814104620b4c52f89ed174e153c03f817f034a0bb2060c00f135902ae0338c4b0806066a043c05d04310016043810b0212016401780ab1f3e0012055c08702160164090844b021202ac017801d1fbe03a406980c10552041404681bd07de23442ca82268183042c02c812108960424055802f003a066404d80c1041e084c08c84b905b642aa08cc3ef09e61ed43a840c18216042401780590332026c090844b01560074728811503320302074c08702160164090844b021202ac017801d1ca204640e18f65022a030613182450629021e07480a50006021c5ac8446812f10ac15440878182025c07180e9014a01f4001851d097a0ab41108595010e00541ec811901a6052c0864119824202940f292b11c51021e07480e3003a00e4043807d05ed030607480a50006030428c851d023212140d440c1a066029403e80030182040417b40c181c603a40868037003a0774223409781c603a4052800323c6030400e8f4501d2030404b80e3003a478c0528003024604c611083e9088e117c279412380fa048c0608199020a044c0e483d7055e04c41328608826304ec5cc87c313f22e94098829f037e36d42018d00837f347c7098c631be9048e080877505ed030600a8562812f03a48f180e3014a000c00e811d088d01f6006820480eb0e7c0c483ba801b01f430c8043001a01d405280031e4a12e403180971d9a413400a84470f8d025e03a80a5001a018c8cc859b00fa12e42798f250006025c060834104663cbc00e811506d2083c127409780ea0294006807d0cc6199c8cc85e50b3648c404b839f031245fc0198c8d042222f204bc4b909e646642f2859b00c63c9464b87571dfe3ae408e9251093e32346a7824f041e22ca03ec6190086) (ReplayFast.packedGroup 6 0x19c433785b90c32010c01e80c300b23d042ee8145024e18cc12c804a801b00fc338866f007a030c00680591e82051419f80f0801b0034038803d007e013c337400d8186394401f803d0cde01e40de80291e8212c40a285dd0c9e19c403984c500e20084000806700ca40ac868816f03e22f5c0064065908e01948b48bed01b101ce01f803d0186131403880210002019c04f816309e606940f682a9197e14940398afb04d20ccc078806505f60222039c0c300e200f4046803e809f11240bc403f82c601c4154803d01860084000806709e6049402d84c513f2067c5d2403d8822030a010c0c30822004403884b901b50046008802119820952010c0110042009c0a28cbe804f03dc0304021802201cc24a8011802a004468785e707fa100c705803d004100460138d2f002209b469040279b9e009c00883f71b81009e1fb8015007a066c010c2a9206602aa00ac215002200540108e1d080234ba010c40507fe34a200ac215002204f469640119d3a0514008400ba35632ba000c6dd02c6009c0008107005e0c6c36e809f08b2008401f828b06462d845ba804f149601d40728015010a0924005810c809f027c05f802913c100fe90d80910bfe16f4337804f052a3be2013c31b00020aa436e809f02ee2e9406f805b13f22eac9358a6b07ba05ac2a6841f06f20e1c2ae820680031b74000894f0636027c0bb400186361b7404f812500b6253c22c80c702061314000803f05160c8c4f08b61004e14cc0958c1b0e761e6423b847b0a0619fc35c846103c602ec5648c03029e190a01fc00106361b7404f812500b6253c22c80c70206131401f89e116c2009c299812b18361cec3cc847708f6140c42386b903c6083c05d8ac8807f0c6c36e809f129e1164063810301d6004c0f64035806a00fc64b81a281ef00f43f740ed805e03840d040db82c6041a011c0c7004600644d640238326292c004892900c200bc01180db1f82297c0798a6f0e621dbc0e5841681b7064c52580091252018418d8323141202442ff83d102f50176121805d08a901d606d8074816f008405b40e996c22784653873716d238d4074409b879a264a04cc6f102ee091a049c03d02e1022e04c840d006a01c404d4081805a0284053926306fa1172000c08101da0004049890080031b74000808124923c8c06140018dba00a4040808f0326040c36e81630116000405182a881db020404784110325028e4f48b8d1736296405f8b90811f0204047814d065a0202047c08100021b744808193011b05e4224845681174654040cb99036609c203bc3d5047501c601e808100e208ec099904280e300f403b80f70c7a01c203bc187007a03dc1958077007a01849028c2280ef00f407b8001001201dc06f81cf023e2dc203bc03d000200240dd403d81da044c03b80091d3a00f4046407781da00f4089810507aa0afa01ec03d00e60024040808f00ee04147a0800480e700f4040808f0116071c0d381630002002408c8dce80030cbc04f807300020452046c21f057d0006197800101da028c0398009013e0324090808d08de10ec00241218282000407680090c1204847ab81c90146464c61a4141813e00040768009038606e408581411eae3fb400241418002070c08580ed00e60aac23740a3814600f60048910800300f404080730002027c08ac0c902d2015a01ec03d01fe0cbc1478e2d185e074c0e88c27069a00fc08a8183003a085c0b0403d847601cc0048141081606740d8814b065e06140e981d1061a0ebc9068e2d0079052e19780f702a6015a0a0c5d700122162000c339000104ce0798113008903de07b8060816f2ebc53189f116d20e4c7e04031816e00c40db8f670f4d043e1698904802f280c00b410789e60182075c31f22d1031e36e80c2816b034c8728e92816312e42794093819603aa020c229004a010203fc0090551018e69a8dab1b4e06ac6d2404f87a6041a017c14101c2192c393400d96c2107456b400980120032011c38b13ad003600680731216018c006807303aa242c61180b301ee0c6c0768141009e298c0178b9f13e20084299820116d10026006802301ee00bc195800880c703b404091c88013003461180ed01020024020d043047500be00680ed018d008e011800d0bfe03b4049823b06620102011c8bd00460db401786e1120214d40b980631c721afc30c86bd0cfe01cc0b4873924fe0034076889f0582079c46c80b3073a09d480c82e910aa3f5c4718e4d0169018e370838d0a960db440587450ede1b1c36488f323d20eb445e8699054e05947eb8c8b11b100ce216810e805f00340fb8914804700340ea88ee801b02c4061800d00e600bc0118001062e16742ca85dd08f201f42fb402f81860aac14e8138804701cc058823b018e0f52006c14d1d1600cc03980b100c205a40178061004608ec18b859d0b2a1774006872907f207f41ff833d1a8900362fb800d0cdd008e0c087c300c23e743dd82ab00c6008c15982148047018414e8023054a2362031c0610566085403e80b91202324c20081b4806701cc058806100fe018c0998033228d04ce030805921f5018e11d81d100c61eea03fc073016204cc0a581d100fe404a0a5c061013104ce03081d3006a451a058c073005e02c402c810d02d206640b340b1805e01cc3dd813301620432099c07302d2))) (q (q (ReplayFast.packedGroup 6 0x22b40e0801b0206242c0b58010803701f405c4019a062003200ac103192d0046000889f102e2412006c015003200040068009000e030c7bb807d07c60f7c8d280108033000400482a9001a001c3278015019a030c00c8f7700fa0f8c1ef801123da128404a821b03de0cec78540198032000400482a901fe001c3278015019a1ca40a88d3b021e0f7c48582fd09962a7c1618ad6802b00040038159002a057c02b40158002001c32780ff0012030c333801b003203448c8827502720054000800902a209741da401b80120aa401280190012003407f80c30cce0aa436e815108723d2c03540159baa0cea008c0070c9e03fc004866b04760aa40a880351d19003673d8007801a05f400080110566000400886dd001a001c061801b00ad00460068007002a00440104015801a00a42e28014805301fc012800d0022001c00088ef113e24544e98fc10e620d7c07c89050ede03cc0c7890b1202152c01940258002044200ac00100921314006807f000e22f400a800111de227c5ec8904802b000403440118002002401780e12482027400a80110976024a00dc02f02a61ab4049400d801a006c325815f0043000402b401f80020174037401b804a0124006801f003600a412080210002192c332840f1e460acc0084029801210da012c00d0036030c332874d00433234013400d8002002400d80ff004200941ef8045025204e4050919d24a2056c0064027800222f2012c001117a006c012874d1919009620780208047000445640218042007c47540218036008415f8049206d008600d80ff047600840a883d6804300048ce8138803f006c07f83e10bae0fa4049815100ed006e0008009013a10440008009013a12541f191a50186466c09c80011202198c035400d8eae0ec2002c0011c8200ec0c840018036000436e80048003006c00080058042030c013810a800300fc07f801b004a142c86d80a1003e00040178071055204a412f926d0196029401180050476024400680e90166042406b84490cd6186401488f30e8a38e444b89e080530e3c31889e2801b01c4154802b06d600a4191800d155d00a65ee8028801b01c4154831b06c20c8c026800d0e6e1a12015c9fd041200a40b580c0805302dc5cf40058002006c01780cb01fe009428590db24da0294011817f007e02842928071055204a4332800501ae104c08680b301d200a46f789fd251e23ca014c10d00e20aa418d802b02aa06b2012c0ff015a000420780ff015a00a40008025010a00e408640298002038c24c402581fe02b400080250822110c08540258002097c00e801b01fe02b409480250cd610441f0810d0052034c09f80408053077486886290c4e01b2012c0ff0036000412f801d017a02b40b6801f005e01c4154812924da198c01281f90052034c01e402983ba03fc001852308ca0874321401f800203fc0949042803703fc016801b0042042c2248f968037007c07f802d031a007c00d810b01de043401f802d006e1acc00080ff0252097c93680710b6e010c64b8197023a02d41d081dd0236083c01486330bde095a021c001003e17e42db801b021a042c016803701fe04a403883a1008602b4105850f02ba0a8422482d106aa0fca00fc01b0216038c0868037000203fc094801f005a006c08580ef16063234556401b805a0e84016804b0002024407780e300f6040400d80c900e203fc094804f0676014c317904305ed013e000825f01a9012e00d8001012200b40648071000a197436886cd1da6039c18a401b8002024401f802d019200dc038825f24da065c1d082d7003607740258109000a2bac32e86cd1da60c44236833a80970004048803f005a49b403883a10202097c0cb81dd05ae0214045822505ed00fe1ef8000805b00b401f804b000203fc094802100b6043408580e3003f000401c801f0081012e01680c30087103c000403f805a0084061810b01de04340408aad0002090c3a6840f013100b601686f0807b01ac051402d806e000407f8129005a38b431940378002097c07f80a10276073c09f862f004900b600080ff025201c4716815d013609ca014c0a9052d009e000840f07a5007e10780d2801b2a7c096812b151607e44dc4005821600042088138800300040108003001a007c04181dd00c201f4052804b000a3304335401f800200840018061014a00a40ef80e3084a012c225400180c201c400081d90142000c086810b014e031402f813100390006000810b0892018400f802d00fa055a00fc10b00021124086806100e203cc05284f30162020400883d3096e1b4c0bb40018216000c030801f055a0294000401f825e042c02f8061022e043403891e30542025a000c071025e042c02f8061043e0c2c08b85d71e4616dc0868e8b0022000416c802704923ca416d8f5306b900360018061001a1824049802900e2175c0bc902900be11242d880e3088619b40528879055a007400f83db006e025a006c061007a00340528003012601c40bc84b107b6111a01ece8b057d00a60308071024a048c083402780e20184013816309e6049402d80a708b9009e0858021801a00fc010866d0ba600f4475826700190086006803f007a030c0388021000219840138145067e0734047802904d2192408082de8053003401e85b12029009e01e8026801b01c4154800d007e) (ReplayFast.packedGroup 4 0x54409480bd098a000c445800b219e1a64006889f03e600c40e0801a801b000429c8f2111c6083c6868a00801703fc00080f3101620344038e390e6a1c1c255845309f6148c8c380af0cfe0074005889f03fe1414471820f1195002e0c583ca800f00240764005800e193c00283490002001c0028275032a0024154800d009203d407d8011002600543338dd500150056003800d0c9e115a009c0070142005a008c001000e03ec07a800513ca065400482a9001a193c3378f77014a18a400b8049000e0024028838100170cec00f400580020024154800d098a001c3278019019a001406b80fd002a0c6c0088067013a040c485800b11cd00460008007001a193c00c80cd0012005419d800501fa004415480270026242c646800101a20024154830311962404456889f02d602ec699401382060afc02a8003002640cc16240158002001c3278019019a002400880d10552316c01280628023001c00280fb01ea00440a19071026d00460028001118d0016003864f001a03fc0048f850022001405e40118002104404e40058002001c0068e7b00120124327843701fe112c2128019019a0aa40088fc901a2033c00280dd010e005422040118002001c0068e7b0c9e3e1400c80cd0022051c21a8345056d004600080090552012426288cb004a)) (q (ReplayFast.packedGroup 3 0x340798151022e02f40a4890b0dba002c008888b002700041c6889f115a0efc5fc88e31c6a083c28288ca80230004477400d800200140d788ef01fe00040048005000602840a4800b017a1b741b6888b115a0034482817511c6163c46c820f197900360008e69008e238a005c0011229000e000913d000e24540008005035e23bc07f8001000a06bc89e800705660e7c10181651216000c0058001071a0014004888b120a227c1b186990019002e0008003000a06bc89e80070566242c09a81e9098a01fc4828c1d11c5000e07f8001071a44f4485854b000a06bc00382b3073e1f14101818902ca46a40ed800901e6) (q (ReplayFast.packedGroup 2 0x44884003800200140d788ef000200244458001000a06bc00180072316002c1598011001a008c00783c3120a227c2c78c1b09fe2362007c0010a9e0db48ac83c5001e06fc3b7869902ca0ca41688239183e227a003c001000a06bc00382b31216000c006800b002601fa008c0ff0002000c0048005035e) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30438 : (runProg 6 (evenMask 217) (s30438,get4 s30438 0) p30438).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h24 h56 h60 h62 h80 h82 h88 h91 h99 h102 h103 h104 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s30438 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3877,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z772 u80 80),Z5194,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1836,Z6076,Z1836,Z1836⟩,⟨(R Z2675 u124 124),(R Z7706 u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z178,(R Z4738 u8 8),Z178,Z178⟩,⟨Z1095,Z5335,Z1095,Z1095⟩,⟨Z2164,(R (R Z6348 u16 16) u80 80),Z2164,Z2164⟩,(R u62 Z2952 62)⟩,⟨⟨Z380,(R (R (R (R Z4873 u8 8) u60 60) u102 102) u124 124),Z380,Z380⟩,⟨(R u91 Z1393 91),(R Z5552 u102 102),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u45 Z2303 45),(R (R Z6783 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3325⟩,⟨⟨Z545,(R (R (R Z5026 u60 60) u102 102) u124 124),Z545,Z545⟩,⟨(R u93 Z1531 93),Z5778,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z7275,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3652⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4065,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 (R Z930 u81 81) 82),Z5224,(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,⟨(R Z1894 u39 39),Z6148,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u62 Z2752 62),Z7831,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z194,(R Z4767 u8 8),Z194,Z194⟩,⟨(R u24 Z1153 24),Z5403,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z2188,(R Z6502 u104 104),Z2188,Z2188⟩,(R (R Z3023 u27 27) u60 60)⟩,⟨⟨Z459,(R (R Z4918 u60 60) u124 124),Z459,Z459⟩,⟨Z1427,Z5580,Z1427,Z1427⟩,⟨(R u109 Z2326 109),Z6847,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3385⟩,⟨⟨Z573,Z5063,Z573,Z573⟩,⟨(R u93 (R u91 Z1592 91) 93),Z5842,(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z7421 u16 16) u80 80),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4219 u102 102),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z985 u81 81),(R Z5259 u102 102),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u103 (R u99 Z2015 99) 103),Z6216,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,Z2815⟩,⟨⟨Z276,(R Z4799 u8 8),Z276,Z276⟩,⟨(R u24 Z1206 24),Z5457,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u99 Z2235 99),Z6562,(R u99 Z2235 99),(R u99 Z2235 99)⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨Z492,(R Z4962 u56 56),Z492,Z492⟩,⟨(R u29 Z1477 29),(R (R Z5640 u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2381 u102 102) u126 126),(R Z6993 u104 104),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,Z3458⟩,⟨⟨Z605,Z5092,Z605,Z605⟩,⟨Z1712,(R (R Z5970 u16 16) u80 80),Z1712,Z1712⟩,⟨(R u113 (R u82 Z2557 82) 113),(R (R Z7452 u16 16) u80 80),(R u113 (R u82 Z2557 82) 113),(R u113 (R u82 Z2557 82) 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4543 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1024,(R Z5299 u56 56),Z1024,Z1024⟩,⟨(R u109 Z2121 109),(R (R Z6309 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2867⟩,⟨⟨Z329,(R (R Z4834 u8 8) u56 56),Z329,Z329⟩,⟨Z1311,Z5502,Z1311,Z1311⟩,⟨Z2273,Z6656,Z2273,Z2273⟩,(R u62 Z3268 62)⟩,⟨⟨Z510,(R (R Z4988 u60 60) u124 124),Z510,Z510⟩,⟨(R u93 Z1498 93),(R (R Z5735 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7191 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3581⟩,⟨⟨Z671,(R (R Z5145 u60 60) u124 124),Z671,Z671⟩,⟨(R u103 (R u99 Z1797 99) 103),Z6020,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u113 (R u99 Z2615 99) 113),(R (R Z7478 u16 16) u80 80),(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3881,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5205 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u99 Z1846 99),Z6088,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R Z2679 u124 124),(R Z7742 u104 104),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z182,(R (R Z4747 u8 8) u56 56),Z182,Z182⟩,⟨(R Z1120 u18 18),Z5347,(R Z1120 u18 18),(R Z1120 u18 18)⟩,⟨Z2173,(R Z6418 u104 104),Z2173,Z2173⟩,(R Z2970 u60 60)⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4890 u8 8) u56 56),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u91 Z1401 91),(R (R (R Z5556 u60 60) u102 102) u124 124),(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u109 Z2314 109),(R (R Z6788 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3334⟩,⟨⟨(R u91 Z550 91),Z5041,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u29 Z1555 29),(R Z5797 u102 102),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2493 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4111 u60 60) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u82 (R Z934 u81 81) 82),Z5229,(R u82 (R Z934 u81 81) 82),(R u82 (R Z934 u81 81) 82)⟩,⟨Z1928,(R (R Z6173 u16 16) u80 80),Z1928,Z1928⟩,Z2773⟩,⟨⟨(R u65 Z226 65),(R Z4773 u8 8),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1164,(R (R Z5409 u60 60) u124 124),Z1164,Z1164⟩,⟨(R Z2210 u35 35),Z6516,(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z3042⟩,⟨⟨Z471,(R (R Z4934 u60 60) u124 124),Z471,Z471⟩,⟨(R u91 Z1441 91),Z5602,(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R u45 Z2331 45),(R Z6862 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3417⟩,⟨⟨Z580,Z5068,Z580,Z580⟩,⟨Z1606,(R (R Z5854 u60 60) u124 124),Z1606,Z1606⟩,⟨(R u49 Z2525 49),(R (R Z7437 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4243 u60 60) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z996 24),(R Z5264 u56 56),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u103 (R u99 Z2022 99) 103),Z6254,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,Z2820⟩,⟨⟨Z287,(R (R Z4809 u8 8) u56 56),Z287,Z287⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R Z5461 u60 60) u124 124),(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨Z2244,(R Z6604 u104 104),Z2244,Z2244⟩,(R Z3235 u61 61)⟩,⟨⟨Z498,(R Z4970 u102 102),Z498,Z498⟩,⟨(R u93 Z1486 93),(R Z5649 u56 56),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2386 45),(R Z7010 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3465⟩,⟨⟨(R Z612 u80 80),(R Z5111 u56 56),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1733,Z5988,Z1733,Z1733⟩,⟨(R u49 Z2577 49),(R (R (R Z7464 u16 16) u80 80) u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3774⟩⟩,⟨⟨⟨Z161,(R (R (R Z4611 u60 60) u102 102) u124 124),Z161,Z161⟩,⟨Z1035,Z5306,Z1035,Z1035⟩,⟨Z2136,(R (R Z6321 u16 16) u80 80),Z2136,Z2136⟩,(R Z2888 u88 88)⟩,⟨⟨(R u103 Z333 103),(R Z4852 u8 8),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1330,Z5514,Z1330,Z1330⟩,⟨Z2281,Z6676,Z2281,Z2281⟩,Z3299⟩,⟨⟨Z517,Z5005,Z517,Z517⟩,⟨(R u29 Z1502 29),(R (R Z5740 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2452,(R (R Z7196 u16 16) u80 80),Z2452,Z2452⟩,Z3595⟩,⟨⟨Z696,(R (R (R Z5162 u60 60) u102 102) u124 124),Z696,Z696⟩,⟨(R u103 (R u99 Z1808 99) 103),Z6030,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z7484 u16 16) u80 80),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3886,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u82 Z921 82),Z5211,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R u99 Z1853 99),Z6098,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u113 Z2708 113),Z7753,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z186,(R Z4754 u8 8),Z186,Z186⟩,⟨(R u82 Z1138 82),(R (R Z5370 u60 60) u124 124),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z2178,Z6426,Z2178,Z2178⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨(R u1 Z415 1),(R (R (R (R Z4898 u8 8) u56 56) u60 60) u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u91 Z1408 91),(R (R Z5569 u60 60) u124 124),(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u109 Z2318 109),Z6808,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3351⟩,⟨⟨Z556,(R (R Z5048 u60 60) u124 124),Z556,Z556⟩,⟨(R u29 Z1568 29),(R (R (R Z5804 u60 60) u102 102) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2502 49),(R Z7376 u104 104),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4147,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z959,Z5234,Z959,Z959⟩,⟨Z1937,Z6192,Z1937,Z1937⟩,(R (R Z2785 u102 102) u126 126)⟩,⟨⟨Z244,(R Z4784 u8 8),Z244,Z244⟩,⟨(R Z1195 u88 88),Z5420,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u99 Z2217 99),(R Z6540 u104 104),(R u99 Z2217 99),(R u99 Z2217 99)⟩,(R Z3046 u124 124)⟩,⟨⟨Z477,(R Z4948 u56 56),Z477,Z477⟩,⟨(R u91 Z1447 91),Z5607,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6902 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3430⟩,⟨⟨Z589,Z5075,Z589,Z589⟩,⟨(R Z1654 u88 88),(R (R (R Z5863 u56 56) u60 60) u124 124),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2549 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3758⟩⟩,⟨⟨⟨(R Z113 u35 35),(R (R Z4409 u60 60) u124 124),(R Z113 u35 35),(R Z113 u35 35)⟩,⟨(R u24 Z1006 24),(R (R Z5274 u60 60) u124 124),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),Z6270,(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,(R u103 Z2827 103)⟩,⟨⟨(R Z297 u102 102),(R Z4816 u8 8),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u93 (R u91 Z1281 91) 93),(R (R Z5477 u56 56) u102 102),(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2251,(R Z6620 u104 104),Z2251,Z2251⟩,Z3246⟩,⟨⟨Z502,(R (R Z4976 u60 60) u124 124),Z502,Z502⟩,⟨(R u93 Z1490 93),(R Z5718 u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2409 109),(R (R Z7075 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3506⟩,⟨⟨(R Z616 u80 80),(R Z5118 u102 102),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1752,(R Z6000 u104 104),Z1752,Z1752⟩,⟨(R u49 Z2590 49),(R (R Z7468 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3799⟩⟩,⟨⟨⟨Z165,(R (R Z4681 u60 60) u124 124),Z165,Z165⟩,⟨(R u29 Z1050 29),Z5314,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2152,(R (R Z6330 u16 16) u80 80),Z2152,Z2152⟩,(R (R Z2892 u88 88) u104 104)⟩,⟨⟨Z340,(R Z4858 u8 8),Z340,Z340⟩,⟨(R u82 Z1348 82),Z5536,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R Z2291 u124 124),(R (R Z6749 u16 16) u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩,(R (R Z3312 u124 124) u126 126)⟩,⟨⟨(R Z535 u27 27),Z5011,(R Z535 u27 27),(R Z535 u27 27)⟩,⟨(R u29 Z1506 29),(R (R (R Z5747 u56 56) u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2459 u16 16),(R (R Z7201 u16 16) u80 80),(R Z2459 u16 16),(R Z2459 u16 16)⟩,Z3618⟩,⟨⟨(R Z720 u80 80),(R (R Z5180 u60 60) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1818,(R (R Z6042 u16 16) u80 80),Z1818,Z1818⟩,⟨(R (R Z2653 u56 56) u60 60),Z7582,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,Z3857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4027 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z925 82),(R Z5218 u56 56),(R u82 Z925 82),(R u82 Z925 82)⟩,⟨(R Z1870 u104 104),Z6132,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2734,(R Z7798 u104 104),Z2734,Z2734⟩⟩,⟨⟨Z190,(R (R Z4759 u8 8) u102 102),Z190,Z190⟩,⟨(R Z1145 u88 88),(R Z5383 u102 102),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2184,Z6438,Z2184,Z2184⟩,Z2999⟩,⟨⟨(R u65 Z441 65),Z4908,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1412 91),(R (R Z5574 u60 60) u124 124),(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u109 Z2322 109),Z6833,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3357⟩,⟨⟨Z565,Z5058,Z565,Z565⟩,⟨(R u93 Z1582 93),(R (R (R (R Z5811 u56 56) u60 60) u102 102) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2508 113),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4179 u60 60) u124 124),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u91 Z970 91),(R Z5243 u56 56),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1947,(R Z6204 u104 104),Z1947,Z1947⟩,Z2805⟩,⟨⟨Z265,(R (R Z4790 u8 8) u102 102),Z265,Z265⟩,⟨(R Z1199 u88 88),Z5432,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u99 Z2224 99),Z6548,(R u99 Z2224 99),(R u99 Z2224 99)⟩,(R u62 Z3169 62)⟩,⟨⟨Z486,Z4953,Z486,Z486⟩,⟨Z1456,(R (R Z5621 u56 56) u102 102),Z1456,Z1456⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3452⟩,⟨⟨Z595,(R (R Z5085 u60 60) u124 124),Z595,Z595⟩,⟨(R (R Z1658 u80 80) u88 88),Z5956,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2553 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R (R Z4459 u60 60) u124 124),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u82 Z1017 82),(R (R (R Z5282 u60 60) u102 102) u124 124),(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z2107,Z6286,Z2107,Z2107⟩,Z2831⟩,⟨⟨Z314,(R (R (R Z4823 u8 8) u60 60) u124 124),Z314,Z314⟩,⟨(R u93 (R u91 Z1293 91) 93),(R Z5495 u56 56),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2260,Z6632,Z2260,Z2260⟩,Z3261⟩,⟨⟨Z506,(R Z4982 u102 102),Z506,Z506⟩,⟨(R u93 Z1494 93),(R Z5724 u102 102),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7106,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3547⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5141,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1761 u97 97) u102 102),Z6012,(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨(R u113 Z2605 113),(R (R Z7472 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3816⟩⟩,⟨⟨⟨Z173,(R (R (R Z4711 u56 56) u60 60) u124 124),Z173,Z173⟩,⟨(R u93 Z1077 93),(R Z5323 u56 56),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2159,(R (R Z6340 u16 16) u80 80),Z2159,Z2159⟩,(R u113 Z2927 113)⟩,⟨⟨(R u103 Z344 103),(R Z4867 u8 8),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u91 Z1388 91),Z5541,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u45 Z2297 45),(R (R Z6764 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3317⟩,⟨⟨(R u91 Z541 91),(R (R Z5018 u60 60) u124 124),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5757 u56 56) u102 102),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2473,Z7254,Z2473,Z2473⟩,Z3633⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5187 u56 56) u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1832,Z6062,Z1832,Z1832⟩,⟨Z2664,Z7618,Z2664,Z2664⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3878,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z773 u80 80),Z5197,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1837,Z6078,Z1837,Z1837⟩,⟨(R Z2676 u124 124),Z7717,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z179,(R Z4740 u8 8),Z179,Z179⟩,⟨(R u24 Z1098 24),(R (R Z5337 u60 60) u124 124),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z2165,Z6406,Z2165,Z2165⟩,(R u62 Z2953 62)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4875 u8 8) u102 102),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u91 Z1394 91),(R Z5553 u102 102),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u45 Z2306 45),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3327⟩,⟨⟨(R u91 Z546 91),(R Z5028 u102 102),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u93 Z1532 93),(R (R Z5780 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z7282,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4087 u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u82 (R Z931 u81 81) 82),Z5225,(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6152,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u62 Z2754 62),Z7833,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4768 u8 8),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1154 24),(R (R Z5405 u60 60) u124 124),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2189,(R Z6504 u104 104),Z2189,Z2189⟩,Z3037⟩,⟨⟨Z460,Z4920,Z460,Z460⟩,⟨Z1430,(R (R (R Z5581 u56 56) u60 60) u124 124),Z1430,Z1430⟩,⟨(R u109 Z2328 109),(R Z6856 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3390⟩,⟨⟨Z574,(R Z5064 u102 102),Z574,Z574⟩,⟨(R u93 Z1593 93),(R (R Z5844 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2522,(R (R Z7422 u16 16) u80 80),Z2522,Z2522⟩,Z3724⟩⟩,⟨⟨⟨Z88,Z4227,Z88,Z88⟩,⟨Z989,Z5261,Z989,Z989⟩,⟨(R u103 (R u99 Z2016 99) 103),Z6230,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,(R u103 Z2816 103)⟩,⟨⟨Z281,(R Z4802 u8 8),Z281,Z281⟩,⟨(R u24 Z1212 24),Z5458,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2238,Z6564,Z2238,Z2238⟩,Z3211⟩,⟨⟨Z495,(R (R Z4963 u60 60) u124 124),Z495,Z495⟩,⟨(R (R u29 Z1483 29) u61 61),Z5642,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2382,Z6994,Z2382,Z2382⟩,Z3460⟩,⟨⟨Z606,Z5095,Z606,Z606⟩,⟨Z1723,Z5978,Z1723,Z1723⟩,⟨(R u113 (R u82 Z2558 82) 113),(R (R (R Z7461 u16 16) u80 80) u104 104),(R u113 (R u82 Z2558 82) 113),(R u113 (R u82 Z2558 82) 113)⟩,Z3769⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z4551,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u82 Z1029 82),(R (R Z5300 u60 60) u124 124),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u109 Z2122 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2868⟩,⟨⟨(R u103 Z330 103),(R (R (R Z4835 u8 8) u60 60) u124 124),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1317,(R (R (R Z5503 u56 56) u60 60) u124 124),Z1317,Z1317⟩,⟨Z2275,Z6658,Z2275,Z2275⟩,Z3274⟩,⟨⟨Z511,Z4990,Z511,Z511⟩,⟨(R u93 Z1499 93),Z5737,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2424 109),(R (R Z7192 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3582⟩,⟨⟨(R Z693 u16 16),Z5147,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u103 (R u99 Z1798 99) 103),Z6022,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u113 Z2616 113),(R (R Z7480 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3882,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5207,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u99 Z1847 99),Z6090,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R Z2680 u124 124),(R Z7747 u104 104),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z183,(R (R (R Z4748 u8 8) u60 60) u124 124),Z183,Z183⟩,⟨(R u82 Z1127 82),(R (R Z5349 u60 60) u124 124),(R u82 Z1127 82),(R u82 Z1127 82)⟩,⟨Z2174,(R Z6420 u104 104),Z2174,Z2174⟩,Z2982⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z4891 u8 8) u60 60) u124 124),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u91 Z1404 91),(R Z5558 u102 102),(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨(R u109 Z2315 109),(R (R Z6790 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3337⟩,⟨⟨Z551,(R Z5043 u56 56),Z551,Z551⟩,⟨(R u29 Z1556 29),(R (R Z5798 u56 56) u102 102),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2495 49),(R (R Z7302 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4123,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z955,Z5230,Z955,Z955⟩,⟨Z1931,(R (R Z6174 u16 16) u80 80),Z1931,Z1931⟩,(R (R Z2781 u102 102) u126 126)⟩,⟨⟨(R u65 Z227 65),(R (R Z4775 u8 8) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1187,Z5411,Z1187,Z1187⟩,⟨(R Z2211 u35 35),Z6524,(R Z2211 u35 35),(R Z2211 u35 35)⟩,(R u91 Z3043 91)⟩,⟨⟨Z472,Z4939,Z472,Z472⟩,⟨(R u91 Z1442 91),Z5603,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6863,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3422⟩,⟨⟨Z581,(R Z5069 u56 56),Z581,Z581⟩,⟨(R u24 Z1624 24),(R (R (R Z5857 u56 56) u60 60) u124 124),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u49 Z2527 49),(R (R Z7438 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4303 u60 60) u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z997,(R (R Z5265 u60 60) u124 124),Z997,Z997⟩,⟨(R (R u103 Z2027 103) u104 104),Z6256,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R u103 Z2821 103)⟩,⟨⟨Z290,(R (R (R Z4810 u8 8) u60 60) u124 124),Z290,Z290⟩,⟨(R u29 Z1260 29),Z5463,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2246,(R Z6606 u104 104),Z2246,Z2246⟩,(R Z3237 u61 61)⟩,⟨⟨Z499,Z4972,Z499,Z499⟩,⟨(R u93 Z1487 93),(R (R Z5651 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2394 45),Z7016,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3467⟩,⟨⟨(R Z613 u80 80),(R (R Z5112 u60 60) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1734,Z5990,Z1734,Z1734⟩,⟨(R u49 Z2579 49),(R (R (R Z7465 u16 16) u80 80) u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3793⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4663 u60 60) u124 124),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1040 u88 88),(R (R (R Z5307 u56 56) u60 60) u124 124),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2146,(R (R Z6324 u16 16) u80 80),Z2146,Z2146⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨Z334,(R Z4853 u8 8),Z334,Z334⟩,⟨(R u82 Z1335 82),(R Z5517 u56 56),(R u82 Z1335 82),(R u82 Z1335 82)⟩,⟨Z2283,Z6680,Z2283,Z2283⟩,Z3300⟩,⟨⟨Z519,Z5006,Z519,Z519⟩,⟨(R u29 Z1503 29),Z5742,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2456,(R (R Z7197 u16 16) u80 80),Z2456,Z2456⟩,Z3613⟩,⟨⟨Z714,(R Z5174 u56 56),Z714,Z714⟩,⟨(R u103 (R u99 Z1809 99) 103),Z6034,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R Z7486 u16 16) u80 80),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,Z3850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3979 u8 8),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u82 Z922 82),Z5215,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u99 Z1854 99),Z6106,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u113 Z2713 113),Z7755,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z187,(R Z4755 u8 8),Z187,Z187⟩,⟨(R u82 Z1139 82),(R Z5373 u102 102),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z2180,Z6428,Z2180,Z2180⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨(R u1 Z420 1),(R (R Z4900 u8 8) u56 56),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u91 Z1409 91),Z5571,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u109 Z2319 109),Z6817,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3352⟩,⟨⟨(R u91 Z557 91),(R (R (R Z5051 u56 56) u60 60) u124 124),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u29 Z1569 29),(R (R Z5807 u56 56) u102 102),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2505 49),Z7380,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3697⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4163,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z960 u27 27),Z5236,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1940,Z6194,Z1940,Z1940⟩,(R (R Z2786 u102 102) u126 126)⟩,⟨⟨Z247,(R Z4785 u8 8),Z247,Z247⟩,⟨(R Z1196 u88 88),Z5426,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2219,Z6542,Z2219,Z2219⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z478,(R (R Z4949 u60 60) u124 124),Z478,Z478⟩,⟨Z1450,(R Z5608 u102 102),Z1450,Z1450⟩,⟨(R u45 Z2336 45),(R (R Z6917 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3433⟩,⟨⟨(R Z590 u16 16),Z5081,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1655 u80 80),(R (R Z5867 u60 60) u124 124),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2550 113),(R (R Z7443 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4433 u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1007 24),Z5276,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z2083,Z6272,Z2083,Z2083⟩,Z2828⟩,⟨⟨(R Z298 u102 102),(R (R Z4817 u8 8) u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u93 Z1286 93),(R (R (R Z5478 u60 60) u102 102) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2253,(R Z6622 u104 104),Z2253,Z2253⟩,Z3258⟩,⟨⟨Z503,Z4978,Z503,Z503⟩,⟨(R u93 Z1491 93),(R Z5720 u102 102),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7078 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3531⟩,⟨⟨(R Z617 u80 80),Z5121,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1753,Z6002,Z1753,Z1753⟩,⟨(R u113 Z2602 113),(R (R Z7469 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3800⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z4683 u60 60) u124 124),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u29 Z1051 29),Z5316,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z2156,(R (R Z6332 u16 16) u80 80),Z2156,Z2156⟩,(R u49 Z2895 49)⟩,⟨⟨(R u103 Z341 103),(R (R Z4859 u8 8) u102 102),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1349,Z5537,Z1349,Z1349⟩,⟨(R Z2292 u124 124),Z6754,(R Z2292 u124 124),(R Z2292 u124 124)⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨(R Z536 u27 27),(R Z5012 u102 102),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5749 u56 56),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R Z2460 u16 16),Z7245,(R Z2460 u16 16),(R Z2460 u16 16)⟩,Z3619⟩,⟨⟨(R Z721 u80 80),Z5182,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1829,Z6050,Z1829,Z1829⟩,⟨(R (R Z2654 u56 56) u60 60),Z7587,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4035 u8 8) u56 56),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 Z926 82),(R (R Z5219 u60 60) u124 124),(R u82 Z926 82),(R u82 Z926 82)⟩,⟨Z1871,(R Z6138 u104 104),Z1871,Z1871⟩,⟨(R u62 Z2742 62),(R Z7802 u104 104),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z191,(R Z4761 u8 8),Z191,Z191⟩,⟨Z1148,(R (R Z5386 u56 56) u102 102),Z1148,Z1148⟩,⟨Z2185,Z6440,Z2185,Z2185⟩,Z3011⟩,⟨⟨(R u65 Z446 65),Z4910,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1413,Z5576,Z1413,Z1413⟩,⟨(R u109 Z2323 109),(R Z6840 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3359⟩,⟨⟨Z567,Z5059,Z567,Z567⟩,⟨(R u93 Z1583 93),(R (R (R Z5815 u60 60) u102 102) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2511 113),(R (R Z7416 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4187,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z971 91),(R (R Z5244 u60 60) u124 124),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1948,Z6206,Z1948,Z1948⟩,(R (R Z2810 u39 39) u56 56)⟩,⟨⟨Z267,(R (R Z4795 u8 8) u56 56),Z267,Z267⟩,⟨Z1200,(R Z5439 u56 56),Z1200,Z1200⟩,⟨Z2225,Z6552,Z2225,Z2225⟩,(R u62 (R Z3179 u61 61) 62)⟩,⟨⟨Z488,Z4955,Z488,Z488⟩,⟨(R Z1465 u124 124),(R (R (R Z5622 u60 60) u102 102) u124 124),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2356 109),(R (R Z6939 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3454⟩,⟨⟨Z599,Z5088,Z599,Z599⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5960,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2554 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4467,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u82 Z1018 82),(R Z5284 u102 102),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u109 Z2110 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u103 Z2832 103)⟩,⟨⟨Z317,(R Z4825 u8 8),Z317,Z317⟩,⟨(R u93 Z1299 93),(R (R Z5496 u60 60) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2269,Z6636,Z2269,Z2269⟩,Z3263⟩,⟨⟨Z507,Z4984,Z507,Z507⟩,⟨(R u93 Z1495 93),Z5732,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2420 109),Z7127,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3553⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5142,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1762 u97 97),Z6014,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2612 113),(R (R Z7473 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3820⟩⟩,⟨⟨⟨Z174,(R (R Z4727 u60 60) u124 124),Z174,Z174⟩,⟨(R u93 Z1082 93),(R (R Z5324 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2160,(R (R Z6342 u16 16) u80 80),Z2160,Z2160⟩,(R u113 Z2933 113)⟩,⟨⟨(R u103 Z345 103),(R (R Z4869 u8 8) u102 102),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u91 Z1389 91),(R Z5542 u102 102),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u45 Z2298 45),Z6776,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3318⟩,⟨⟨Z542,Z5020,Z542,Z542⟩,⟨(R u93 Z1527 93),(R (R (R Z5758 u60 60) u102 102) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2482 u104 104),(R Z7266 u104 104),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3635⟩,⟨⟨(R Z748 u16 16),(R Z5189 u56 56),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1833,Z6064,Z1833,Z1833⟩,⟨Z2666,Z7622,Z2666,Z2666⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3879,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z774 u80 80),Z5203,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1838,Z6080,Z1838,Z1838⟩,⟨Z2677,Z7731,Z2677,Z2677⟩⟩,⟨⟨Z180,(R (R Z4742 u8 8) u102 102),Z180,Z180⟩,⟨(R u24 Z1099 24),Z5339,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2166,Z6410,Z2166,Z2166⟩,(R u62 Z2964 62)⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R (R Z4886 u8 8) u60 60) u124 124),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u91 Z1395 91),(R Z5554 u102 102),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6786 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3331⟩,⟨⟨Z547,Z5036,Z547,Z547⟩,⟨(R u93 Z1534 93),(R (R (R Z5783 u56 56) u60 60) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z7296 u16 16) u80 80),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4095,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 (R Z932 u81 81) 82),(R Z5226 u102 102),(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6160,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R Z2757 u56 56)⟩,⟨⟨(R u1 Z207 1),(R Z4769 u8 8),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u24 Z1155 24),Z5407,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2199,Z6506,Z2199,Z2199⟩,(R u91 Z3038 91)⟩,⟨⟨Z465,Z4923,Z465,Z465⟩,⟨(R (R Z1437 u27 27) u60 60),(R (R Z5585 u60 60) u124 124),(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨Z2329,(R Z6857 u104 104),Z2329,Z2329⟩,Z3412⟩,⟨⟨Z575,Z5066,Z575,Z575⟩,⟨(R u93 Z1594 93),(R (R (R Z5847 u56 56) u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2523 49),(R (R Z7434 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4231,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z994 24),Z5262,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u103 Z2019 103),(R (R Z6234 u16 16) u80 80),(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z2817⟩,⟨⟨Z284,(R Z4803 u8 8),Z284,Z284⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),Z5459,(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,⟨Z2242,Z6566,Z2242,Z2242⟩,Z3216⟩,⟨⟨Z496,Z4965,Z496,Z496⟩,⟨(R u93 Z1484 93),(R (R Z5644 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2383 45),Z6995,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3462⟩,⟨⟨Z607,(R (R Z5099 u60 60) u124 124),Z607,Z607⟩,⟨Z1729,Z5980,Z1729,Z1729⟩,⟨Z2575,(R (R (R Z7462 u16 16) u80 80) u104 104),Z2575,Z2575⟩,Z3771⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R (R Z4579 u60 60) u124 124),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u82 Z1030 82),Z5302,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u109 Z2128 109),(R (R Z6312 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2871⟩,⟨⟨Z331,(R Z4837 u8 8),Z331,Z331⟩,⟨Z1323,(R Z5505 u56 56),Z1323,Z1323⟩,⟨Z2277,Z6660,Z2277,Z2277⟩,(R u62 Z3280 62)⟩,⟨⟨Z512,Z5002,Z512,Z512⟩,⟨Z1500,Z5738,Z1500,Z1500⟩,⟨Z2435,(R (R (R Z7194 u16 16) u80 80) u104 104),Z2435,Z2435⟩,Z3589⟩,⟨⟨(R Z694 u16 16),(R Z5148 u102 102),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u99 Z1799 99),Z6024,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u113 (R u99 Z2617 99) 113),(R (R Z7481 u16 16) u80 80),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3883,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5208,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u99 Z1848 99),Z6092,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u49 Z2682 49),Z7748,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z184,(R Z4750 u8 8),Z184,Z184⟩,⟨(R u82 Z1128 82),(R Z5364 u102 102),(R u82 Z1128 82),(R u82 Z1128 82)⟩,⟨Z2175,Z6422,Z2175,Z2175⟩,Z2992⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4893 u8 8),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u91 Z1406 91),Z5566,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R u109 Z2316 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3339⟩,⟨⟨(R u91 Z554 91),(R (R Z5044 u60 60) u124 124),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u29 Z1557 29),(R (R (R Z5799 u60 60) u102 102) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2497 49),(R (R Z7304 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3691⟩⟩,⟨⟨⟨(R Z61 u18 18),Z4125,(R Z61 u18 18),(R Z61 u18 18)⟩,⟨(R Z957 u27 27),(R Z5231 u56 56),(R Z957 u27 27),(R Z957 u27 27)⟩,⟨Z1934,Z6182,Z1934,Z1934⟩,(R Z2783 u102 102)⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4781 u8 8) u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1192,(R (R (R Z5412 u56 56) u60 60) u124 124),Z1192,Z1192⟩,⟨Z2212,Z6530,Z2212,Z2212⟩,(R u91 Z3044 91)⟩,⟨⟨Z475,Z4941,Z475,Z475⟩,⟨(R u91 Z1444 91),(R Z5604 u56 56),(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u45 Z2333 45),Z6868,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3424⟩,⟨⟨Z585,(R (R Z5070 u60 60) u124 124),Z585,Z585⟩,⟨(R Z1629 u16 16),(R Z5859 u56 56),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2528 49),(R (R Z7439 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4357 u60 60) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z998,Z5267,Z998,Z998⟩,⟨Z2041,(R Z6262 u104 104),Z2041,Z2041⟩,Z2822⟩,⟨⟨(R Z295 u102 102),(R Z4812 u8 8),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u29 Z1261 29),(R Z5469 u56 56),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2247,(R Z6608 u104 104),Z2247,Z2247⟩,Z3242⟩,⟨⟨Z500,Z4973,Z500,Z500⟩,⟨(R u93 Z1488 93),(R Z5708 u102 102),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2395 45),Z7017,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3498⟩,⟨⟨(R Z614 u80 80),Z5114,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1735,Z5992,Z1735,Z1735⟩,⟨(R u49 Z2586 49),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3794⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4671,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1042,(R Z5309 u56 56),Z1042,Z1042⟩,⟨Z2150,(R (R Z6326 u16 16) u80 80),Z2150,Z2150⟩,(R (R Z2890 u88 88) u104 104)⟩,⟨⟨(R u103 Z335 103),(R (R Z4855 u8 8) u56 56),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u82 Z1344 82),(R (R Z5518 u60 60) u124 124),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨Z2286,(R (R Z6716 u16 16) u80 80),Z2286,Z2286⟩,Z3310⟩,⟨⟨Z525,Z5007,Z525,Z525⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5743 u56 56),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R Z2457 u16 16),(R (R Z7199 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3614⟩,⟨⟨(R Z718 u80 80),(R (R Z5175 u60 60) u124 124),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u103 (R u99 Z1810 99) 103),Z6036,(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨(R Z2651 u56 56),(R (R Z7487 u16 16) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3983 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u82 Z923 82),Z5216,(R u82 Z923 82),(R u82 Z923 82)⟩,⟨Z1859,Z6118,Z1859,Z1859⟩,⟨(R u113 Z2714 113),Z7758,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z188,(R Z4757 u8 8),Z188,Z188⟩,⟨(R u82 Z1140 82),(R Z5378 u56 56),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z2182,Z6432,Z2182,Z2182⟩,(R Z2997 u126 126)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4902 u8 8) u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1410 91),Z5572,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u109 Z2320 109),Z6829,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3353⟩,⟨⟨(R u91 Z558 91),(R (R Z5055 u60 60) u124 124),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R (R (R Z5808 u60 60) u102 102) u124 124),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u113 Z2506 113),Z7387,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4167,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z967 91),Z5237,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1943,Z6196,Z1943,Z1943⟩,Z2787⟩,⟨⟨Z255,(R Z4788 u8 8),Z255,Z255⟩,⟨(R Z1197 u88 88),(R (R Z5428 u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u99 Z2220 99),Z6544,(R u99 Z2220 99),(R u99 Z2220 99)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z480,Z4951,Z480,Z480⟩,⟨Z1451,(R (R Z5614 u60 60) u124 124),Z1451,Z1451⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z6935 u16 16) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3434⟩,⟨⟨(R Z591 u16 16),Z5082,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R (R Z5870 u56 56) u60 60) u124 124),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2551 113),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4443,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1008 24),(R Z5278 u102 102),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u45 Z2084 45),Z6276,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u103 Z2829 103)⟩,⟨⟨(R Z299 u102 102),(R Z4819 u8 8),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u93 Z1287 93),(R Z5490 u56 56),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2255,(R Z6626 u104 104),Z2255,Z2255⟩,Z3259⟩,⟨⟨Z504,Z4980,Z504,Z504⟩,⟨(R u93 Z1492 93),(R (R Z5721 u56 56) u102 102),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2411 109),(R (R Z7080 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3545⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5124 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1759 u97 97) u102 102),Z6006,(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨(R u113 Z2603 113),(R (R Z7470 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3811⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4691,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u93 Z1070 93),Z5317,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2157,(R (R Z6336 u16 16) u80 80),Z2157,Z2157⟩,(R u49 Z2901 49)⟩,⟨⟨(R u103 Z342 103),(R (R Z4864 u8 8) u56 56),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u82 Z1353 82),(R Z5538 u56 56),(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R Z2293 u124 124),(R Z6756 u104 104),(R Z2293 u124 124),(R Z2293 u124 124)⟩,(R Z3315 u124 124)⟩,⟨⟨(R Z537 u27 27),Z5015,(R Z537 u27 27),(R Z537 u27 27)⟩,⟨(R u29 Z1508 29),(R (R Z5751 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2461 u16 16),(R Z7249 u104 104),(R Z2461 u16 16),(R Z2461 u16 16)⟩,Z3620⟩,⟨⟨Z722,(R (R Z5184 u60 60) u124 124),Z722,Z722⟩,⟨Z1830,Z6052,Z1830,Z1830⟩,⟨Z2660,Z7591,Z2660,Z2660⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R Z4037 u8 8) u60 60) u124 124),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u82 Z927 82),Z5221,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R u45 Z1879 45),Z6144,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u62 Z2743 62),(R Z7807 u104 104),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z192,(R (R Z4764 u8 8) u56 56),Z192,Z192⟩,⟨(R u24 Z1151 24),(R (R (R Z5387 u60 60) u102 102) u124 124),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2186,Z6494,Z2186,Z2186⟩,Z3016⟩,⟨⟨(R u65 Z447 65),(R Z4912 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1424,(R Z5577 u56 56),Z1424,Z1424⟩,⟨(R u109 Z2324 109),Z6841,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3375⟩,⟨⟨Z568,Z5060,Z568,Z568⟩,⟨(R u93 (R u91 Z1590 91) 93),(R Z5839 u56 56),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u113 Z2512 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4195,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u91 Z979 91),Z5246,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1949,Z6210,Z1949,Z1949⟩,(R (R Z2811 u39 39) u56 56)⟩,⟨⟨(R Z270 u8 8),(R (R (R Z4796 u8 8) u60 60) u124 124),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u24 Z1202 24),(R (R Z5440 u60 60) u124 124),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u99 Z2229 99),Z6554,(R u99 Z2229 99),(R u99 Z2229 99)⟩,(R u62 (R Z3181 u61 61) 62)⟩,⟨⟨Z489,(R Z4957 u102 102),Z489,Z489⟩,⟨(R u29 Z1468 29),(R (R Z5635 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2359 109),(R (R Z6941 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3455⟩,⟨⟨Z600,Z5089,Z600,Z600⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5962,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 (R u82 Z2555 82) 113),(R (R Z7450 u16 16) u80 80),(R u113 (R u82 Z2555 82) 113),(R u113 (R u82 Z2555 82) 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4527,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u82 Z1019 82),(R Z5294 u56 56),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u109 Z2115 109),(R (R Z6300 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u103 Z2833 103)⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z4827 u8 8),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1307,(R Z5499 u56 56),Z1307,Z1307⟩,⟨Z2270,Z6640,Z2270,Z2270⟩,Z3264⟩,⟨⟨Z508,Z4985,Z508,Z508⟩,⟨(R u93 Z1496 93),Z5733,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2421 109),(R Z7148 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3555⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5143,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1763 u97 97) u102 102),Z6016,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u113 (R u99 Z2613 99) 113),(R (R Z7476 u16 16) u80 80),(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,Z3821⟩⟩,⟨⟨⟨Z175,(R Z4733 u8 8),Z175,Z175⟩,⟨(R u93 Z1083 93),Z5326,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2161,(R (R Z6344 u16 16) u80 80),Z2161,Z2161⟩,Z2942⟩,⟨⟨(R u103 Z346 103),(R (R Z4870 u8 8) u102 102),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u91 Z1390 91),(R Z5547 u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u45 Z2299 45),(R (R Z6780 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3321⟩,⟨⟨Z543,(R Z5022 u102 102),Z543,Z543⟩,⟨(R u93 Z1528 93),(R (R Z5771 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z7269 u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3639⟩,⟨⟨Z750,(R (R Z5191 u60 60) u124 124),Z750,Z750⟩,⟨Z1834,(R Z6070 u104 104),Z1834,Z1834⟩,⟨Z2667,(R Z7689 u104 104),Z2667,Z2667⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3880,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z776,(R Z5204 u56 56),Z776,Z776⟩,⟨Z1844,Z6086,Z1844,Z1844⟩,⟨(R Z2678 u124 124),(R Z7741 u104 104),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z181,(R Z4744 u8 8),Z181,Z181⟩,⟨(R u24 Z1111 24),Z5345,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2171,Z6412,Z2171,Z2171⟩,(R u62 Z2965 62)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4888 u8 8),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u91 Z1396 91),(R (R Z5555 u56 56) u102 102),(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨(R u109 Z2313 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3333⟩,⟨⟨(R u91 Z548 91),(R (R Z5039 u60 60) u124 124),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1553,(R (R Z5787 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u49 Z2490 49),(R (R Z7300 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4109 u60 60) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u82 (R Z933 u81 81) 82),Z5228,(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨Z1925,Z6170,Z1925,Z1925⟩,Z2764⟩,⟨⟨(R u65 Z221 65),(R Z4770 u8 8),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1158 24),(R Z5408 u56 56),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2205,Z6512,Z2205,Z2205⟩,(R u91 Z3041 91)⟩,⟨⟨Z466,Z4926,Z466,Z466⟩,⟨(R u91 Z1440 91),(R Z5599 u102 102),(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u45 Z2330 45),(R Z6858 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3413⟩,⟨⟨Z579,Z5067,Z579,Z579⟩,⟨(R u93 Z1595 93),(R (R Z5851 u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2524 49),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4239 u56 56),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z995 24),Z5263,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u103 (R u99 Z2021 99) 103),Z6242,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,(R u103 Z2819 103)⟩,⟨⟨Z285,(R (R Z4804 u8 8) u102 102),Z285,Z285⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),(R Z5460 u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,⟨Z2243,(R Z6602 u104 104),Z2243,Z2243⟩,(R Z3234 u61 61)⟩,⟨⟨Z497,Z4968,Z497,Z497⟩,⟨(R u93 Z1485 93),(R (R (R Z5647 u56 56) u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2385 45),(R Z7009 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3463⟩,⟨⟨Z611,Z5101,Z611,Z611⟩,⟨Z1730,Z5986,Z1730,Z1730⟩,⟨(R u49 Z2576 49),(R (R (R Z7463 u16 16) u80 80) u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3773⟩⟩,⟨⟨⟨Z141,(R Z4595 u102 102),Z141,Z141⟩,⟨(R u82 Z1031 82),(R (R Z5304 u60 60) u124 124),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R Z2133 u97 97),(R (R (R Z6320 u16 16) u80 80) u104 104),(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z2877⟩,⟨⟨Z332,(R (R Z4850 u8 8) u102 102),Z332,Z332⟩,⟨(R Z1328 u18 18),(R (R Z5507 u60 60) u124 124),(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨Z2279,Z6664,Z2279,Z2279⟩,Z3298⟩,⟨⟨Z513,(R Z5003 u102 102),Z513,Z513⟩,⟨(R u29 Z1501 29),(R Z5739 u56 56),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2440,(R (R Z7195 u16 16) u80 80),Z2440,Z2440⟩,Z3591⟩,⟨⟨(R Z695 u16 16),(R (R Z5154 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u99 Z1800 99),Z6026,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨Z2628,(R (R Z7482 u16 16) u80 80),Z2628,Z2628⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3885,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u82 Z920 82),Z5209,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u99 Z1852 99),Z6094,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u49 Z2693 49),Z7749,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z185,(R Z4752 u8 8),Z185,Z185⟩,⟨Z1131,Z5368,Z1131,Z1131⟩,⟨Z2177,Z6424,Z2177,Z2177⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4895 u8 8) u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u91 Z1407 91),(R Z5568 u56 56),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u109 Z2317 109),(R (R Z6792 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3340⟩,⟨⟨(R u91 Z555 91),Z5046,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u29 Z1567 29),(R (R Z5803 u56 56) u102 102),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2500 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4137,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z958 u27 27),(R (R Z5232 u60 60) u124 124),(R Z958 u27 27),(R Z958 u27 27)⟩,⟨Z1936,Z6184,Z1936,Z1936⟩,(R (R Z2784 u102 102) u126 126)⟩,⟨⟨(R u65 Z233 65),(R Z4783 u8 8),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1193,(R (R Z5416 u60 60) u124 124),Z1193,Z1193⟩,⟨(R Z2214 u35 35),(R Z6538 u104 104),(R Z2214 u35 35),(R Z2214 u35 35)⟩,(R u91 Z3045 91)⟩,⟨⟨Z476,Z4946,Z476,Z476⟩,⟨(R u91 Z1445 91),(R (R Z5605 u60 60) u124 124),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u45 Z2334 45),Z6873,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3427⟩,⟨⟨(R Z588 u16 16),Z5072,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5861 u60 60) u124 124),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2530 49),(R (R Z7441 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4359 u60 60) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z999,Z5270,Z999,Z999⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),(R Z6264 u104 104),(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,(R u103 Z2823 103)⟩,⟨⟨(R Z296 u102 102),(R Z4815 u8 8),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1278 u27 27),(R (R Z5470 u60 60) u124 124),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2249,(R Z6614 u104 104),Z2249,Z2249⟩,Z3244⟩,⟨⟨Z501,(R Z4975 u56 56),Z501,Z501⟩,⟨(R u93 Z1489 93),(R (R Z5714 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2398 45),(R (R Z7069 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3505⟩,⟨⟨Z615,Z5116,Z615,Z615⟩,⟨Z1736,(R Z5998 u104 104),Z1736,Z1736⟩,⟨(R u49 Z2588 49),(R (R (R Z7467 u16 16) u80 80) u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3795⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4679 u56 56),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u29 Z1044 29),(R (R Z5311 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2151,(R (R Z6328 u16 16) u80 80),Z2151,Z2151⟩,(R (R Z2891 u88 88) u104 104)⟩,⟨⟨(R u103 Z336 103),(R (R (R Z4856 u8 8) u60 60) u124 124),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u82 Z1347 82),Z5520,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R Z2289 u124 124),Z6721,(R Z2289 u124 124),(R Z2289 u124 124)⟩,(R (R Z3311 u124 124) u126 126)⟩,⟨⟨Z530,(R (R Z5009 u60 60) u124 124),Z530,Z530⟩,⟨(R u29 Z1505 29),(R (R Z5744 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2458 u16 16),(R (R Z7200 u16 16) u80 80),(R Z2458 u16 16),(R Z2458 u16 16)⟩,Z3615⟩,⟨⟨(R Z719 u80 80),(R Z5179 u56 56),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6038,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R Z2652 u60 60),Z7578,(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4015 u8 8) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u82 Z924 82),Z5217,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1864,Z6120,Z1864,Z1864⟩,⟨Z2731,(R Z7797 u104 104),Z2731,Z2731⟩⟩,⟨⟨Z189,(R Z4758 u8 8),Z189,Z189⟩,⟨Z1141,(R (R Z5379 u60 60) u124 124),Z1141,Z1141⟩,⟨Z2183,Z6436,Z2183,Z2183⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨(R u65 Z440 65),Z4907,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u91 Z1411 91),(R Z5573 u56 56),(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u109 Z2321 109),(R Z6831 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3355⟩,⟨⟨Z560,Z5057,Z560,Z560⟩,⟨(R u93 Z1581 93),(R Z5810 u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2507 113),(R (R Z7413 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4177 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z968,(R Z5238 u102 102),Z968,Z968⟩,⟨Z1945,(R Z6202 u104 104),Z1945,Z1945⟩,Z2802⟩,⟨⟨Z256,(R Z4789 u8 8),Z256,Z256⟩,⟨(R Z1198 u88 88),Z5430,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u99 Z2223 99),Z6546,(R u99 Z2223 99),(R u99 Z2223 99)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z483,Z4952,Z483,Z483⟩,⟨Z1453,(R Z5618 u102 102),Z1453,Z1453⟩,⟨(R u45 Z2338 45),(R (R Z6936 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3451⟩,⟨⟨Z593,(R Z5084 u56 56),Z593,Z593⟩,⟨(R (R Z1657 u80 80) u88 88),Z5954,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 (R u82 Z2552 82) 113),(R (R Z7446 u16 16) u80 80),(R u113 (R u82 Z2552 82) 113),(R u113 (R u82 Z2552 82) 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4457 u60 60) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1009,(R (R Z5281 u56 56) u102 102),Z1009,Z1009⟩,⟨(R u45 Z2095 45),Z6282,(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R u103 Z2830 103)⟩,⟨⟨Z300,(R (R Z4822 u8 8) u56 56),Z300,Z300⟩,⟨(R u93 (R u91 Z1292 91) 93),(R (R Z5491 u60 60) u124 124),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2257,Z6630,Z2257,Z2257⟩,Z3260⟩,⟨⟨Z505,Z4981,Z505,Z505⟩,⟨(R u93 Z1493 93),(R (R (R Z5722 u60 60) u102 102) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2412 109),(R Z7099 u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3546⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5126,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1760 u97 97) u102 102),Z6008,(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨(R u113 (R u99 Z2604 99) 113),(R (R Z7471 u16 16) u80 80),(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,Z3813⟩⟩,⟨⟨⟨Z172,(R (R Z4699 u60 60) u124 124),Z172,Z172⟩,⟨(R u93 Z1076 93),Z5322,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2158,(R (R Z6337 u16 16) u80 80),Z2158,Z2158⟩,(R u113 Z2921 113)⟩,⟨⟨Z343,(R (R (R Z4865 u8 8) u60 60) u124 124),Z343,Z343⟩,⟨Z1356,(R (R Z5539 u60 60) u124 124),Z1356,Z1356⟩,⟨(R Z2294 u124 124),Z6758,(R Z2294 u124 124),(R Z2294 u124 124)⟩,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨Z539,(R Z5017 u56 56),Z539,Z539⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5754 u102 102),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2467,Z7251,Z2467,Z2467⟩,Z3632⟩,⟨⟨(R Z746 u16 16),Z5186,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1831,Z6058,Z1831,Z1831⟩,⟨Z2661,(R Z7608 u104 104),Z2661,Z2661⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z4039 u8 8) u60 60) u124 124),Z35,Z35⟩,⟨(R u82 Z929 82),Z5222,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R u45 Z1880 45),Z6146,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u62 Z2751 62),Z7822,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z193,(R (R (R Z4765 u8 8) u60 60) u124 124),Z193,Z193⟩,⟨(R u24 Z1152 24),(R (R Z5400 u60 60) u124 124),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2187,Z6496,Z2187,Z2187⟩,(R Z3020 u60 60)⟩,⟨⟨Z455,Z4915,Z455,Z455⟩,⟨Z1425,(R (R Z5578 u60 60) u124 124),Z1425,Z1425⟩,⟨(R u109 Z2325 109),Z6842,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3382⟩,⟨⟨Z569,Z5062,Z569,Z569⟩,⟨(R u93 (R u91 Z1591 91) 93),(R (R Z5840 u60 60) u124 124),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u113 Z2515 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4211,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u91 Z980 91),Z5258,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1950,Z6212,Z1950,Z1950⟩,(R (R Z2812 u39 39) u56 56)⟩,⟨⟨Z275,(R Z4798 u8 8),Z275,Z275⟩,⟨(R u24 Z1203 24),Z5442,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u99 Z2232 99),Z6556,(R u99 Z2232 99),(R u99 Z2232 99)⟩,(R u62 (R Z3182 u61 61) 62)⟩,⟨⟨Z491,Z4960,Z491,Z491⟩,⟨(R u29 Z1473 29),(R Z5639 u56 56),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2362 109),(R (R Z6944 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3456⟩,⟨⟨Z601,Z5091,Z601,Z601⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5966,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2556 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z4531,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1023,(R (R Z5295 u60 60) u124 124),Z1023,Z1023⟩,⟨(R u109 Z2116 109),(R (R Z6306 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2835⟩,⟨⟨Z328,(R Z4831 u8 8),Z328,Z328⟩,⟨Z1310,(R (R Z5500 u60 60) u124 124),Z1310,Z1310⟩,⟨Z2272,Z6650,Z2272,Z2272⟩,(R u62 Z3267 62)⟩,⟨⟨Z509,(R Z4987 u56 56),Z509,Z509⟩,⟨(R u93 Z1497 93),(R Z5734 u56 56),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z7173 u16 16) u80 80),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3566⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5144 u56 56),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u103 (R u99 Z1796 99) 103),Z6018,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u113 Z2614 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3823⟩⟩,⟨⟨⟨Z176,(R Z4735 u8 8),Z176,Z176⟩,⟨(R Z1091 u81 81),(R Z5331 u102 102),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z2162,(R (R Z6346 u16 16) u80 80),Z2162,Z2162⟩,Z2946⟩,⟨⟨Z347,(R (R (R Z4872 u8 8) u56 56) u102 102),Z347,Z347⟩,⟨(R u91 Z1391 91),(R (R Z5548 u60 60) u124 124),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u45 Z2302 45),(R (R Z6782 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3323⟩,⟨⟨(R u91 Z544 91),(R Z5023 u102 102),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u93 Z1529 93),(R (R Z5776 u60 60) u124 124),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2484 u80 80),(R Z7271 u104 104),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3641⟩,⟨⟨(R Z771 u80 80),Z5193,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1835,Z6074,Z1835,Z1835⟩,⟨Z2673,Z7691,Z2673,Z2673⟩,Z3876⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30438 ok30438)
