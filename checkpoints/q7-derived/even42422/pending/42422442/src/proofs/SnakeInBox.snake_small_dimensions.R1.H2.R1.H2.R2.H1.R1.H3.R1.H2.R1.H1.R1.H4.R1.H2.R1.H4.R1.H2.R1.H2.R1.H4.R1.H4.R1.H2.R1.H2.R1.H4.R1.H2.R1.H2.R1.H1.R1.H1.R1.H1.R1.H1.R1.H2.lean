import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s35341 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178761) (lf 9076689879462610255894) (lf 57349)) (node (lf 1384489) (lf 1135006070465912884) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 138549740404776) (lf 1646665) (lf 1646665)) (node (lf 128108474212521) (lf 1130534357481406472) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11208417415) (lf 3350935) (lf 1062977067220303976) (lf 11208417415)) (node (lf 8707709976289488486564) (lf 16912769148) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131956429430984) (lf 9372080991117006307372) (lf 131956429430984) (lf 131956429430984)) (node (lf 16175194287) (lf 138002669371472) (lf 16175194287) (lf 16175194287))) (node (node (lf 1224988445433233416) (lf 3342701) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 846776247694688404) (lf 98960341893136) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1810525) (lf 1008906378532094006) (lf 1810525) (lf 1810525)) (node (lf 139104933028053) (lf 792711608869699592) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 156136825651220) (lf 10603749406) (lf 156136825651220) (lf 156136825651220)) (node (lf 9224227824150015983770) (lf 9150404802561591132190) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7852630117) (lf 139651399532616) (lf 7852630117) (lf 7852630117)) (node (lf 16712130793) (lf 91268994875406) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 1204359) (lf 3162391) (lf 108862657576996) (lf 1204359)) (node (lf 92919941079177) (lf 1116992774085738550) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107132035271) (lf 95669054717996) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449960491) (lf 1130512367651176462) (lf 7449960491) (lf 7449960491))) (node (node (lf 13490004101) (lf 3260743) (lf 1062977062656868408) (lf 13490004101)) (node (lf 131403519221927) (lf 1144031966183538774) (lf 131403519221927) (lf 131403519221927)) (node (lf 134705007206597) (lf 116559910174766) (lf 134705007206597) (lf 134705007206597)) (node (lf 1657386792662138960) (lf 138005084799032) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 5704687637) (lf 3219847) (lf 5704687637) (lf 5704687637)) (node (lf 11437512781245968695334) (lf 524304) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 6376054815) (lf 139650191573046) (lf 6376054815) (lf 6376054815)) (node (lf 69827109511283) (lf 1071953477465128968) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 319523) (lf 900827139132686376) (lf 319523) (lf 319523)) (node (lf 12819292335) (lf 9298113863140357341214) (lf 12819292335) (lf 12819292335)) (node (lf 9003074085041038983332) (lf 139652204838996) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 14020088513050138345532) (lf 9076689875064563744782) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 4630618117) (lf 3178789) (lf 11140530214) (lf 4630618117)) (node (lf 3154485291) (lf 117653516083264) (lf 3154485291) (lf 3154485291)) (node (lf 15772246155) (lf 9150404810258172526636) (lf 15772246155) (lf 15772246155)) (node (lf 139104396091627) (lf 16845553686) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1140957195) (lf 3359063) (lf 134153707094086) (lf 1140957195)) (node (lf 97318524526761) (lf 810734797835190288) (lf 97318524526761) (lf 97318524526761)) (node (lf 135804116164807) (lf 7379517383576880857140) (lf 135804116164807) (lf 135804116164807)) (node (lf 16175145137) (lf 1130531063107223622) (lf 16175145137) (lf 16175145137))) (node (node (lf 47832446984199) (lf 136350381572163) (lf 47832446984199) (lf 47832446984199)) (node (lf 35737953558581) (lf 16912449552) (lf 35737953558581) (lf 35737953558581)) (node (lf 193520556802128) (lf 1080973869248479296) (lf 193520556802128) (lf 193520556802128)) (node (lf 136905775538359) (lf 8707908112678497615880) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 125905692598437) (lf 810742501865848876) (lf 125905692598437) (lf 125905692598437)) (node (lf 680003) (lf 6715425583125804515368) (lf 680003) (lf 680003)) (node (lf 16577847527) (lf 8855446078252865290324) (lf 16577847527) (lf 16577847527)) (node (lf 9408965512754617893054) (lf 1098975076034707476) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1006706695) (lf 3359023) (lf 134152230699064) (lf 1006706695)) (node (lf 11068532865973856059428) (lf 14227767331) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1071978771065159878) (lf 131952938975276) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 69826572574823) (lf 1130511269750145062) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 25840603750407) (lf 3539297) (lf 135256305746036) (lf 25840603750407)) (node (lf 16308920467) (lf 1144006672784883728) (lf 16308920467) (lf 16308920467)) (node (lf 12765696389844770111562) (lf 9371846808334429126708) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 66528306159669) (lf 16846258284) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 118208171532435) (lf 116559171977232) (lf 118208171532435) (lf 118208171532435)) (node (lf 1414197357230571562) (lf 92369580261406) (lf 1414197357230571562) (lf 1414197357230571562)) (node (lf 1876131) (lf 1008923970718318656) (lf 1876131) (lf 1876131)) (node (lf 9372063017957968232630) (lf 9395699724) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 56628003266567) (lf 1080959579020197934) (lf 56628003266567) (lf 56628003266567)) (node (lf 1026930679425286276) (lf 954855485616947240) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108807751488355205487820840) (lf 1130493675550572552) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3162371) (lf 7305658333195195957270) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 90119) (lf 3178765) (lf 130851950936086) (lf 90119)) (node (lf 31338833174537) (lf 100060054945846) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729796874311) (lf 9150539916047970631720) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835670185) (lf 1130512367516958732) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 22541129293831) (lf 3473729) (lf 1108016362028974190) (lf 22541129293831)) (node (lf 8707709976289488437388) (lf 17046683715) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16309199059) (lf 7379517380278345973806) (lf 16309199059) (lf 16309199059)) (node (lf 17114718439) (lf 138004279984232) (lf 17114718439) (lf 17114718439))) (node (node (lf 1543675923) (lf 3342703) (lf 1543675923) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 1008905279020367888) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8389369941) (lf 109963377180726) (lf 8389369941) (lf 8389369941)) (node (lf 136905641074869) (lf 7305586267904576503816) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 157232243326990) (lf 1080953531370700830) (lf 157232243326990) (lf 157232243326990)) (node (lf 532541) (lf 1116979577060065310) (lf 532541) (lf 532541)) (node (lf 7852564517) (lf 9371900862525073948744) (lf 7852564517) (lf 7852564517)) (node (lf 1024123) (lf 936845489046421518) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1335435) (lf 3326231) (lf 127554355527716) (lf 1335435)) (node (lf 128104447402121) (lf 1135014320695902262) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912455598217) (lf 810742495222071340) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943819) (lf 1130531059349127182) (lf 16040943819) (lf 16040943819))) (node (node (lf 1138699) (lf 3457353) (lf 114362363281476) (lf 1138699)) (node (lf 96218744414351) (lf 1144037461594194016) (lf 96218744414351) (lf 96218744414351)) (node (lf 990909030104334484) (lf 136351119769646) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16175194345) (lf 1130517868833275972) (lf 16175194345) (lf 16175194345))) (node (node (lf 117110136283283) (lf 3441021) (lf 117110136283283) (lf 117110136283283)) (node (lf 135801968418983) (lf 138546787123216) (lf 135801968418983) (lf 135801968418983)) (node (lf 17114603743) (lf 8855401025763917086774) (lf 17114603743) (lf 17114603743)) (node (lf 66528440148023) (lf 7674728314962298044424) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1368227) (lf 954855490918711336) (lf 1368227) (lf 1368227)) (node (lf 17114325167) (lf 9372080983420424912926) (lf 17114325167) (lf 17114325167)) (node (lf 7047274567) (lf 138552827412566) (lf 7047274567) (lf 7047274567)) (node (lf 16980484285) (lf 127552879132686) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 9463472261) (lf 3326245) (lf 114360350015526) (lf 9463472261)) (node (lf 11745468587) (lf 136350381572160) (lf 11745468587) (lf 11745468587)) (node (lf 16040730823) (lf 1080958476085624876) (lf 16040730823) (lf 16040730823)) (node (lf 132507057823917) (lf 747687708499165220) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3020005381) (lf 3539287) (lf 130855843250256) (lf 3020005381)) (node (lf 97318457409704) (lf 954849988058529808) (lf 97318457409704) (lf 97318457409704)) (node (lf 135804116066455) (lf 900818886352961588) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986913395) (lf 13959913552) (lf 7986913395) (lf 7986913395))) (node (node (lf 10256777044238822162438) (lf 98959536447504) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 66524816023607) (lf 1117009263874179088) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101305041) (lf 14227767360) (lf 15101305041) (lf 15101305041)) (node (lf 136905775440087) (lf 7231790286609372577804) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 125906229502117) (lf 11544059948) (lf 125906229502117) (lf 125906229502117)) (node (lf 1728707) (lf 7822230227550390878248) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 9372062998708729348180) (lf 16577781927) (lf 16577781927)) (node (lf 17114800369) (lf 108861583835156) (lf 17114800369) (lf 17114800369)))) (node (node (node (lf 1543626759) (lf 3309875) (lf 1098987172541661254) (lf 1543626759)) (node (lf 97318390292645) (lf 14362632278) (lf 97318390292645) (lf 97318390292645)) (node (lf 1071978771065127054) (lf 8265096202707324796972) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 69826438291503) (lf 16845684774) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 96217938911371) (lf 3309923) (lf 96217938911371) (lf 96217938911371)) (node (lf 64324987412501) (lf 1008900880973791248) (lf 64324987412501) (lf 64324987412501)) (node (lf 2056413) (lf 131953475846196) (lf 2056413) (lf 2056413)) (node (lf 68727597867093) (lf 16846340214) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 118209782210711) (lf 123156241842192) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548443) (lf 94568603549726) (lf 1548443) (lf 1548443)) (node (lf 1892515) (lf 1117015860944044096) (lf 1892515) (lf 1892515)) (node (lf 2039929) (lf 8560226075896518934540) (lf 2039929) (lf 2039929))) (node (node (lf 88859811120685952352403462) (lf 98966985769012) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027664485213765386246) (lf 1144006672785080360) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 108807751488355205353373736) (lf 85221278416904) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3227907) (lf 891809493309505558) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 548883) (lf 3408145) (lf 96768029556772) (lf 548883)) (node (lf 57728185999397) (lf 12214362166) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535120437257) (lf 9150593959243499175976) (lf 44535120437257) (lf 44535120437257)) (node (lf 9150634525732254580904) (lf 16845471756) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 79791760605864921497911300) (lf 3178821) (lf 1044949469739221048) (lf 79791760605864921497911300)) (node (lf 61026049777679) (lf 1117009266760155220) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309182611) (lf 9150404811357684154414) (lf 16309182611) (lf 16309182611)) (node (lf 9372026984762366017710) (lf 138005219508342) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14161207443) (lf 3211639) (lf 14161207443) (lf 14161207443)) (node (lf 31339772698647) (lf 100059853537296) (lf 31339772698647) (lf 31339772698647)) (node (lf 16980386013) (lf 9298059833138968330294) (lf 16980386013) (lf 16980386013)) (node (lf 134705544077493) (lf 7305658325498614562824) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10671546511) (lf 1135014319085289502) (lf 10671546511) (lf 10671546511)) (node (lf 8389107765) (lf 116558836432926) (lf 8389107765) (lf 8389107765)) (node (lf 15638241477) (lf 9371954905720602493000) (lf 15638241477) (lf 15638241477)) (node (lf 2089211) (lf 891790796243009550) (lf 2089211) (lf 2089211)))) (node (node (node (lf 7158066364012550996100) (lf 3473693) (lf 135250937036836) (lf 7158066364012550996100)) (node (lf 128104984289417) (lf 109962102112320) (lf 128104984289417) (lf 128104984289417)) (node (lf 936859236700815496) (lf 8264952087519248678956) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 68727060930667) (lf 16845537300) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5033287691) (lf 3342667) (lf 130855037943876) (lf 5033287691)) (node (lf 131404458746023) (lf 1144046257687216240) (lf 131404458746023) (lf 131404458746023)) (node (lf 1098999269653250196) (lf 8855446057362144362542) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16175194289) (lf 1130531062973005892) (lf 16175194289) (lf 16175194289))) (node (node (lf 117110136283269) (lf 3383707) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802505322647) (lf 1080973869248479248) (lf 135802505322647) (lf 135802505322647)) (node (lf 2089183) (lf 9298167919530025418806) (lf 2089183) (lf 2089183)) (node (lf 69826975031351) (lf 114358336749576) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 29140078370853) (lf 1080956277062393896) (lf 29140078370853) (lf 29140078370853)) (node (lf 175926223011896) (lf 94569274638376) (lf 175926223011896) (lf 175926223011896)) (node (lf 7449927719) (lf 138553498501216) (lf 7449927719) (lf 7449927719)) (node (lf 1720444884832141422) (lf 135249460641806) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 10000375941) (lf 3309863) (lf 134151559610406) (lf 10000375941)) (node (lf 15772016811) (lf 139648916504640) (lf 15772016811) (lf 15772016811)) (node (lf 16040730767) (lf 7822320301741961707564) (lf 16040730767) (lf 16040730767)) (node (lf 9298240007368016167084) (lf 11007123492) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 94567463469188) (lf 3539291) (lf 8781695128555888640080) (lf 94567463469188)) (node (lf 1466419) (lf 810740295393411088) (lf 1466419) (lf 1466419)) (node (lf 1108003719927611542) (lf 1080962874132135988) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16443662547) (lf 1130531063778312272) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429642899) (lf 10939269136) (lf 14429642899) (lf 14429642899)) (node (lf 66524279119913) (lf 1135030259721961488) (lf 66524279119913) (lf 66524279119913)) (node (lf 876647) (lf 16643981376) (lf 876647) (lf 876647)) (node (lf 140204310421687) (lf 96766418944012) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 8412526040113757855906) (lf 1116987276527599660) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926681115941660810297348) (lf 819747495453573160) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642343) (lf 9298276029010826690656) (lf 66528037642343) (lf 66528037642343)) (node (lf 16980582625) (lf 9002947938064399990804) (lf 16980582625) (lf 16980582625)))) (node (node (node (lf 4764917767) (lf 3424567) (lf 1071971072335528016) (lf 4764917767)) (node (lf 103915728511141) (lf 15033172035) (lf 103915728511141) (lf 103915728511141)) (node (lf 53331750363153) (lf 9371900847131911159852) (lf 53331750363153) (lf 53331750363153)) (node (lf 13503584177088541540398) (lf 1130534359494672422) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 10671480967) (lf 3228009) (lf 10671480967) (lf 10671480967)) (node (lf 64324987297813) (lf 900815587817930768) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056415) (lf 8265096207105371308084) (lf 2056415) (lf 2056415)) (node (lf 68727329300533) (lf 1130538761970434152) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1237129) (lf 138549404860432) (lf 1237129) (lf 1237129)) (node (lf 1564827) (lf 810734798640676894) (lf 1564827) (lf 1564827)) (node (lf 1990851) (lf 1135039055815114816) (lf 1990851) (lf 1990851)) (node (lf 66528306077753) (lf 135249326424076) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 127005875314855) (lf 12080144436) (lf 127005875314855) (lf 127005875314855)) (node (lf 14430052551) (lf 8855337967672552390696) (lf 14430052551) (lf 14430052551)) (node (lf 136904835915977) (lf 936833943771676680) (lf 136904835915977) (lf 136904835915977)) (node (lf 3318163) (lf 891795194289520662) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3178773) (lf 1098975077108449316) (lf 1204357)) (node (lf 10920940896786378440740) (lf 1008906378532012067) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 12101532530700077023240) (lf 9372026945722454507560) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7449976939) (lf 1130538755796418572) (lf 7449976939) (lf 7449976939))) (node (node (lf 11342520455) (lf 3293509) (lf 15570108472) (lf 11342520455)) (node (lf 1360147563759845390) (lf 1117010366271782998) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 12544308438262509879364) (lf 1008901980485582894) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 62129856913489) (lf 1269816) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3556941843) (lf 3424633) (lf 3556941843) (lf 3556941843)) (node (lf 65424633258023) (lf 1080963973643681808) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510338135) (lf 123157516910646) (lf 6510338135) (lf 6510338135)) (node (lf 9150688575524852891828) (lf 936845488643768328) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1843359) (lf 810740302842593320) (lf 1843359) (lf 1843359)) (node (lf 12685058221) (lf 136350046027806) (lf 12685058221) (lf 12685058221)) (node (lf 15906676901) (lf 123159530176596) (lf 15906676901) (lf 15906676901)) (node (lf 68727329366109) (lf 107761669537806) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 2483101701) (lf 3408159) (lf 1044931881714122790) (lf 2483101701)) (node (lf 1044928033423917192) (lf 548928) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1044949476249731208) (lf 7379517379178834346028) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 13429788193594314408036) (lf 138000521674774) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11476787339) (lf 3375445) (lf 8707800060372300988486) (lf 11476787339)) (node (lf 8781442908838841073806) (lf 1144052854756982908) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 65426780905495) (lf 9298276001523035996206) (lf 65426780905495) (lf 65426780905495)) (node (lf 16175177937) (lf 1130538759554515012) (lf 16175177937) (lf 16175177937))) (node (node (lf 47832446984211) (lf 3506559) (lf 47832446984211) (lf 47832446984211)) (node (lf 1107989974220161174) (lf 14362001424) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1585320401457348688) (lf 9298276005921082507318) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 113038991888536552793096246) (lf 127552476479496) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 88255274414891845003001860) (lf 1134999476013858856) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1597507) (lf 7379481348182792060968) (lf 1597507) (lf 1597507)) (node (lf 16040927463) (lf 139654083887216) (lf 16040927463) (lf 16040927463)) (node (lf 17114783983) (lf 882802293920530452) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 13221666949) (lf 3309867) (lf 1441848) (lf 13221666949)) (node (lf 59926403964965) (lf 13423370312) (lf 59926403964965) (lf 59926403964965)) (node (lf 16040845511) (lf 9371846803936382615596) (lf 16040845511) (lf 16040845511)) (node (lf 1135039063399366828) (lf 1130537657895387172) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 17043571204107) (lf 3440993) (lf 134155988795496) (lf 17043571204107)) (node (lf 12148170899) (lf 11274616848) (lf 12148170899) (lf 12148170899)) (node (lf 761939) (lf 8265042163909842763828) (lf 761939) (lf 761939)) (node (lf 16309182643) (lf 1130538760359821392) (lf 16309182643) (lf 16309182643))) (node (node (lf 12282159239) (lf 1335312) (lf 12282159239) (lf 12282159239)) (node (lf 11511308769138242404392) (lf 1144050653250650128) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1892581) (lf 1080980466318344256) (lf 1892581) (lf 1892581)) (node (lf 140204310192311) (lf 1062946278478807052) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1368103) (lf 95668450885678) (lf 1368103) (lf 1368103)) (node (lf 125907571875973) (lf 9150404808059149271080) (lf 125907571875973) (lf 125907571875973)) (node (lf 66528037642281) (lf 698136016694919176) (lf 66528037642281) (lf 66528037642281)) (node (lf 139654890193120) (lf 134150351650836) (lf 139654890193120) (lf 139654890193120)))) (node (node (node (lf 11208302727) (lf 3359035) (lf 15839133804) (lf 11208302727)) (node (lf 103915460010125) (lf 16107724912) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101206729) (lf 9298167914032467279916) (lf 15101206729) (lf 15101206729)) (node (lf 16175194343) (lf 11812167736) (lf 16175194343) (lf 16175194343))) (node (node (lf 9346855575561) (lf 3178861) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702322573477) (lf 1116988373152940048) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728667) (lf 9298239976024551850036) (lf 1728667) (lf 1728667)) (node (lf 139104664576213) (lf 792710509358055432) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1269907) (lf 810737553727979550) (lf 1269907) (lf 1269907)) (node (lf 2056371) (lf 9150395795362336374814) (lf 2056371) (lf 2056371)) (node (lf 7315726437) (lf 123158724870216) (lf 7315726437) (lf 7315726437)) (node (lf 1693419988264484920) (lf 7305649321597894688782) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 8486322024707362447522) (lf 1008905283517022260) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15503909063) (lf 117659019165736) (lf 15503909063) (lf 15503909063)) (node (lf 132506789388489) (lf 16845438984) (lf 132506789388489) (lf 132506789388489)) (node (lf 3449251) (lf 108861718052886) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 155653) (lf 3211529) (lf 114359276273686) (lf 155653)) (node (lf 31338833174565) (lf 1144013272338382900) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535120453701) (lf 139649252048936) (lf 44535120453701) (lf 44535120453701)) (node (lf 136905372803273) (lf 1130538755527983112) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13355901063) (lf 3375425) (lf 1071984266475061352) (lf 13355901063)) (node (lf 8707655931444491223180) (lf 16912449603) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728595) (lf 98967723868206) (lf 1728595) (lf 1728595)) (node (lf 17114718443) (lf 1441947) (lf 17114718443) (lf 17114718443))) (node (node (lf 1225023080250851340) (lf 3211631) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1098981675319574692) (lf 900818886352863248) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6510321749) (lf 1080963973643763766) (lf 6510321749) (lf 6510321749)) (node (lf 139104933028021) (lf 639585917635510280) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 156136825651212) (lf 13087522846) (lf 156136825651212) (lf 156136825651212)) (node (lf 1548349) (lf 9297978755151535980574) (lf 1548349) (lf 1548349)) (node (lf 7315693637) (lf 8265096218100487585864) (lf 7315693637) (lf 7315693637)) (node (lf 16712114409) (lf 96766553161742) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 1335431) (lf 3211543) (lf 114360215797796) (lf 1335431)) (node (lf 128104447402149) (lf 1116999922186387510) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912455614601) (lf 8264925065921484406828) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040960235) (lf 936833944174329870) (lf 16040960235) (lf 16040960235))) (node (node (lf 110512261111941) (lf 3293511) (lf 1071984262045827128) (lf 110512261111941)) (node (lf 105015240155279) (lf 1117015863829921888) (lf 105015240155279) (lf 105015240155279)) (node (lf 121510330671253) (lf 117659421818926) (lf 121510330671253) (lf 121510330671253)) (node (lf 1657386792527921232) (lf 138005219033144) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 10182981059645083369476) (lf 3375485) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11437512781245968695318) (lf 116553870213136) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 8523603999) (lf 8265096208204882935862) (lf 8523603999) (lf 8523603999)) (node (lf 69827109511271) (lf 1098975075229401096) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 352291) (lf 11274616867) (lf 352291) (lf 352291)) (node (lf 12819292319) (lf 9298122870339612098590) (lf 12819292319) (lf 12819292319)) (node (lf 1892455) (lf 123159664394326) (lf 1892455) (lf 1892455)) (node (lf 114852565098911132447113276) (lf 114358739402766) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 2483200005) (lf 3195173) (lf 1098969576328593446) (lf 2483200005)) (node (lf 3154468875) (lf 123156241842240) (lf 3154468875) (lf 3154468875)) (node (lf 14027415751) (lf 11543248940) (lf 14027415751) (lf 14027415751)) (node (lf 132507057873069) (lf 1130531059885998102) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3020005387) (lf 3408215) (lf 135253218738246) (lf 3020005387)) (node (lf 132503030849709) (lf 86865713807376) (lf 132503030849709) (lf 132503030849709)) (node (lf 118211661586583) (lf 100067638165556) (lf 118211661586583) (lf 118211661586583)) (node (lf 132506789224625) (lf 1130533262130511942) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10256632915856606773254) (lf 92369915805712) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 31339772813353) (lf 17046683664) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101321425) (lf 1117002666804314176) (lf 15101321425) (lf 15101321425)) (node (lf 140204444672231) (lf 792711609138135052) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 99517145063557) (lf 819749701120606252) (lf 99517145063557) (lf 99517145063557)) (node (lf 1614019) (lf 810740296198815784) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 9150593983432754987092) (lf 16040911047) (lf 16040911047)) (node (lf 17114833145) (lf 936830091722686484) (lf 17114833145) (lf 17114833145)))) (node (node (node (lf 1543577607) (lf 3408175) (lf 135251742343224) (lf 1543577607)) (node (lf 11068532857727317475340) (lf 14227767363) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 999913480043151502) (lf 136350985551916) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 62129856897071) (lf 1130512369261789222) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 9961448974183116652550) (lf 3162467) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8929043885775664726162) (lf 810742494416699408) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1827037) (lf 116560312827956) (lf 1827037) (lf 1827037)) (node (lf 68727329415253) (lf 15973179502) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 118209782145171) (lf 116553870237712) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564861) (lf 8855193846986918133790) (lf 1564861) (lf 1564861)) (node (lf 1925351) (lf 1080981565829988416) (lf 1925351) (lf 1925351)) (node (lf 9150697582724241866934) (lf 107761535320076) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 88858040197222780681601030) (lf 1135002774548742190) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412670170696942895236) (lf 1008898681950699560) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108807456308923179341512744) (lf 747682759421771784) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3187075) (lf 7674593214670058078230) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 155655) (lf 3244303) (lf 134150485868566) (lf 155655)) (node (lf 57728185999399) (lf 900819991971561526) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535120453641) (lf 9298113868637915480104) (lf 44535120453641) (lf 44535120453641)) (node (lf 9150666052579048063176) (lf 936833944040112140) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 40133315338247) (lf 3506497) (lf 13153894456) (lf 40133315338247)) (node (lf 1433647) (lf 17047249022) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 100067235512366) (lf 14295916691) (lf 14295916691)) (node (lf 140203773452463) (lf 138004548419692) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3422724115) (lf 3375473) (lf 3422724115) (lf 3422724115)) (node (lf 1098981675319459988) (lf 1116991671687872528) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 761941) (lf 8265042165009354391606) (lf 761941) (lf 761941)) (node (lf 139104664461525) (lf 792723703497785352) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 157236471259158) (lf 1116979577059827742) (lf 157236471259158) (lf 157236471259158)) (node (lf 8389140541) (lf 109961766567966) (lf 8389140541) (lf 8389140541)) (node (lf 6778560549) (lf 8265105225299742343240) (lf 6778560549) (lf 6778560549)) (node (lf 1040507) (lf 11812323342) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1597579) (lf 3375389) (lf 129753378816036) (lf 1597579)) (node (lf 97318121808009) (lf 1144014371850010678) (lf 97318121808009) (lf 97318121808009)) (node (lf 128106595131529) (lf 7379508371979579588652) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943787) (lf 1130533258372415502) (lf 16040943787) (lf 16040943787))) (node (node (lf 1006739467) (lf 3162443) (lf 8707800059272789360708) (lf 1006739467)) (node (lf 131403384971431) (lf 1117024657037197347) (lf 131403384971431) (lf 131403384971431)) (node (lf 1098999269653364884) (lf 138550143057966) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 132507192074449) (lf 13154607172) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12147925125) (lf 3506557) (lf 12147925125) (lf 12147925125)) (node (lf 135801968418967) (lf 139646432968720) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827031) (lf 9371909859828724056118) (lf 1827031) (lf 1827031)) (node (lf 69826975260759) (lf 107761266884616) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1400995) (lf 1008898681950724136) (lf 1400995) (lf 1400995)) (node (lf 17114325151) (lf 6641602578033813061672) (lf 17114325151) (lf 17114325151)) (node (lf 7047274535) (lf 139652339056726) (lf 7047274535) (lf 7047274535)) (node (lf 9335178535360133824700) (lf 129751902421006) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 10000343173) (lf 3162407) (lf 8560226090190170095654) (lf 10000343173)) (node (lf 11611234443) (lf 136347495456832) (lf 11611234443) (lf 11611234443)) (node (lf 14027382927) (lf 1116987273641459756) (lf 14027382927) (lf 14027382927)) (node (lf 139104396091565) (lf 1130494776941264932) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9887652990688889487364) (lf 3359067) (lf 134154378182736) (lf 9887652990688889487364)) (node (lf 131953275027628) (lf 1116979577059786768) (lf 131953275027628) (lf 131953275027628)) (node (lf 1108007568553951430) (lf 12080119860) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7986896947) (lf 13959651408) (lf 7986896947) (lf 7986896947))) (node (node (lf 10256777044239291965446) (lf 98966985670672) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 66524279136297) (lf 1135023662652096528) (lf 66524279136297) (lf 66524279136297)) (node (lf 1843421) (lf 14362001472) (lf 1843421) (lf 1843421)) (node (lf 136905775440055) (lf 82472767504396) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 125905692565637) (lf 963864889196724268) (lf 125905692565637) (lf 125905692565637)) (node (lf 1613893) (lf 8264952085320225423400) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 9372081013107238862932) (lf 15503777959) (lf 15503777959)) (node (lf 17114800353) (lf 114359142055956) (lf 17114800353) (lf 17114800353)))) (node (node (node (lf 2617368583) (lf 3424565) (lf 13960085584) (lf 2617368583)) (node (lf 97318390292621) (lf 14362001475) (lf 97318390292621) (lf 97318390292621)) (node (lf 1071978770662473870) (lf 8855392013067104190508) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 13503584177088541573222) (lf 1044926383417786406) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 10671480971) (lf 3342691) (lf 10671480971) (lf 10671480971)) (node (lf 31339638464533) (lf 1116987273641295888) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810587) (lf 136351522422836) (lf 1810587) (lf 1810587)) (node (lf 68727597867061) (lf 1130533264412213352) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7896026205551422750854) (lf 123158389325840) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056381) (lf 8264916051025648255006) (lf 2056381) (lf 2056381)) (node (lf 1990891) (lf 1135030259721961536) (lf 1990891) (lf 1990891)) (node (lf 66528440393833) (lf 9076734909961325903884) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 100617059377319) (lf 98960543318068) (lf 100617059377319) (lf 100617059377319)) (node (lf 12027736542807803314182) (lf 109962437656616) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 136905372803303) (lf 137997836550152) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260675) (lf 936845489583292438) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457297) (lf 11812503588) (lf 77978150488493595035746308)) (node (lf 57727112224777) (lf 963870386754863158) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 9371954888128416448552) (lf 57729259970569) (lf 57729259970569)) (node (lf 9150666052579047833768) (lf 1130531059214909452) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 9740205152082650513412) (lf 3195205) (lf 1062963868517138488) (lf 9740205152082650513412)) (node (lf 1360112928808026126) (lf 1135023665269669972) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 8929188018558074372242) (lf 9371765740242601426990) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1974385) (lf 138001863180344) (lf 1974385) (lf 1974385))) (node (node (lf 14161436819) (lf 3252619) (lf 14161436819) (lf 14161436819)) (node (lf 65424767508519) (lf 12214255632) (lf 65424767508519) (lf 65424767508519)) (node (lf 16980353237) (lf 9371846809433940754486) (lf 16980353237) (lf 16980353237)) (node (lf 9298276040563618513108) (lf 7674593206973476683784) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12819095703) (lf 1144021518340046878) (lf 12819095703) (lf 12819095703)) (node (lf 499757) (lf 117658348077086) (lf 499757) (lf 499757)) (node (lf 15638241445) (lf 9298239987019668127816) (lf 15638241445) (lf 15638241445)) (node (lf 2056435) (lf 936826793187803150) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1089541) (lf 3490077) (lf 96768163774502) (lf 1089541)) (node (lf 792726454291169416) (lf 109955995164736) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8560226109437932765320) (lf 9297969755648862617644) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68727060930661) (lf 1130537656821645332) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9597722763) (lf 3178833) (lf 134153572876356) (lf 9597722763)) (node (lf 131403384938639) (lf 1135043456478969976) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 9150593962542034059310) (lf 1761367) (lf 1761367)) (node (lf 132507191877809) (lf 1130533261996294212) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 954862087049461892) (lf 3408255) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135801968320663) (lf 1135017065582231568) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826975) (lf 9371954895824997842998) (lf 1826975) (lf 1826975)) (node (lf 65427854778423) (lf 8560226073697495678984) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 55528894308389) (lf 1080971124227833896) (lf 55528894308389) (lf 55528894308389)) (node (lf 175926223011896) (lf 8264916056523206393896) (lf 175926223011896) (lf 175926223011896)) (node (lf 7986798663) (lf 139653010145376) (lf 7986798663) (lf 7986798663)) (node (lf 1720444884832141406) (lf 90169885884436) (lf 1720444884832141406) (lf 1720444884832141406)))) (node (node (node (lf 11074117765) (lf 3326247) (lf 107763951239224) (lf 11074117765)) (node (lf 15771984011) (lf 139646432993344) (lf 15771984011) (lf 15771984011)) (node (lf 16040681671) (lf 8265042159511796252716) (lf 16040681671) (lf 16040681671)) (node (lf 1080994218402152620) (lf 16845668388) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 11543879818) (lf 3318163) (lf 9076870055333542608976) (lf 11543879818)) (node (lf 3691421747) (lf 819747494782369808) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568553853078) (lf 1116991671687970868) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16443662515) (lf 1130533262801600592) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671546503) (lf 109955994902544) (lf 10671546503) (lf 10671546503)) (node (lf 66524816023593) (lf 1144037459110920208) (lf 66524816023593) (lf 66524816023593)) (node (lf 942183) (lf 16912449600) (lf 942183) (lf 942183)) (node (lf 135805995245751) (lf 936845488912203788) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 8412490009117514285188) (lf 1135001675037114412) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953940565910645915652) (lf 100066832859176) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 57731273269289) (lf 9372081019704308629600) (lf 57731273269289) (lf 57731273269289)) (node (lf 16980517089) (lf 127553281785876) (lf 16980517089) (lf 16980517089)))) (node (node (node (lf 4765048839) (lf 3178809) (lf 1098992670099800144) (lf 4765048839)) (node (lf 97318390243469) (lf 15033983072) (lf 97318390243469) (lf 97318390243469)) (node (lf 62127843385361) (lf 8265105209906579554348) (lf 62127843385361) (lf 62127843385361)) (node (lf 13503584176538450182190) (lf 1130537658029604902) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 11745222791) (lf 3260777) (lf 11745222791) (lf 11745222791)) (node (lf 93089501971846011145191444) (lf 11677319184) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1826971) (lf 9150593965840568942644) (lf 1826971) (lf 1826971)) (node (lf 68727329169461) (lf 1130537662727225452) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1220745) (lf 138546787147792) (lf 1220745) (lf 1220745)) (node (lf 2056383) (lf 7379508364282998194206) (lf 2056383) (lf 2056383)) (node (lf 1990819) (lf 1135043453861691456) (lf 1990819) (lf 1990819)) (node (lf 1693419988264583272) (lf 7305586271203111387150) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 100617059360903) (lf 954862087988478004) (lf 100617059360903) (lf 100617059360903)) (node (lf 15503794375) (lf 9150485872852442087464) (lf 15503794375) (lf 15503794375)) (node (lf 136904835915945) (lf 1130517864806744072) (lf 136904835915945) (lf 136904835915945)) (node (lf 3326211) (lf 10066788374) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335429) (lf 3195157) (lf 936838887815708708) (lf 1335429)) (node (lf 10920940896786378440712) (lf 1008906383028650038) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 114912455614661) (lf 9298275998224501112872) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315742795) (lf 96767426281486) (lf 7315742795) (lf 7315742795))) (node (node (lf 13490004103) (lf 3342661) (lf 15972810808) (lf 13490004103)) (node (lf 97318524510375) (lf 1135024764781297750) (lf 97318524510375) (lf 97318524510375)) (node (lf 12544308438262509879316) (lf 109962840309806) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 62129722695761) (lf 2056248) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5704425491) (lf 3449251) (lf 5704425491) (lf 5704425491)) (node (lf 65424633258007) (lf 1116992771199516688) (lf 65424633258007) (lf 65424633258007)) (node (lf 8523620447) (lf 131953610063926) (lf 8523620447) (lf 8523620447)) (node (lf 9298262528114529304756) (lf 11812274184) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1835166) (lf 819747502097350696) (lf 1835166) (lf 1835166)) (node (lf 16980091061) (lf 138549069316126) (lf 16980091061) (lf 16980091061)) (node (lf 16443547845) (lf 131955623329876) (lf 16443547845) (lf 16443547845)) (node (lf 68727329366077) (lf 108861181181966) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 4630585349) (lf 3440927) (lf 1098975077242667046) (lf 4630585349)) (node (lf 1044931881915957384) (lf 1597504) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1486246156182241290) (lf 100067101294636) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 110016824881924623630630956) (lf 1130511268676403222) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13624270987) (lf 3391829) (lf 127556637229126) (lf 13624270987)) (node (lf 8781505959783715651726) (lf 1144052852273938499) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12618104422856248672326) (lf 9372062977818008420398) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16175177905) (lf 13288824902) (lf 16175177905) (lf 16175177905))) (node (node (lf 30238650327047) (lf 3539327) (lf 30238650327047) (lf 30238650327047)) (node (lf 1107986125593821334) (lf 15033171984) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 193520556818524) (lf 13422362688) (lf 193520556818524) (lf 193520556818524)) (node (lf 113039213253971785714155574) (lf 129751499767816) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 88255274414894044026257412) (lf 1134999473396146216) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 565315) (lf 95668786282536) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 138555109113976) (lf 16577798375) (lf 16577798375)) (node (lf 17114783967) (lf 11812372500) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 13221798021) (lf 3326251) (lf 127555160834104) (lf 13221798021)) (node (lf 59926403964941) (lf 963880284506996808) (lf 59926403964941) (lf 59926403964941)) (node (lf 14966907023) (lf 116559775957036) (lf 14966907023) (lf 14966907023)) (node (lf 1957999) (lf 138000521805862) (lf 1957999) (lf 1957999))) (node (node (lf 17043571204103) (lf 3473761) (lf 135255500439656) (lf 17043571204103)) (node (lf 16308936883) (lf 1008898681950502928) (lf 16308936883) (lf 16308936883)) (node (lf 1007709) (lf 8855337974269622157364) (lf 1007709) (lf 1007709)) (node (lf 9224480056519836713138) (lf 15570526312) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14429642887) (lf 548880) (lf 14429642887) (lf 14429642887)) (node (lf 499755) (lf 1144052852273938448) (lf 499755) (lf 499755)) (node (lf 1925349) (lf 1117009263874179136) (lf 1925349) (lf 1925349)) (node (lf 135805189939383) (lf 1071953477733564428) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 30239724216359) (lf 11678277678) (lf 30239724216359) (lf 30239724216359)) (node (lf 125908377182341) (lf 9297978760649094119464) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129453998121) (lf 1130481580922486792) (lf 62129453998121) (lf 62129453998121)) (node (lf 139654890127584) (lf 7305649325995941199894) (lf 139654890127584) (lf 139654890127584)))) (node (node (node (lf 13355786375) (lf 3391803) (lf 15973351534) (lf 13355786375)) (node (lf 130304812884133) (lf 16644333688) (lf 130304812884133) (lf 130304812884133)) (node (lf 16174948553) (lf 9371954890327439704108) (lf 16174948553) (lf 16174948553)) (node (lf 132507192058031) (lf 16845766712) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 44531361898509) (lf 3195245) (lf 44531361898509) (lf 44531361898509)) (node (lf 103915996881045) (lf 1135002771930857488) (lf 103915996881045) (lf 103915996881045)) (node (lf 2056395) (lf 900819985864589366) (lf 2056395) (lf 2056395)) (node (lf 139104664576181) (lf 630578718380752904) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1269899) (lf 819744752982736926) (lf 1269899) (lf 1269899)) (node (lf 1400987) (lf 9297969747952281223198) (lf 1400987) (lf 1400987)) (node (lf 7852597349) (lf 131954818023496) (lf 7852597349) (lf 7852597349)) (node (lf 1693419988130267192) (lf 90169483231246) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 8486285992611741450374) (lf 1008913530995081268) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14430036103) (lf 123156577386536) (lf 14430036103) (lf 14430036103)) (node (lf 132506789388457) (lf 1044920334828765192) (lf 132506789388457) (lf 132506789388457)) (node (lf 3482023) (lf 8560181045397803286550) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 286725) (lf 3293449) (lf 127553416003606) (lf 286725)) (node (lf 22542605918217) (lf 1144013269854871604) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259987013) (lf 8265096200508301541416) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905372803241) (lf 698136016963354636) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 13356032135) (lf 3408193) (lf 1071986465498316908) (lf 13356032135)) (node (lf 8707709976289488486540) (lf 16913031292) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5839167571) (lf 8264952088618760306734) (lf 5839167571) (lf 5839167571)) (node (lf 140203773485231) (lf 2056368) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1225023080250851336) (lf 3285391) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1098981675319574676) (lf 12080021520) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8389402717) (lf 1116992771199598646) (lf 8389402717) (lf 8389402717)) (node (lf 136905641205973) (lf 9076437670186895654920) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1279072875734794252) (lf 963859941058854942) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 4362575925) (lf 10603724830) (lf 4362575925) (lf 4362575925)) (node (lf 7315693605) (lf 8855392028460266979400) (lf 7315693605) (lf 7315693605)) (node (lf 136905708437736) (lf 882802293517877262) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 1597575) (lf 3277079) (lf 8560226089090658467876) (lf 1597575)) (node (lf 97318121824393) (lf 1135007172595253302) (lf 97318121824393) (lf 97318121824393)) (node (lf 128106595147913) (lf 9297942734051098345516) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726091) (lf 16845488142) (lf 15906726091) (lf 15906726091))) (node (node (lf 13490266249) (lf 3342663) (lf 1071986461069115448) (lf 13490266249)) (node (lf 131404458762415) (lf 1117015865977405536) (lf 131404458762415) (lf 131404458762415)) (node (lf 134704470204565) (lf 123156980039726) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107241) (lf 1130512371275055172) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12147925139) (lf 3391869) (lf 12147925139) (lf 12147925139)) (node (lf 11437512781245968597014) (lf 123151745286160) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 15101321431) (lf 9298113876334496874550) (lf 15101321431) (lf 15101321431)) (node (lf 69827109511255) (lf 936823494652919816) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 417827) (lf 11275624488) (lf 417827) (lf 417827)) (node (lf 17114325175) (lf 9298167906335885885470) (lf 17114325175) (lf 17114325175)) (node (lf 7449944167) (lf 131955757547606) (lf 7449944167) (lf 7449944167)) (node (lf 16980549869) (lf 8560226076996030562318) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 4630683653) (lf 3227941) (lf 107763280150566) (lf 4630683653)) (node (lf 7181033515) (lf 131952334995520) (lf 7181033515) (lf 7181033515)) (node (lf 14027415695) (lf 954857684640202796) (lf 14027415695) (lf 14027415695)) (node (lf 139104127639725) (lf 1130537656955863062) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1140957189) (lf 3424599) (lf 127557308317776) (lf 1140957189)) (node (lf 132503030849705) (lf 900806791724777488) (lf 132503030849705) (lf 132503030849705)) (node (lf 135804116164759) (lf 8264961099116549947444) (lf 135804116164759) (lf 135804116164759)) (node (lf 16174948529) (lf 1130534361642156102) (lf 16174948529) (lf 16174948529))) (node (node (lf 10256777031044682629126) (lf 107213658325008) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 66524279136309) (lf 1008922871206674448) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101321425) (lf 1135017065582231616) (lf 15101321425) (lf 15101321425)) (node (lf 140204444672215) (lf 639588116658765836) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 125906229469349) (lf 94568939257900) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630403) (lf 7379508369780556333096) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 9298167936022699835476) (lf 16040911015) (lf 16040911015)) (node (lf 17114833137) (lf 9932570644) (lf 17114833137) (lf 17114833137)))) (node (node (node (lf 2617319431) (lf 3457327) (lf 13154779204) (lf 2617319431)) (node (lf 11068532865973856059404) (lf 14228676692) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1071971074081079438) (lf 138550008840236) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 69826572574767) (lf 1130517866820010022) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9961448981879765196810) (lf 3195235) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 1482805) (lf 11543085072) (lf 1482805) (lf 1482805)) (node (lf 1810643) (lf 117659824472116) (lf 1810643) (lf 1810643)) (node (lf 68727329415221) (lf 16846274670) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 100615985488007) (lf 117653516083216) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548467) (lf 9150341752166807830558) (lf 1548467) (lf 1548467)) (node (lf 1990887) (lf 1117010363385823296) (lf 1990887) (lf 1990887)) (node (lf 9372063017957162926262) (lf 108861046964236) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 88859811084653856798556166) (lf 1135002771931029550) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1026937276495052932) (lf 1080956277062369320) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108807751456828358694338600) (lf 1130494775062216712) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3195139) (lf 91269531746326) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 286727) (lf 3326223) (lf 792724804888477732) (lf 286727)) (node (lf 57727112241161) (lf 900827140072210486) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259986953) (lf 8265105207707556298792) (lf 57729259986953) (lf 57729259986953)) (node (lf 9150666052579048063144) (lf 1130517865075179532) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 40134926016521) (lf 3522881) (lf 13288128568) (lf 40134926016521)) (node (lf 25841409253391) (lf 1008922877850550356) (lf 25841409253391) (lf 25841409253391)) (node (lf 16309215443) (lf 7896026214343152943150) (lf 16309215443) (lf 16309215443)) (node (lf 16040911023) (lf 138004682637422) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161191059) (lf 3457393) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 1135006070465789968) (lf 1499191) (lf 1499191)) (node (lf 1024093) (lf 8855337975369133785142) (lf 1024093) (lf 1024093)) (node (lf 139104664461493) (lf 90169080578056) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 157236471259150) (lf 1116982328389730334) (lf 157236471259150) (lf 157236471259150)) (node (lf 4094074925) (lf 8855337962174994251806) (lf 4094074925) (lf 4094074925)) (node (lf 15906709733) (lf 9150593976835685220424) (lf 15906709733) (lf 15906709733)) (node (lf 1007731) (lf 1044931880103510030) (lf 1007731) (lf 1007731)))) (node (node (node (lf 1335443) (lf 3391773) (lf 130852890460196) (lf 1335443)) (node (lf 128104984289445) (lf 1144014369366499382) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107132035209) (lf 98967589650476) (lf 128107132035209) (lf 128107132035209)) (node (lf 9224444023324234301610) (lf 1130493676355878932) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2885787659) (lf 3244363) (lf 127556503011396) (lf 2885787659)) (node (lf 131403384971407) (lf 1117024659922944112) (lf 131403384971407) (lf 131403384971407)) (node (lf 1098995421161226388) (lf 139649654702126) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 132507192074417) (lf 13154345028) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14295408773) (lf 3539325) (lf 14295408773) (lf 14295408773)) (node (lf 105015642742935) (lf 13422362640) (lf 105015642742935) (lf 105015642742935)) (node (lf 17114587351) (lf 8855446061760190873654) (lf 17114587351) (lf 17114587351)) (node (lf 69826975260727) (lf 8707745983091911983112) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1466531) (lf 1080956277062172707) (lf 1466531) (lf 1466531)) (node (lf 1144019320927797406) (lf 6715389554328785485864) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 7986864231) (lf 131956428636256) (lf 7986864231) (lf 7986864231)) (node (lf 2089087) (lf 130851414065166) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11074084997) (lf 3211559) (lf 127554489745446) (lf 11074084997)) (node (lf 15772000427) (lf 138549404860480) (lf 15772000427) (lf 15772000427)) (node (lf 16040845521) (lf 1135001672419377196) (lf 16040845521) (lf 16040845521)) (node (lf 139104127590573) (lf 90170355810340) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 94567463469188) (lf 3391835) (lf 135253889826896) (lf 94567463469188)) (node (lf 131953275027624) (lf 1134993975837704208) (lf 131953275027624) (lf 131953275027624)) (node (lf 999917328870719638) (lf 954862082686713908) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7718199347) (lf 16846028880) (lf 7718199347) (lf 7718199347))) (node (node (lf 10671546515) (lf 100066497314832) (lf 10671546515) (lf 10671546515)) (node (lf 35737953542185) (lf 1144030862041055248) (lf 35737953542185) (lf 35737953542185)) (node (lf 1843409) (lf 15033172032) (lf 1843409) (lf 1843409)) (node (lf 136905775308983) (lf 90169349013516) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 125906229436549) (lf 1008900885470511148) (lf 125906229436549) (lf 125906229436549)) (node (lf 11953940565910847266882) (lf 9150395800859894513704) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 9076870068535266164902) (lf 9298167937122211463254) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 17114734817) (lf 8560226080294565445652) (lf 17114734817) (lf 17114734817)))) (node (node (node (lf 4764852231) (lf 3522869) (lf 1044949474571255888) (lf 4764852231)) (node (lf 95119232770189) (lf 14362894422) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 9150539918246993887276) (lf 1712209) (lf 1712209)) (node (lf 13503521126143666995246) (lf 1130531060959739942) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 11745222795) (lf 3178857) (lf 11745222795) (lf 11745222795)) (node (lf 64325255864357) (lf 1135001672419213328) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827027) (lf 138550545711156) (lf 1827027) (lf 1827027)) (node (lf 66528306044981) (lf 1130534363923857512) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1237141) (lf 131952334995472) (lf 1237141) (lf 1237141)) (node (lf 1564851) (lf 9150359766565317345310) (lf 1564851) (lf 1564851)) (node (lf 1925315) (lf 1144037459110920256) (lf 1925315) (lf 1925315)) (node (lf 66528440393785) (lf 127552744914956) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 96218610196615) (lf 900818892459933748) (lf 96218610196615) (lf 96218610196615)) (node (lf 98531217821732469624815622) (lf 7822320299542938452008) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789404873) (lf 1130511267736879112) (lf 132506789404873) (lf 132506789404873)) (node (lf 3285391) (lf 11812388886) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1106053) (lf 3490065) (lf 1044931881579905060) (lf 1106053)) (node (lf 57728185999369) (lf 963870381587324982) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874249) (lf 9150666016837537234984) (lf 57729796874249) (lf 57729796874249)) (node (lf 9150666052578913616040) (lf 1130533258238197772) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 9740205152083120300038) (lf 3227973) (lf 1071971067906097208) (lf 9740205152083120300038)) (node (lf 1360147563759878182) (lf 1080981565829988419) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 1744981) (lf 11677466670) (lf 1744981) (lf 1744981)) (node (lf 62129856946281) (lf 138001997414456) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7748434236364146507923) (lf 3342711) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424767508503) (lf 954863182198259728) (lf 65424767508503) (lf 65424767508503)) (node (lf 138553499295956) (lf 116560447045686) (lf 138553499295956) (lf 138553499295956)) (node (lf 9298276040563618513076) (lf 91268592222216) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12819095695) (lf 774711505823563816) (lf 12819095695) (lf 12819095695)) (node (lf 8389107757) (lf 123155906297886) (lf 8389107757) (lf 8389107757)) (node (lf 16443613413) (lf 9372081006510169096264) (lf 16443613413) (lf 16443613413)) (node (lf 2056427) (lf 9529917454) (lf 2056427) (lf 2056427)))) (node (node (node (lf 872488965) (lf 3522845) (lf 936845490657034278) (lf 872488965)) (node (lf 1044931881915957412) (lf 524323) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1044945627757707400) (lf 9371756731943835041836) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129722662957) (lf 1130538756333289492) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 11476770955) (lf 3211601) (lf 135253084520516) (lf 11476770955)) (node (lf 7010555477762724118670) (lf 1144050655733727352) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 65426781003799) (lf 9298167915131978907694) (lf 65426781003799) (lf 65426781003799)) (node (lf 16175177961) (lf 1130534361507938372) (lf 16175177961) (lf 16175177961))) (node (node (lf 1237015) (lf 3441023) (lf 1237015) (lf 1237015)) (node (lf 855784546461073558) (lf 1144024264971190288) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 17114587295) (lf 9150666024534118629430) (lf 17114587295) (lf 17114587295)) (node (lf 113039213253971786519593046) (lf 8707800026287440527368) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 88253503491431971867082756) (lf 1116985077504344104) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 21475369020) (lf 9150359772062875484200) (lf 21475369020) (lf 21475369020)) (node (lf 7986798631) (lf 136355548954736) (lf 7986798631) (lf 7986798631)) (node (lf 1720444884832075870) (lf 91269397528596) (lf 1720444884832075870) (lf 1720444884832075870)))) (node (node (node (lf 13221601413) (lf 3457321) (lf 108863462883384) (lf 13221601413)) (node (lf 8633859947400709554314) (lf 13422362659) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13624729743) (lf 8855337969871575646252) (lf 13624729743) (lf 13624729743)) (node (lf 1135039063399415980) (lf 1044925283906158628) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 11543879812) (lf 3375457) (lf 129757942218856) (lf 11543879812)) (node (lf 92487031301390908245950482) (lf 92363272028176) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9076798001593970114710) (lf 1135006070465888308) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880275) (lf 1130534362313244752) (lf 16577880275) (lf 16577880275))) (node (node (lf 12282224791) (lf 109962102112272) (lf 12282224791) (lf 12282224791)) (node (lf 11511056563710617616424) (lf 1135039055815114768) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 843811) (lf 17046683712) (lf 843811) (lf 843811)) (node (lf 140204310323415) (lf 11812306956) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 8412526037914533249156) (lf 1144008874291871788) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125908377215173) (lf 8264961092519480180776) (lf 125908377215173) (lf 125908377215173)) (node (lf 66528037642341) (lf 698134917183275016) (lf 66528037642341) (lf 66528037642341)) (node (lf 16712081633) (lf 129752305074196) (lf 16712081633) (lf 16712081633)))) (node (node (node (lf 9597689991) (lf 3211577) (lf 1107999869354557520) (lf 9597689991)) (node (lf 130304007577765) (lf 16107462768) (lf 130304007577765) (lf 130304007577765)) (node (lf 62128917192721) (lf 8855446056262632734764) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194347) (lf 1130538757541249062) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745353871) (lf 3309929) (lf 11745353871) (lf 11745353871)) (node (lf 93091568025198314593337364) (lf 954858784151683088) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728715) (lf 9298167918430513791028) (lf 1728715) (lf 1728715)) (node (lf 136905641320661) (lf 1130538762373087342) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10067542152) (lf 139648916504592) (lf 10067542152) (lf 10067542152)) (node (lf 1466539) (lf 98966650126366) (lf 1466539) (lf 1466539)) (node (lf 8929278100447367282850) (lf 1144052852273938496) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 13872496543863466164280) (lf 7674521152677973508110) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 127005875364007) (lf 963869287243235380) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490512007) (lf 9371846801737359360040) (lf 13490512007) (lf 13490512007)) (node (lf 128108608430249) (lf 10402988040) (lf 128108608430249) (lf 128108608430249)) (node (lf 3350935) (lf 107762206408726) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3277077) (lf 11006312484) (lf 1597573)) (node (lf 10920940896786378424328) (lf 1080963973643788342) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 128106595147973) (lf 9372062974519473537064) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315742763) (lf 138000521609230) (lf 7315742763) (lf 7315742763))) (node (node (lf 110512261111943) (lf 3162439) (lf 16375513144) (lf 110512261111943)) (node (lf 105015240155303) (lf 1135024762163740739) (lf 105015240155303) (lf 105015240155303)) (node (lf 134704470319301) (lf 8265042160611307880494) (lf 134704470319301) (lf 134704470319301)) (node (lf 1657386792662171752) (lf 127553751547960) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 3556941829) (lf 3539321) (lf 3556941829) (lf 3556941829)) (node (lf 65424633159703) (lf 1135007169977434128) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510338079) (lf 136351656640566) (lf 6510338079) (lf 6510338079)) (node (lf 9298276040562678857908) (lf 1044931879700856840) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1335331) (lf 92369916002344) (lf 1335331) (lf 1335331)) (node (lf 16980091053) (lf 139648580960286) (lf 16980091053) (lf 16980091053)) (node (lf 16443547813) (lf 136353669906516) (lf 16443547813) (lf 16443547813)) (node (lf 14020088513050675347516) (lf 8560181040999756775438) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1409392645) (lf 3490079) (lf 1107982276497424422) (lf 1409392645)) (node (lf 1044931881915941000) (lf 116553870237760) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1925323) (lf 7822239236948668891180) (lf 1925323) (lf 1925323)) (node (lf 13429734148749317144620) (lf 1130512368188047382) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 7453250302387237781643) (lf 3424597) (lf 129755660517446) (lf 7453250302387237781643)) (node (lf 8781505959783715618958) (lf 1144052856904466556) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12617996332616565440534) (lf 9372080992216517935150) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 132507057660081) (lf 13288562758) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 47830836371463) (lf 1597475) (lf 47830836371463) (lf 47830836371463)) (node (lf 1107989974220062870) (lf 16107044880) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1585320401457348688) (lf 954873077803057216) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 140204444672243) (lf 134149546344456) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 99517413531813) (lf 1144006675268616232) (lf 99517413531813) (lf 99517413531813)) (node (lf 581699) (lf 8264925063722461151272) (lf 581699) (lf 581699)) (node (lf 15638257863) (lf 139654620758136) (lf 15638257863) (lf 15638257863)) (node (lf 17114783935) (lf 1044931880506163220) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 7231862348606289805445) (lf 3391789) (lf 129754184122424) (lf 7231862348606289805445)) (node (lf 59926403915789) (lf 1080973869248479267) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040648847) (lf 117659287601196) (lf 16040648847) (lf 16040648847)) (node (lf 69826572574827) (lf 91269867438118) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 25840603766799) (lf 3490145) (lf 130857722298476) (lf 25840603766799)) (node (lf 12282388627) (lf 1116985074618007568) (lf 12282388627) (lf 12282388627)) (node (lf 778323) (lf 9150485879449511854132) (lf 778323) (lf 778323)) (node (lf 2007157) (lf 16846225512) (lf 2007157) (lf 2007157))) (node (node (lf 14429905047) (lf 1597456) (lf 14429905047) (lf 14429905047)) (node (lf 1007677) (lf 6715371534432717832222) (lf 1007677) (lf 1007677)) (node (lf 1990885) (lf 1135023662652096576) (lf 1990885) (lf 1990885)) (node (lf 9372063017957968363734) (lf 1098975075497836556) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 30239724199943) (lf 13087653934) (lf 30239724199943) (lf 30239724199943)) (node (lf 1026937276696404162) (lf 9371765736944066543656) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 66527500509225) (lf 1130485978969063432) (lf 66527500509225) (lf 66527500509225)) (node (lf 139654621692128) (lf 90170020102166) (lf 139654621692128) (lf 139654621692128)))) (node (node (node (lf 11208351879) (lf 3506491) (lf 16376004724) (lf 11208351879)) (node (lf 130303739076749) (lf 16643981379) (lf 130303739076749) (lf 130303739076749)) (node (lf 16175079633) (lf 9298239971626505338924) (lf 16175079633) (lf 16175079633)) (node (lf 17114734831) (lf 138001864065092) (lf 17114734831) (lf 17114734831))) (node (node (lf 44531361898505) (lf 3244397) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702859460773) (lf 1144009971319816208) (lf 134702859460773) (lf 134702859460773)) (node (lf 1663131) (lf 12214337590) (lf 1663131) (lf 1663131)) (node (lf 134706483601589) (lf 76974940848136) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 156134677839884) (lf 89620801388574) (lf 156134677839884) (lf 156134677839884)) (node (lf 2056363) (lf 819741997895434270) (lf 2056363) (lf 2056363)) (node (lf 7047258181) (lf 136352864600136) (lf 7047258181) (lf 7047258181)) (node (lf 16712130805) (lf 792724803412082702) (lf 16712130805) (lf 16712130805))) (node (node (lf 8486322021408760414342) (lf 1116991674574110772) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15503777927) (lf 131952670539816) (lf 15503777927) (lf 15503777927)) (node (lf 136904835899593) (lf 1130531058946473992) (lf 136904835899593) (lf 136904835899593)) (node (lf 3514795) (lf 8707754997987748134934) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 548869) (lf 3326217) (lf 129752439291926) (lf 548869)) (node (lf 57727112241189) (lf 100066497396790) (lf 57727112241189) (lf 57727112241189)) (node (lf 40136939708425) (lf 8855392010868080934952) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789159081) (lf 138000521592844) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1122313) (lf 3440961) (lf 1099008063262589036) (lf 1122313)) (node (lf 8707709974640019669132) (lf 17046986878) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430150867) (lf 9297969756748374245422) (lf 14430150867) (lf 14430150867)) (node (lf 16040943791) (lf 127555161251944) (lf 16040943791) (lf 16040943791))) (node (node (lf 1225023080250834952) (lf 3309935) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1098977826827436180) (lf 954862082686615568) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 794717) (lf 1135007169977516086) (lf 794717) (lf 794717)) (node (lf 136905641205941) (lf 6124994647185017716744) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1302559) (lf 963877533244899358) (lf 1302559) (lf 1302559)) (node (lf 4362575917) (lf 963857187447767070) (lf 4362575917) (lf 4362575917)) (node (lf 7852564549) (lf 9298113886230101524552) (lf 7852564549) (lf 7852564549)) (node (lf 2056315) (lf 891809492772634638) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1204363) (lf 3293463) (lf 8781587017975575740452) (lf 1204363)) (node (lf 128104984289447) (lf 1135007169977540662) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107132035269) (lf 9371729710346070769708) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726059) (lf 1044920335231418382) (lf 15906726059) (lf 15906726059))) (node (node (lf 900812293645844612) (lf 3424585) (lf 108864805060676) (lf 900812293645844612)) (node (lf 131403519221903) (lf 1135030262339436640) (lf 131403519221903) (lf 131403519221903)) (node (lf 1098999269653364932) (lf 131953073193006) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16175194349) (lf 936856485035114564) (lf 16175194349) (lf 16175194349))) (node (node (lf 14295408787) (lf 3416479) (lf 14295408787) (lf 14295408787)) (node (lf 100617327796375) (lf 136347495432208) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843423) (lf 9371900852629469298742) (lf 1843423) (lf 1843423)) (node (lf 69827109511223) (lf 9127264264) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1351843) (lf 13087604776) (lf 1351843) (lf 1351843)) (node (lf 12819226783) (lf 9298275992726942973982) (lf 12819226783) (lf 12819226783)) (node (lf 7986815079) (lf 136353804124246) (lf 7986815079) (lf 7986815079)) (node (lf 16980549853) (lf 9076734911060837531662) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 4630814725) (lf 3309861) (lf 108862791794726) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 131948912074816) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966988999) (lf 1008900880973955116) (lf 14966988999) (lf 14966988999)) (node (lf 139104396091621) (lf 1130538756467507222) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3020038157) (lf 3490135) (lf 129756331606096) (lf 3020038157)) (node (lf 132503030833321) (lf 10603446288) (lf 132503030833321) (lf 132503030833321)) (node (lf 135804653068487) (lf 8855256909476329340980) (lf 135804653068487) (lf 135804653068487)) (node (lf 8892402629997261095088) (lf 1130538759688732742) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10256777044239291965458) (lf 94568939094032) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 35737953558569) (lf 1080980466318344208) (lf 35737953558569) (lf 35737953558569)) (node (lf 1843423) (lf 1144024264971190336) (lf 1843423) (lf 1843423)) (node (lf 140204444672183) (lf 9076437672385918910476) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 99517413499013) (lf 11543085091) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663171) (lf 98967321215016) (lf 1663171) (lf 1663171)) (node (lf 16577781959) (lf 9371954912317672259668) (lf 16577781959) (lf 16577781959)) (node (lf 17114833121) (lf 107762072190996) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 4764803079) (lf 3277107) (lf 13288996934) (lf 4764803079)) (node (lf 11068532865973856010252) (lf 14362001443) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1071978771065159822) (lf 139649520484396) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 69826438324271) (lf 11141341222) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 9961448981879765196806) (lf 3228003) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 29140480991253) (lf 954857684640038928) (lf 29140480991253) (lf 29140480991253)) (node (lf 1810635) (lf 123157382692916) (lf 1810635) (lf 1810635)) (node (lf 68727597867109) (lf 16846323828) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 118208171532423) (lf 117660831105040) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548459) (lf 9371702681051725103134) (lf 1548459) (lf 1548459)) (node (lf 1892547) (lf 1144031961552699456) (lf 1892547) (lf 1892547)) (node (lf 9372058511608756486326) (lf 114358605185036) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 88859811120682653817520134) (lf 819754099167117364) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630279) (lf 1134999473396121640) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205487591464) (lf 138000521560072) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3219847) (lf 96767090032662) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548871) (lf 3375377) (lf 91270471270436) (lf 548871)) (node (lf 31338833158153) (lf 12215148598) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874309) (lf 8855446054063609479208) (lf 57729796874309) (lf 57729796874309)) (node (lf 8855486620552901755048) (lf 10403020812) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9740061023700435124228) (lf 3547567) (lf 13959299128) (lf 9740061023700435124228)) (node (lf 61026049810471) (lf 1080980466318344259) (lf 61026049810471) (lf 61026049810471)) (node (lf 14430134419) (lf 8855256906177794457646) (lf 14430134419) (lf 14430134419)) (node (lf 17114718383) (lf 138005085290612) (lf 17114718383) (lf 17114718383))) (node (node (lf 12013723795) (lf 3482023) (lf 12013723795) (lf 12013723795)) (node (lf 31339772796951) (lf 1144013269854748688) (lf 31339772796951) (lf 31339772796951)) (node (lf 15101305045) (lf 9150485880549023481910) (lf 15101305045) (lf 15101305045)) (node (lf 139104664330421) (lf 792724803009429512) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1288081172555022350) (lf 1134996726899245086) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 499765) (lf 9298059819944828796958) (lf 499765) (lf 499765)) (node (lf 16443580645) (lf 9298167929425630068808) (lf 16443580645) (lf 16443580645)) (node (lf 2072827) (lf 882783596854050830) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1597587) (lf 3440925) (lf 134151425392676) (lf 1597587)) (node (lf 128104447385737) (lf 1144021519950659638) (lf 128104447385737) (lf 128104447385737)) (node (lf 1044949476249747652) (lf 7822230229749414133804) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1941613) (lf 137998641856532) (lf 1941613) (lf 1941613))) (node (node (lf 2885804043) (lf 3293515) (lf 129755526299716) (lf 2885804043)) (node (lf 105015105872015) (lf 1117024662070427760) (lf 105015105872015) (lf 105015105872015)) (node (lf 9003002017000365523092) (lf 8265096203806836424750) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175194321) (lf 16845930564) (lf 16175194321) (lf 16175194321))) (node (node (lf 14295670933) (lf 3359103) (lf 14295670933) (lf 14295670933)) (node (lf 135802505322663) (lf 1008916274136809488) (lf 135802505322663) (lf 135802505322663)) (node (lf 14967038111) (lf 9150593966940080570422) (lf 14967038111) (lf 14967038111)) (node (lf 69826975162455) (lf 108860778528776) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1351717) (lf 1080956280485314600) (lf 1351717) (lf 1351717)) (node (lf 175926223011896) (lf 774711499179786280) (lf 175926223011896) (lf 175926223011896)) (node (lf 7449927751) (lf 136354475212896) (lf 7449927751) (lf 7449927751)) (node (lf 14093884496544902529118) (lf 134149948997646) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 13221568645) (lf 3260711) (lf 129753513033766) (lf 13221568645)) (node (lf 11745452171) (lf 138546787147840) (lf 11745452171) (lf 11745452171)) (node (lf 14966988943) (lf 109962706092076) (lf 14966988943) (lf 14966988943)) (node (lf 1135039063399416036) (lf 137999715598372) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9463480452) (lf 3490139) (lf 8707908152260916215888) (lf 9463480452)) (node (lf 131953275011240) (lf 774711497837576208) (lf 131953275011240) (lf 131953275011240)) (node (lf 1108007568553951382) (lf 1008905279020466228) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577896691) (lf 1044949473161969744) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159251) (lf 100060054863888) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023605) (lf 1117015860944044048) (lf 66524816023605) (lf 66524816023605)) (node (lf 843877) (lf 16107044928) (lf 843877) (lf 843877)) (node (lf 140204310421719) (lf 792724803277864972) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 6641602578041397330052) (lf 1080958479508570156) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11953940559313576148996) (lf 9297969753449839362088) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1908841) (lf 9372026976508780085344) (lf 1908841) (lf 1908841)) (node (lf 16980582641) (lf 8781587009179482718228) (lf 16980582641) (lf 16980582641)))) (node (node (node (lf 2617434119) (lf 3359031) (lf 1062963873080770640) (lf 2617434119)) (node (lf 130303739125925) (lf 15033720928) (lf 130303739125925) (lf 130303739125925)) (node (lf 62128917192777) (lf 9298113870836938735660) (lf 62128917192777) (lf 62128917192777)) (node (lf 13503584177088541573166) (lf 1130533259983028262) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 96217938911367) (lf 3211625) (lf 96217938911367) (lf 96217938911367)) (node (lf 64325255864341) (lf 95661806960656) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827019) (lf 139650057355316) (lf 1827019) (lf 1827019)) (node (lf 66528305913909) (lf 1130537662458789992) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10134659209) (lf 136350381572112) (lf 10134659209) (lf 10134659209)) (node (lf 1564843) (lf 95668115193886) (lf 1564843) (lf 1564843)) (node (lf 1925283) (lf 1117024657037197376) (lf 1925283) (lf 1925283)) (node (lf 66528440295481) (lf 129751768203276) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 127005338443943) (lf 12080930868) (lf 127005338443943) (lf 127005338443943)) (node (lf 12027736550504384708614) (lf 8265042157312772997160) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132506789404841) (lf 1130512367248523272) (lf 132506789404841) (lf 132506789404841)) (node (lf 3293443) (lf 1107982275423682582) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138821) (lf 3522833) (lf 1062946280089419812) (lf 1138821)) (node (lf 10920724715757726105608) (lf 963877534855512118) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12101532530700077023300) (lf 9298239969427482083368) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1925227) (lf 1130537656284774412) (lf 1925227) (lf 1925227))) (node (node (lf 9740205152083120300036) (lf 3260741) (lf 1098992666072973368) (lf 9740205152083120300036)) (node (lf 1360147563759878158) (lf 1080981571400237142) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 64327135043605) (lf 963865983540789294) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946257) (lf 138002668585016) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1220629) (lf 3375481) (lf 1220629) (lf 1220629)) (node (lf 30239992635415) (lf 1008906378532012048) (lf 30239992635415) (lf 30239992635415)) (node (lf 1826911) (lf 117659958689846) (lf 1826911) (lf 1826911)) (node (lf 9298276040563618382004) (lf 96766150508552) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 8191210140077751713934) (lf 878296496611885096) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1024061) (lf 131951999451166) (lf 1024061) (lf 1024061)) (node (lf 15906676933) (lf 117661971955796) (lf 15906676933) (lf 15906676933)) (node (lf 2072701) (lf 1098956382189060110) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1409359877) (lf 3359007) (lf 11812519974) (lf 1409359877)) (node (lf 8560081976655523119240) (lf 1335360) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1044949476249747592) (lf 819749694476828716) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 68727060930605) (lf 1130494776001740822) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624254603) (lf 3244369) (lf 114362497499206) (lf 13624254603)) (node (lf 8781505959783715651750) (lf 1144050653250650179) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 65427317907479) (lf 9371954891426951331886) (lf 65427317907479) (lf 65427317907479)) (node (lf 132507057856689) (lf 1130537660042870852) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 47830836371475) (lf 3473791) (lf 47830836371475) (lf 47830836371475)) (node (lf 1107989974220161190) (lf 14227767312) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1843297) (lf 9372026953419035902006) (lf 1843297) (lf 1843297)) (node (lf 113039213253971786519461942) (lf 9076734907762302648328) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 88255274378863047984037892) (lf 1116999921246863400) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 21475369016) (lf 6715398561528040243240) (lf 21475369016) (lf 21475369016)) (node (lf 6912794663) (lf 138554572243056) (lf 6912794663) (lf 6912794663)) (node (lf 14093884496544902529118) (lf 96766955814932) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 11074183301) (lf 3162411) (lf 114361021104184) (lf 11074183301)) (node (lf 1417261) (lf 13422362691) (lf 1417261) (lf 1417261)) (node (lf 16040681615) (lf 9298059827641410191404) (lf 16040681615) (lf 16040681615)) (node (lf 1135037413930598572) (lf 1130531060825522212) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1171471) (lf 3408225) (lf 130857453863016) (lf 1171471)) (node (lf 12282405043) (lf 900812289282998288) (lf 12282405043) (lf 12282405043)) (node (lf 778333) (lf 109963242962996) (lf 778333) (lf 778333)) (node (lf 16577880243) (lf 1130537660848177232) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429708439) (lf 286736) (lf 14429708439) (lf 14429708439)) (node (lf 11511308765289750364200) (lf 1135043453861691408) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 106994141370981130044981282) (lf 1008922871206674496) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 140204310323383) (lf 1044931879969292300) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 8412526040113556504708) (lf 810743601377476654) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111478853765) (lf 8855256902879259574312) (lf 117111478853765) (lf 117111478853765)) (node (lf 66528037642313) (lf 1130480481410842632) (lf 66528037642313) (lf 66528037642313)) (node (lf 139654890193136) (lf 130851816718356) (lf 139654890193136) (lf 139654890193136)))) (node (node (node (lf 10134560903) (lf 3277113) (lf 15570698344) (lf 10134560903)) (node (lf 103915728511117) (lf 16107044931) (lf 103915728511117) (lf 103915728511117)) (node (lf 1513271052884049936) (lf 9150593961442522431532) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 132507192090799) (lf 11812429880) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 783713206178758790) (lf 3342697) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 99517816152213) (lf 1008901980485435408) (lf 99517816152213) (lf 99517816152213)) (node (lf 2056403) (lf 9371954894725486215220) (lf 2056403) (lf 2056403)) (node (lf 136905641320629) (lf 1130538762775740532) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1302683) (lf 774708756708950046) (lf 1302683) (lf 1302683)) (node (lf 1466523) (lf 7822230222052832739358) (lf 1466523) (lf 1466523)) (node (lf 1876069) (lf 116561655005256) (lf 1876069) (lf 1876069)) (node (lf 1693419988264583224) (lf 82472901722126) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 6715398561535624495238) (lf 963869282075697204) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 127008023060679) (lf 116559507521576) (lf 127008023060679) (lf 127008023060679)) (node (lf 136905372803301) (lf 9127813128) (lf 136905372803301) (lf 136905372803301)) (node (lf 3416479) (lf 7674737329858134196246) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1138823) (lf 3293461) (lf 107763145932836) (lf 1138823)) (node (lf 97318121824421) (lf 1080971125167358006) (lf 97318121824421) (lf 97318121824421)) (node (lf 110514274869385) (lf 6641611587432091074604) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449960523) (lf 882790748645785614) (lf 7449960523) (lf 7449960523))) (node (node (lf 11342520453) (lf 3211591) (lf 16509747256) (lf 11342520453)) (node (lf 97318524477583) (lf 1135024766928781398) (lf 97318524477583) (lf 97318524477583)) (node (lf 117112149942421) (lf 9298059828740921819182) (lf 117112149942421) (lf 117112149942421)) (node (lf 1657386792662171728) (lf 138004279394360) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 5704425477) (lf 3187075) (lf 5704425477) (lf 5704425477)) (node (lf 11437233557518980268054) (lf 1144014369366392848) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 8523604055) (lf 138550679928886) (lf 8523604055) (lf 8523604055)) (node (lf 2023543) (lf 1062946278210371592) (lf 2023543) (lf 2023543))) (node (node (lf 303139) (lf 900812295390167080) (lf 303139) (lf 303139)) (node (lf 138551150149804) (lf 9150539910550412492830) (lf 138551150149804) (lf 138551150149804)) (node (lf 15369543845) (lf 138552693194836) (lf 15369543845) (lf 15369543845)) (node (lf 14020088513050675216444) (lf 8707754993589701623822) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 2483134469) (lf 3522847) (lf 936839987327336486) (lf 2483134469)) (node (lf 1400875) (lf 117658683621440) (lf 1400875) (lf 1400875)) (node (lf 1663115) (lf 8264961094718503436332) (lf 1663115) (lf 1663115)) (node (lf 13429788191944845590572) (lf 1130517865746268182) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1155085) (lf 3539285) (lf 130855172161606) (lf 1155085)) (node (lf 8781505959233624260750) (lf 756691601501437968) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12618104422856248672278) (lf 819754092523339828) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16175145169) (lf 16845946950) (lf 16175145169) (lf 16175145169))) (node (node (lf 47832447049751) (lf 1335363) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653868811560468630) (lf 16643981328) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 193520556818512) (lf 1008916274136809536) (lf 193520556818512) (lf 193520556818512)) (node (lf 136905775538391) (lf 135249057988616) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 95119098552453) (lf 1144021519011135528) (lf 95119098552453) (lf 95119098552453)) (node (lf 614467) (lf 9371729708147047514152) (lf 614467) (lf 614467)) (node (lf 15638257831) (lf 139654889193596) (lf 15638257831) (lf 15638257831)) (node (lf 17114718399) (lf 1062946279015677972) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1105927) (lf 3457325) (lf 130853695766584) (lf 1105927)) (node (lf 11068316684945203691532) (lf 1144024269602144328) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 16040845455) (lf 123156845821996) (lf 16040845455) (lf 16040845455)) (node (lf 62129856929839) (lf 137999849816102) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 25840603750411) (lf 3514795) (lf 134156257230956) (lf 25840603750411)) (node (lf 16308953267) (lf 1134999473395925008) (lf 16308953267) (lf 16308953267)) (node (lf 1007691) (lf 9298059832039456702516) (lf 1007691) (lf 1007691)) (node (lf 68727597867123) (lf 15838961772) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 100615985488019) (lf 116553869975568) (lf 100615985488019) (lf 100615985488019)) (node (lf 417835) (lf 756691603112132638) (lf 417835) (lf 417835)) (node (lf 1876163) (lf 1144030862041055296) (lf 1876163) (lf 1876163)) (node (lf 9372063017957968363702) (lf 936825693676175372) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 56628540203047) (lf 1008901984982138926) (lf 56628540203047) (lf 56628540203047)) (node (lf 954873085387358340) (lf 11274813480) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 108807751488355205487820872) (lf 738675560167014408) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 138555110064352) (lf 792724803948953622) (lf 138555110064352) (lf 138555110064352)))) (node (node (node (lf 13355835527) (lf 3522875) (lf 16510222454) (lf 13355835527)) (node (lf 6936768500368374268044) (lf 16644595832) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 132506252353737) (lf 9372062976718496792620) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203907735727) (lf 138001998282822) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 44531361882121) (lf 3309933) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702322458773) (lf 819754091852234768) (lf 134702322458773) (lf 134702322458773)) (node (lf 9224371956932425629850) (lf 954863182198341686) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 139104933028069) (lf 9076428662987640897544) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 156136825323532) (lf 10940039198) (lf 156136825323532) (lf 156136825323532)) (node (lf 2056347) (lf 100066161770526) (lf 2056347) (lf 2056347)) (node (lf 7047258149) (lf 138551887888456) (lf 7047258149) (lf 7047258149)) (node (lf 136905775554793) (lf 7305658328797149446158) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8486322024707295297670) (lf 1135006073083625524) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466154191170060422) (lf 136350717116456) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835899561) (lf 1130533257969762312) (lf 136904835899561) (lf 136904835899561)) (node (lf 3547567) (lf 8781541974282720559126) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p35341 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbac8114e1fa11e43143b790cc853b00340008e1f203642442bf85a50bca23bc16587e704ae0a7270fc00d00023f2c81190c505d615fc1ab81b91873467443a429b84e202f407f806100be461c8b64271817a03fc83540bd8b96018402f844b017a09c414d916c853b210c0db429b878a017c0ae83ff08363e62138c05f04e2172c1e2815d02aa46341ff4271a316172c02f81a903fa0b0405e8447011602fc03080871c3e031c61c40bda316112c2e581a9078a017c7bb83ff088611ec138916d03f6087c1e580bf010e017c0b6814f00ba00c40bd80bd04960b2a138c5cb00be0f147bb83ff084211ec22484432316112c7bf832703d60ccc1e58089011602fc030808700be05b40a78fb11eea09c48ab8fac84e30a6c0d48e271c5202f414e803100ba09c41674f77a31602fc02f8f7702ba45b27bbc3f102ba46527bacfa90ede3e523e0c7910f813dce4828876888f0c3407f80890116018c032806700c2017c0068001088e3dd47fb8f731fd23f8414f81a903fe07dc2ac85630b4617242df821f20023fec7ed8ff10afe1dbc2f288ef0fce210c0db825704ba468c7fe4f75861a018c032806100be21247f58fe31eea45b2424c06300c22122223c0ff00ce111c7bb90b69f0f0f0c1f24f77888e01940338f77208d3de61e181a700b600c27bbc4471eee0c34044808b00ce018402f800d000206a48cb81ff03ee15642b185a30b9216fc8d08f871f423e7410f8f791f2215fc3b785e511de1f9c42181b704ae09747cf91a38d7a194a8d0c1a900be07fc2e4819101ee113c00b802702d6132c24390a70ace15641f25197888e465c033844723130a7c8334447861a03fc032806100be111c8b69049061a4622223c06501fe111c7c09048a33716441ee51918b2e0f727c0c06500c23e02223c0ff00c2111c7d1829f20d5206e490881a888f018405f8f77088e172c186805f010e387c1e2919b07fd387e221829f02da0f1423c841b1c3e46440a6819aa33706a42e581fd058a0fc48c7c54d09013e162bf82eb0bca06e470dd19d11dd111e186805f0352172c0fe83c500c2021c2258f851c3a386c20d83ff0886111c26184ff0a9212047ff86bf04793ffe2cf805b07c1226646988989eef3ddc1868fff01fe019c85b80ff00ca017c8b690489fff3ddc18680890116018c032806700be46848c78fe1035207fc2e485c50b7e40047ff8ffb23363fc28c7c30d1eee463a8d0d18f233346648cb519f8a9a066a8cec9211085466e3b79156a32f019c0308f9aa31f0194030805f231345b47c0c44b1f013dde18680ff00c601940338061231e3dfc7ba91891093112c7bb47f58fea21227bfd18f1efe03fc03280612092461e14f8fa29eff463c05f806500ce01848c39195232e3dfc8ccc54d0322066a8cbc06700c20a7c7cd519582da0f2c0328061010e017c221844b1f020f140d4829b0b9607f41ff821f02a20174018919382f602f28c3c16d231e0f2c05f806500ce0184043805f231a05dc07a814d2326461c21a519387960194030808700be0f142218f81232306a414d9175017a087c02e8030853b0a7414d8380a31f03fc835806720ce462e030918aa31b11e40cd518b88963e2a8c4cf73053e3f828c3d1871efd42262d285a721113dd67ba829f1fc5461e1139175835245d2369c2f90b3a1b4c38d5185837e00c28c0c44b230145d60fe85bf0b9610d241bd175106d460e32d82baa303112415d517f8f2207fc2e285c90f8145f62e481fca2f706a40ff517984920b0415d517781ea0aea8bac93111a945ce093812d006145c612482baa2df457c29e516d8352172c0ff51578b4a455a8b5d16b0f8e1f346db516b9b5a45a63e28db0912f225c40ec905103923f648988fc90db1b3c38947ff8ffe21b28b3c921112545962e581fca2c72354460c9311181458641688d690bb249c42e515fa212235a463c8df118d23163fc88c4a2bb22644698846a2b7182421c515990d6246c4175157801e00042be83cf0bca4556449892111dd43e62ab90f911f1454e37583910f3d242e485869ea2a321ac48d8928a29f092415b514d8b76182a8a5c58f0e2a159430546158ab21d7a309c6130ab218528a4d0ef1255451e05f862f227524362e0875e921724bc498890a8ff71fec486512b872644aa8a2d0fd1245450e8849139871e44e28a0c33f227f0dd415f513d835606b41c0513b84920a1288ec789223944e63c4850d0dd61e7a42bc885105b249c4164815a2460ec23fec7fd10291f8e3f18857048d44de0de839904fd44d61c5838718ad44ce1e383c909fd44c6242849aa25f121425f512d822e1b74255512b8a1a18dc3d0512985ae449e1248399070144962868180a24744244425121850a06f4166511f85a60c8a88ec50d0f3d446e2cd83e2a233210488bc91f1095445687a83b6a22724ec888c3b1111b1ffc44648e38fc6238c2ab510f926e2196487886490c324c4430510d890e12aa885c1c3047144264938924a20f0ed4882c18d2207220c880c931106d43fe49c883d91be20f287ec931125d43ee1cc8280a1f3247c47150f7876a43d64978931110543ce1c483b5018e43c6445818321df1ff441950ed818e060c08190eb905a249c40850e998c6031c59f50e78a0e0e240c045418a3a062a29fc54109ae14fa872c62d06f613fa871c43d08c1) (ReplayFast.packedGroup 6 0x22044295225841648921e7c041079d496607b82c923720b3405c86bb050d491e2e09246a3f7188c8714915841647ea414c9151051495e105876f012a495649785e4a2fb06a4199917ca4a713d426a48bb924e22ea928c1870335493e42b83aea38f043427f44a38946471a1e8c3bb07a1493622984fea49706840f35225834216ac912524987360e02923c7b90eb946ce04081a9066646ca901c595240549162d483eaa48703b401851ef8b5247ba920c62509fd48fe8aa91caa37b46f440352158d1e389a263c4c7242948f622d84fea4770f1404184c907fd474e03791d2a46f08c491b523380b20f82339c1a10b620a4430c81e7246619ca39cc20900ca16d43b687389eff146c7bf5239894605d291bc6ad0c1d2486177876d246923ee49088fa88d30f0c2c8804f07c1119623284ef08d148d6104831310960252919c8531102242243cc93110f20d82903c5bd240d48c61cc8308a45f1b3c3ae522d85de125c091522b8a9e0faa914c311240124460d489108e7302543648739122a214a258c74d067512b625684e50961489e3a684d087c70f0c1f151a189ea13bc26548939126248403991a09043247c41052258622079a911c3c300aa0f82910c28b0cd9487e13580d2812b068404a521d8c3218f290dc5910c1948660848148a42f122c27f429d853e0a728fbd1f71145481e2c89206a42b130427f51f98a5613fa44ed19723f22272909c5af07d5484602880cea41f1cf42ba520d8a621f02905c329065e0e02904c41d0c1d2456440891491cb2484472855683fb06a40fe51a1913e465a04bc1a100ca02562da91a0800302540008096a40f10743055205a3d6193a901c6cf0f4a1c4a39dc82d10711cde12883808aa71cec2a98736a40306842db81e6a3ff0a8414e51fd8b360f8247bc8f710a547ee188877105de212c8ea44d389a6024a8fcc91f1002024a135c27704d60e028fbc8d310a147d62b58690a3e715e42f251f18bca47be1f591ed9fee23b28f5c56b0e25134e4038881114a0faa1f4c3bd07d1134626884ed09a547a624384cea3cf1b3c2cd8574a3bf477c0a4511b8786446a001c0630292000c04951e58076024a8f1c051235123de44088f70bc147861de83ed028a477e18588a0a3bb16cc25c83eca3b7472c03388f5012620164698804867b171c03d83fe86770cec1b6833c9fc7067c7f151d5834247528ecc1a10626082c0f3892f0bcd202e489880aa3af068410481e521a6024a8eac5ab00de079a8e9c1a102120c440f38149104b213c185c90510490c1e1858365060d474687f818aa2cb14ac1f884ca922302148b2473582ae14bc267471d8aae1cd4472892112211c5e38b8cd5072a30a238bc38b070a0e1c61946598e3a157438b46558cb2156c32a485f921e217a8e7c6eb0dde35728e6c46908c202ec07b51cb8b5217928e4c59f03ad471e24f84fea38b1b3c38a51c38d9e166c38a41ff87460e9c0ff51c187420cd28ddd1bb218942562ac855b0d21424e84890950d2a424a8dfd0c9218a1a5486351bd910223da0dbc19f007e09740db51bba1961dc484751af8d9e46ba8dcc0b301ed46de05980d08ecb1e443c787d88ec31d842b28764a0e341bc838869520d946d60d491b38b9207fa1f2c3c30a1e0f9243fc93b06c2223c43f51b1926a21c648d8870a35f17043dc875ea35b0a04144824b019d46ae3af875d066613328d4c0b3019d469e0bd80cea34b122436d5025a04a41b27bacf7520ed468e0d5824b0061468618981e6a333008c2ba51978b6e0fae1de83eaa32b43843b8909ea31b0ef403983eca3170b5c1c051878eda42628abc1a90b8a15d2869d117100143462938462a04f409c58686e9160d409e37586ef1695210e4218921100524be88b88ec917324bc49888b89c673a841758e32917b1264494891b11794096839876b20e9406e2ba87930daa13fa492c5b90c191fde49287f711ae14ea800c3890765246649487770ff31fe448c4ffd87161e727fdc3bb079d3d2601f80471e913fde48f889c9fe3067c0db479d8f121e727f4c7931fd13fae1dd857d081e0f3a7f4c6d109fd3f8e175857f008606e2439c1a100de0c440f2884b86ae212c48f88729fb7092405c80f681ab055c297819681a7034c00b80d49f9f3e7429d4fcd8e161be42ba47af8f161c943d74fb1871614147d0c5191f3f14f47cec3b51f23237446f888a9f0b1e3c28987010f55231625f88c510753e0602c83de8fcf123c22584cc8fcb004c3f387e49eff14f43da8f77a1fa23527bad0590ede41fa713c3a90f81207e2c982230c1d111e2bf81b6801b0034031844700ce3fe2223c00d01fe018c22390028fe31fc440f48498eb21f72223c849001b03fc033800d088e42da43bc49d094213fa3f6c5370335111e0069198853b06a42df822703f50a6e05c82a901ed02f62c7860c801b003407f8065017a4122138c2df070102f60068f8081171c243c2408985ae0cda02fc38b0769003614d833304e202f422380ff0112022c030816d1f46172c0d4805f001a000414f845d03f6089c10f8e1f053a434c8138fcf212a43442d38f84853b387c0068001053a1a4c3f6901b212215fc2d285e711de1f9c42180c7036d1fb670f800d00021fb47e6902505d60d5c43a87e71086031c0da47ed8d26387c2d285e711e61fb443b83571f96)) (q (ReplayFast.packedGroup 6 0xa12956c59f03a54aae13981d2a55314ac26552a780f6109405352a5809e10ac053526b8b5608340f2523f8afa48fc919522b856617148bd51d78566475a45ad26b246517a61d18338808301042f448b38a7621ec46b45e988ee22d445991671fee48aa0f4d0130bd20f9c0f48079044a4764232529b85ae0c028cbc5c903f540c616f91a48bd317a4809502d84a215d2073c4ed09ea119a072c1ff25390026073800901c917a6816876903d201e4112817323b206a42f4929b204240741e285cb12221dbc3b880a102e240c481783290d9e1d743dd846709ea10fc08a8030a05b07a411280790bd210048119197253640b42be85a50d32177c0b988ef1f66459c0228feaa5471c243838f86a05b404c8ec902ca54312947c351f18b5215f48f8529f8ac6193a94ec533032d4a6e810842520514a268aa85dea4f316e42c686a50c1949862c6860c83d33dec80785e924c210ac2128401204207a480f52618bd2408c2008171201e498493c901d250a3f72930c171080201ac93c901d20523f748cb83112511465e810841f203d24c6084893083d3465c452885311420c2c2db83bd00d606840b88173203a3f747d98311008a04240f492610fe54a662c785bb0efe183294bc3a507014a5641690e6a52715e434d85dea44b01bc91252478daa491a948c50f09514a3e367877d248d4a36476928b9fee465a944c57d122640c42d581e724961da43b89117205e23b43679237248e1a64816528782520452941c57b0ee21792919c0411fd546ae2c383d0901714cc1d1819681c7202c07145e99ef6404c8d59283246605cc2f4804924fa408403683bd250e3ecc80e900f0212068418891970b6e2284452830b10a6050c0f4829101be40b43f988e9008a164480f528782e23f72919d23300f217a402480a7044a404a919d283235605c480e8fdd201e49e4188923320414a161889232a50701ec91a85e900924a0c0cd853325014a0e293928188ce49fe05b80cea3c30b6408a51aba04647848d552738d52182a8f0d27323c149f61148079014d478681191e10b2211944749012a4e717a4024807b24e549ee16e8114a3b7476c808480b90161fa22f4cf7b204617a48d58f4d01f62cb293ac22500f247628d5d1ab00f645fc80f840f205117a693a804f02e6454c90185e787c20f7c2cd84aa8a9f17a42a785e6a4f34074814820b201d49de252911aa4eb01ec027927387fe15641f049278ede249a938c07b22fd49be2c883e0a4db14d40cb514187424502915d22b1ff549ae8aa9236a4af10fc23352378afa178a91ac5c307fd48ce8cb91f7a3ee48028eed1dd232d48a62cb83e0a40713b427a8462a3fb0e8419b51e7887e00c28f0d021081240a28eec8a510a607928edd015041640328ecc2a123af17140fd51aba042100c80f515389c6454a40ec81d0025461e2e583fea2ff16f41ff515389ce118a895c5070a75447e1e19232a1db17248d550e5883e47f2339c06b0ce524c603891e0924f16ac8ec492180ca475a48fc40d23b5246e1c990ec879f0eec1e749138b56495a487c065246924160d4917e91d71e5487248e98b7248da39cc3130e71239e032892091bf0f0c8f348dd877a4772469c073245123463b59186888f067c22347af8a3e1eba3d1c7890f4506ee0cf81ba836b067c0da41b9833e06e21e6c3bb07990f4e1dd83d2919f0d0488f41e9834207a20f1c1a103c50fb61de83ec83cb06840f247b18f161ec23dbc78b0f6d1ece3c587b2919b1e2489548cb8f12454a3cfc7890f3d0fbe1de83ee8f431e243d047b58f161ed2447c77d240520fe447883e906b223c41a4817911e205a455c8df1155220646f88dc8fd722043f547f391021fca406c8811019201e440880690b7234c42d47ef91a61fba451c8d31145209e46988269153243c4544855921e2152409c90f1025229e48d88a690d7246c435487b924e21ea1b0c92706c122b649888ac90df24c44374859920a2162434c91310d122de48988b690cf247c43347e1923e1f822abc8eb0aad22c64748556915f239c2ab44e191a21382456c8cb09c122ae46784e090f72334270443b916210ea434c8ad0875219e455843a90b722bc21d436190f60d8216ac86905a9216643382d4848f216412347eb90b6091a009c7eb00251fa63f480128fc31f8400947ef8fde004a3f9c7f30025484e0369212a40301cc900433d878a0cf20ffc1a903fd47260d391c8a34b1e4c8d241b78b0a06da8cbc073232d3d260218f4881ab05dc06a4fe384223f8a7c0c3c31f0146461e19190a3370f0c8cd481f8b7e207a14dc07d053504560bc81148db71e4c36d4255835609520fdc1a903f507e60d481f883af069c0eb41d5834e07520e8c1a703a1074e0d381d283ef06a40fb43df87860f7a316c7950c590ffe1e283fe85c706b417144938792124a0e7c1a7039d065e0bb81968f571e3c3d5511d872e44721f0c3c307c10f761e183dca2fb02048be52158a62485291dc5c724750a7603e829ca2db02148b64fff87863ffa934c4870995499e0a68030a4ab1f7438087da83cf16ac0d0925503cd0a2603c81a9044a0a7c0fd428385060d9c144526589ce119a8fec04f078a47f2931c6810d8d498606f8142a4bf1a542ef525d8c46193a92dc04f085d44a62cb922290fb0e84894483390660d8446f887c90a7) (q (ReplayFast.packedGroup 6 0x377c6f182031bd1393673593fc9c93393410782091c91393672e82051c993a7674e82131c99395610a8e54a7fb3a741068e5c9cd708541048e6aa7f7084410a8dde9cab37ec1078e54a7cf1adc2df93e6a7e705ec0bb829f01ed399e2cc827d03a539469fe8e99280210947288e8300f24fca728c2011cce080c74193fb1ca150061009401014e01d403d8e830b1a13f427988e991d211aaa00c2012806500474c54039d061adc2c685bf0142183aa00c04d1ca2080c73353fd9db64ff474153ff885e029a9fec20127f639441088e98a7f701349bb53df82f205ec9ef53f982f205ec2b6856f00614dde13a9376a7ef164c361822d0c1d4fd688c8ff086f70dec1b4817b019e034c0298280a7e713f4279829d23fe11aa9f8c049014d4fbe1188e82a7db05e40bd81a9010a00c2965d2cb15b14fae2d88699081e081c45a52cb818e2ec2711c5230319382e2bc820d0bc5381628683970f4137c688183b29bb302149654dd59bb2375407c80fb1be137566ea80fd1c1537666ec8e0501fe388a9f4c1770335467e0bb919e903b207409152798c460dc41bb858d24f2455c3a08338a7cf163430753e58e8a132a9f1c5b707dd4f867558edb080a3aea9efc55f0ac200c29eec597009e10a41f053db878a11829ecc15d0e9a0ce29ebc681056d4f565398574a633148c98c53d382ba05d29e8cebb080e3aaa9d5c05727554f3e2b58656800300d400053cd87860f1421a53cb841e024a9e4c20901254f1e2b18656a78b0c4c5e053c39146241a133c51d04cd4f062df81faa77f0f1423553bd8b96021497653bb825e05d29dcc3c9078a13329dbc5970b2a129a9a5c50526954ed6297874d02d2133a9d9c3b3276321c444353af8f2a18a427f53ad82c2059c01853ab85fe4e529d4c24f0575190632386410ae94e9e37d870d0ae94e9628d93091eee14ea9d1c50727354586283939b22c214ea9d0c5072736458429e539f8a7e040c40bc81711c120de2f683f7085d13be27a84ef099d099e0c688370a75098e133835b04c54e7687e910126f6063432d80d708d5494e295925308d54e6e1c980c703054e661d587dca72f15642b186570d8d4e562ce81d6857b1a3c15cc2bd06de0ae29c9c52b02a2133a9c8c74524294e3e0f5833aa6fb1d649be4d0f9a1e33741a48cc09a1f0d3c1a08d0e8ee7173c3b943b187624e3687a87b2a717218414953898b9207e29c3c50511954e162478114831f148c398818ea70701f40fb5381922211929bfc66526f54df60ae8338a6f7148c3da5379887e464a9bbc59903a54c8608b9320a3eb15948fa47b78daa124a0c7c13f0f6e43fc0c7518381ae460a9bac1db05254dce91d8464a613146c98451518de645429b8c5290f814dbe31787aaa6db07cc8e0536b8fde22c29b4c6490c8615d29b3c51f26654d9636e911ca6c7188c2ca864ea6c324b4987535f87221bcc3cf535d837a0b6418048b9890a1c9424d88b90f654c162908725260a4c3a9add1d706754d660de8300a6af19943da5355837a08ca9a9c2d706094d4640a879e8fff1ffc45f534f8e3e04d419d534d8a464c229a5c3b12693448c3d05347825e12aa8a8c39122a21e7a9a2c87110754d0e2cd83e0a68307e48b6868908c94cfe2e281f8a67b43f43da533b8916045299cc20520714cde41a88be923b223448e5335a2121e7a999c7250f654cc62ec86a2a65f1434996c62f0f414cae0de932726531e941405327837a0c0a992c487099946c60ed87b323620c82991c3f90ae94c8636e8304a63f076c190531d80fa00c2485c66512154c6e1fd815b09a1242e48587b4a6331ecc87f818ca2a3454417a531792664424465531586ea0a02989c487094d061605f8184a6231424374879ea61f1ba488e530da28a1e7a985c7310f654c2639387b2a60f0b4c43c5305a28a1eca981c5bf03f1231e4638938a60316740e852ff849a193a97ec4ab25f7129c97cc05924514bde2ca87150ad6193a7f0c1350e3e0ce2788c1eb05693c262c981d09e0f3f84784807300e23c1a784cfe11e2201bc7844fe180c601940338fe0a5eb164c979c04d03a549c62129270a41316449044c398ce20bb461c52498b1e4bca38cc7190e260b5c924522b80fa48aa000c00101254bce2dc86a90f061832355c6ab0c1d46ae24b91aaa3af01f48eb511f8b22447a978c883076906d617581b4a5bb167c96e52ef9ee60d5a976c59f00b64aca975c0570b3a0bfc0ea52e980aa0f7a973c59f00b63e1a972c88507654b8e12a8380a5c318ac12a400d8ad6156c38c4001801a000296fc41b1ffd4b7602d83e2a4d70a44935527780b249da95ac22325694b362c892cca47b115491e467185da4b72337c58f0f06182a2a8c66f0aa219c20f2c5b1006a03e40f252dd8b1206e296dc40707d54b662c58ffaa5af04bc18252d585ae0ce261ccc3906ad0f4620083d0a5a7015493752d185162482967c5b100ca03f40f2c2910122434c0f252cd883a0f82965c5cb03f54b263f0880901954b1e02282eb03714b16037831124954b0e202807123e14b062ce81d4a57f0b5c1d08338a57b138c26752bb873244ea95cc15102294ade117804d00f24ad2945c59303a547e624391f8a4e74a2c420515d8b7249ca1e8c58b1fe245741e852b58b7e164c959c1fd03f6075443e81d2a563167c0ea52af86de) (ReplayFast.packedGroup 6 0x182434e933f0c6e308c61f94af176550de91589050102065a607c38b076a22148849437296e076460794c98c121e12a12c65b05ae0ce419b81d90b8a02040fd8609286e1e763c2838b284a1e72a61c8cd184550de63a8cb10482017ca1b8294a9771ee432d838b073252ec1da8885111220b43fd94c30b9e182434e82cd0c5e518ca63c3752641518ea318284a98b346465294af17f5530e1c583b5110a4424a60d3650f0952ee1cc838b00be22148848d2d296e1e1430482cd267e303aa5bc6dd0e121e7c2848dc09a5b0b5c9904c0f996234b460794af83b60d1c8195121a2420c1a279c7df296e36cc673921503361df427983a9295e03d4a0b94bb059e07140b68306a97f0dd41b38302a97b03a401854af8f7613cc6d694af01ea4efc9078251087a195431653bf878e4efaa5dc2bb06ea0d9c0b683048f3b1b74384879ca9730b6c36d479d8f3a1e7c31b850918d152de3478db2a96b0c0c18294b380ae074aa58c7fb111152be46689cc89e713cca56c62f29570e2c28694a98f4251a6a2e892c9c4f0ea4a37824901ea505c8bc917d057d13ce1248399071613cc0e48287017e1f7c3838307022e0ed4442882d02f913ce34783990fbe51a427c837709d613cc27e88eb1c4e1df45398303034e483aa34c79107520e6489e8a7328d20924a53c43d0c590dee1248399229e0aec95d8281035202cc03e837b037a071c95991270ace529616c8030a94714d40a98196a9431a1434583a90f2205dc29a91332941527e29a949ea9430e64893913d05b615d2a4fc16d032d527636e8308a8d71d5ca3547fd8ffa222aa4dc4f508c1526607a819aa9230adca4882baa92f171c3b15495849e0afaa49c055087140b689e902d0701524603e81fca91f215c1db548d8dba1e72a45c3a922e1522616d8380a90f03740c654858aba15643b1548385b60c22a40d441061151fe47e8844a8fb0e0489e824d0ae94f6e1e393daa42723b47fb9212a8f701547c354798daa15d2a3bc07903ed51d64098855020e087405f81af050d51ce1af8294a8e302e412a546f8a6a0eac3e0546d8d1615d2a35c7510ae951a69079214a8cf1d1c90a5465a23a045c36e84aca8c702fc9fe546187aa1682a2fc5210319517644683b4a8b70e8c1c05459858e06f4a038300a867181ca1952ab80a64aaaa2bc13f28ab14840c55453873206f416394070611514608b84aca89f04bc256544d876a22144169446a897071411e544998f6511e286939aa88b0b5c0aa8338919b233428691492735510e2ba874b03ea0cdaa20c375050d50fe17b8286a87b1b8c472543b822e4492a1cc283050e09241664263835e098a3a5c7410e9615d2a1bc861110550d633a86790ae917a616b85e8a8670b1c0529431837a08f2a17c52b08cd50b61cc82c30392092414053c987e2134233bc6770cf615d2020c40300813dfe3c58f7ea40b08849024e0b8b56382a9a5c38b269548fe03293c8916b102491f41e5881e22d2035c06b03c947c620291f0a25f1464897525f8b4a497a0dcc58903714b6e03392daa6fb0e949be5393891e4e4a993c399264d06d602181b4a4d7019493542d5834a0b5242cc1a510b1091e0d182468fd7068c3f547e383461f8a434c3bf10d110ee1df843a90b70efc42d4867877e219aa13c2c1284d50ae29187b2a7fb0e5c9fe52d9808e4b62724c5c11c914f9e11393e6a6bf14249af52098b7a48228d5c0452355237603888dca32b46543b5876f2139505e2999416a543166c95053ed878a4fb2956c05b25594bd611792f488d310ac2345187810a461a8e4c05b239150a688090fd0a461ecc0c5871f026a133aa13c3a90d1607bc8a75425925a508e446805ea6430e5c286882d22120604990911ca8430e6c097870f0609507e0f591c0a617147c985541d870e0ebaa0dc50b27355066291910121fa062c18a87b2a82f0e9c07a8196a82b146c29d54138e1212aa9c8d3910fbd384628c912a9c1f384470784fe901705a440548c5918a062a18cd0fd0f620c6443c5411868e0eda9adc53507561f040aa935b24d92076055803d1039503e29d940d9eee1eca788c3a11e21502e3849346a81305541d18334a80f0dd41b281bd05014c7615b82bb01664c72a02c399262b4c541815403873206f498a9326a8030e2c98853fd8a1a060a9fdc183106a24b43d053f38a0e14f2907c743241d49b61d5926ca5db01e411280a6a5430164950525f8af2497a963c5c903f949e62128468a40b01e42e492ec9cbb165490241b985e206e20e8cedf1d0609d42cc836906ee397418281d0a3bb0c440f351999d763aac2018ec89dc705c42674e9d80ea118a733c0731ccd162e023858b1fe139ae01291989ccf16dc8ee4e518b164b1a726c57d1ff5392631187b90d4e1a426efd16f0f4110862108e828d6f014c73344219dbe392421086b71ca2377a35bc42104024ddc02b8e4d0b1a09d435b8e6b1d33158c3294e6b8b1a09d40e886b70c1a1c0c32a44218842080477185bf23b20a84012808124f207e2210c4f30cb608049f38dfb09fa39ac21084669cd737ec27e84f30cb611aa72ec05726ed395602d93769c9b3944100836906ee377c18282751e1139267248ede9bf701f49f94de99bd2395474e4de99bd24fec6fd4e499ca237d476d82151d31378e7268dfb1bc6082c6f44ddf9c92)))) (q (q (ReplayFast.packedGroup 6 0x9046e683b5110644044309501a9222e940aa940924da076406b8292a9f7066c0bb815528120e8c1c083390b92093473581faa9d33664a0d8c5ea2d302748b48db2a9bb142c0c154758612518e7ff84aca8931c9c4d5541189ae1eca9c5c2430335027604e94e8a6cb4744a154fe1a8563f840c5532da812066a8c1d3a90061389e09782d929fd373e44283b49b2305c4936819a920306b4a52409d813a1eb43cb89010fb5304e9bd91831c45090e0ab9416813b090c4808e271b9e1e5c172809d1b2211cc124839907161434a6a8d33076a221489082c11826176c046838b28220d1c442888928ea44249965121a21220b428693fd0f4202fc31792ba9c4f066c1218b6b8d1e389a480c24305162402130d3e910f9090e13082430f2e1f6a279d109105a0e642869321224a4ff488e87a106ea045c05f86dd224107e61c583b5110a07e41c583b5110a44249b2882d07320dd4286912527fa518c3d0426184860984279838b28920ed4442882d2a020e2c1da888322020c64442882d16d60e2c1da888321fa0b5c1d1940902aa076419c871f0f66145c0cb80d72715512602f8885105a5122279c4f304c1530e2368104a89b1e541268380a8770e640e4870706050c66291948684c30984a74429586320a52997c65b0d8d1ff63fe81049b17248c4969419222109860cd8261120130360a9926692031a4c1c5890084c3017c442882d071650ec02f88852212098406b839904860e2c9978db326ca0c14183836d035e035468c805f11122154442882d110643f49858c0d27fa0d1c0ed80f9042d0986349838b04c224061da850d0732095c44294fb105a44249fe911d0f4202b42c0890084c30e2c02f8885105a50ec02f888910aa2214884888321fa0e64121838b04c24cbc9b294ed060a0c1c1b681af289a530c68c930b181a076c6c554c381aa055c0ba942580ea029a6c5cd8b181a0d1ca12544d9a663644609834703b650960468216a65f0e6416381bd2899098602f88852212220c121943304c2180c9b287850e3e34644d58bfa84c31e5c3ec424384860e2c1da8885105a4cbca1294c328760e2c12183b5110a4424997882d26ca0c1c0d7942510ba317c31b824104c14cbe279932ea96f0e2ca6e5463822e02fc890c62f22414cbe0cd82430a6a0eaca3180d7032e05b41cc838b076a2214416910926ca4cbc1ba8304a8c70eac29a824328c650dc32d879705ca1eb404e838b2a0a32c464e8473076a222440987fb020a1a84043808d0b9e52dc5de55058486518c32d838b2a0a045ca83d4d3224954161c583b511062214430882d22120a5c11f932ea8c70eac29a879728de24143ef87810efa5414a3783ab0a6a241416694c4a65f0e641c59365060e06f4166932f28c554160de82392a0705cc18342438cfa090a639c1c90e0e0c1a121c2432a060b5c9be950507160ed44428c73105a5402639c883110a44044168c72aa0b0b5ca04815503b249b406b938b29b2308a9c5d38b18bd540e121879703360e641d282d70f2205dca378155227a1d1c3ab875124da52340de932706020494095812f2976157c3894243848653a2639cb6b2922511c6394b6ba88e2daaa80d447184553fe0a6933aa97703c4a5d544d86020c1ca269406a9fb04fc29094eb875e514e881818a935721bc43081db068e53aa373c1bd0469090e0cd946f0f921a4c1c583b5110a4424121850d0dce1e82121c38b076a2214884871f0a1a1e8468c838b076a53f4121824506be068c3178885221220b4441886f04ae1a4c1c5850d223a06049fe86dd0b02045c06294530c7a535c47c8323263e0c84037810913561f82373c885221220b41cc8257196644749fe94fb0dce0304480c61d0fd6240431e54fd87160ed41cc94fb910a220c3c4932124870b4443c428f86be0a3c19040f381e6490aa7cc17905b2449aa7bc30129eb1b7408b94f38a1a0e5c42f8180a9e31174228842ea9df0b6c3679326a97b03bca5e54ed838e04ac18354b7837a08e2a48c0dd28bd5236a048155296e07ea9a0d3832681217e8a4911c9063217c418544d8c5e523204ed49119ce02746d9944d033653a41c59433076a220c43788610f92535c33e946f0e3e2fec6528d1903b64c7c192835f026a0a4c06b926ca9af53b4a6b8c10a9db0d4c1a38d2ea9d74c7c1af8292a9974da4a658574a9d3536462f54e78dba1e7aa72d05f20660a3c43c54e389460c12a70c2870d7609faa6fc3990c920724143544d87165134279c2d7071613caa6ec3b5264222129c5c05f04824e2c44154db8e260c12a48c09d19ce36cca6a949103350dee161942d06f5524633f83a9071651bca48944da89a317aa6cc38b289952461618249229e1724a199490a9af0d245ea54d5a9a2066aa69c857076953460aa9416a99f440c1da54cb8bf21b1a04ec09d0fbd303e0ab819a8f3b188c14044f3876a22140fcc399264102762798ce71b661e7460787bd0f761e043a18747013a0b2c0fc80a5299608eaa66cc23295e30fa04ecc0f0e8e1ef43dd8781013a0b340de80a50472532e482819aa97703ac0184905a3662414a5bc07d24d9027660787470e8602740fcc1f9298902760de8235047a02744825425a88e31d2607d46f03351efe1d2920c8f3b36cc67384f30f7e1ee432d838b29760b2ca1283b511121fec607879d0b9e) (ReplayFast.packedGroup 6 0xad48a780d70cb65276a4e8e22a9d301e48cb54e580f207f2a6bcf551e3603e47c554cd88021792a62c23d046a528e03c91b4a943199418c949da1fe4deaa4dc51f26ad522e161944984920982a1bc3a7224d09861d38260a85b1d34a13c169067150861ba8300a82314ac1d2875904394f5699f93d4a80f480c2665389a71245b40fb808109a14f568b6938308c94dde892911d022e52729b7c53507560c5a995c88500bd45de1ba830889d70e2c3cf42638eb21f0210ec67d0f81074644183b6813b074404e8389043909863409176843b0ed4442882d04c5085e110817483a3085c04e870329da0e6c130824903a206f499382c106da0b6ca03827f0c9a191406791a900564ea48ab82b483a3098404e82170e060e6c3c7821d26560b5c43e830309d64dbc0e8532b87120ed444190fd1a324c2c9c58da284c3027410b870304c206f4995830684c3027410b87cf043a0b349bb83890e060e6c16b83030f1e0ed44418885220220b4652831904c218bc13781d107020e8c5ca42618e060e6c16b8305022e09829bbcd1917f632941a381db1b5a40cc332933f20bd085e10b932b825e045c1c48dcd0a163662994c885260720b40c0508982da505a130c39b04c1314e05f817c84c31eac2808180842f02743c7821704c202741cd821705ae0c040de83050e1a1bec3c794fa86f74ca41834217842e027410e87ad0fba4fa4124839b0f1e192c161942d05024aec0d381c703360e9c89382db06f6033c0158676842f027410e8217073606f418082d11a32314c65283b711060e2443790fd0f1636bc43c872712630a3c3d84217a656027410e87ad0fba3464a6b83b7110a20b444190fd220224c418c8216926332cc393838926ed085ea6b83b7110a20b4441886f21fa0e6c1c493d5042e0c0418382d10e1e4c7c39394dd1b85085e0d794d7076e220c87e930b11122154442882d27aa076c10c8217011a4c0c07e941104e63edc8198911267e4e240fb808120aa42244988fe6a8233d443628f5ea7ab30443939377a822060a995c09d043a1eb43ee94d7017e192c8b48d19194a0edc0d7888910aa4c0c07c8bfb03b6085a981c88317f651246d752678e12490e0978306a2d30e64a2083009f2f021c0ba4f8f837a0b1c1414e798c0610da73bc3890a163736a698180843b36cc04e87c30439370638381c5060d027604e8db099630fcc2184c778fea2422128c251294d31d6a4d84cc920b10f4341862c85530fc4218421d813a542c8b4821d120a1f7c6d982d70736066c1d0817702aa50241c082a924d92ef641c9490920b0274a859169043a24145de4c238a42441a482cc750fba066c1d282d7073605dc0aa9409070249b40ec823f01ae0e241da838911062214430882d10ba24141498c2298eb1f740cd83a507360b5c0bb8155281214d489e838106721724126948d264e1e9e3d39133274d2ef610e82d7013a542c6e98cb5074a4df41c48dcd27d254141da839911060e048808861047e540210ed169043a54445de4c53869236ba61fc1c3060d2ef61db8885105a1f7c131c389177a20b4482885d073653a462f870f018e098a5dec117025e06040be850b018e31a2146c535294649b48999266843b0274a859169051a1f7c3ee824907322ef410e94d7284e44dc9959407035a0b6c32287a50c9a15d4a76802b019d08763ee83a929f21f7c1cc8e770336449c89e82db1b5a30fc10e9427280e191432693d4987f14d41cc83a9227a53e4387812f0a2653b41839133297a0724a50948a977b1f741d494f90fbe0e6416094d727d2449c89e8dad043a1c3c097851329da0c1c9bb87aa843b08746d74bb3817e0a1a10ec389076e2214416888910aa09245fd8a731b3217642858183030202fc08b8bb3043a066a5d9c399298908760d781c705f24b9c10e94bd01f23e5c24b8f8e851b45a4981809d2a160a32482c51329d10a366528bb307120ed444387f911121fec442882d11061f7c1468bbd069230fca0d939b048224146914bbd98ee506c9cd82411b86241626d8904851b1f7c3ee82cb1cf2066c29a83ab177a0c5c1468c3f283609044828d2298470e6c61180c7283605f465781170e1e098e3d583070c5e098a146ce7907360a3463b941b0482370c482d42110f10c5e482943728dd0a36819828d046a08cc2e7817302e20c1c7f386dd063a1dd2146d0331cee39e40e183171ea203348db80b51f060e041469242862f40cc73c80c718a6416c1178f1701f203fc7c186a10322196c7f3831729c9314e2e785d7047602946294bbd996231d4120941b10f250846e04bb387120ed4442882d11061f7c1cd87dd0596535c73c819b2a2640cc5d994cd018e506c9cd817d1ea2045c5de870f060e1adc28087aa977b32bc0ed8d2297672ef45d98241283621e4602942185a25082a89c3ab0a6a4cfc482946ea60745a404e950b260636caa88cdaf06923462a87c2450cbe0a5a981d3030335531614387a5060d4c0e1c483b5110a20b43ef839902ee0eac89e9303037a53140c1817d0a16045c6cc870f060d531653981bd017e53143d2950ea98b06f41d594ed264e0c1c16c94c4aa1f0e6414383ab06ea0c04092812b298b52eca4f5303813a535c166916b1b5e2feca6285d92606416aa86c36f050d542e3c8878f1ba554260f59408aa0b374c65a8c7926fa)) (q (ReplayFast.packedGroup 6 0x1cfc3a49368a037171c80d564589ee04521c6c241071a0d82ae3c52b2b8e50ba9b2c3a103d6148ca0f9365066d4ec616983af27620c82b21c39d070159069a28838abab044427f5125abaa4492b1fd34510214ece1a093b2ac7b070411a54d38712534ab1dc5990c9d45661c791588e33166c38c5159a2b2574ab1cc029004603da2e8c6630ba21a82ac2c6450c9a51aa1afc35f05a2561414956378e8a47a2b1ac7470f8158ce0aa833aac0b581419d56318dde3712b17c5310aea51ac34487c0ac5b076432d8298ac571d648f456298db2123c1715627858207ac1d094faa4cb138c9325625858207ac1d0914e8923124436d5623a2221ed2b10ce1b0bc1587e0138019019d304e88090fd182558761c296028f470294218414b87120ed20a3c62f0dba1e8a005c14b0016051ab0dc3f1086d58663c78513090e48f42665617871244e48919602ac2b20b4ae95149aba645249af5613876a215cae9561182aa4a72888c3972221544e38f9512ac0b035cb025111926624ec9a29110ac1f069c0d48234ac1b114494e515982424562b05c049019d582616e8338ac0f248c415838f224a0ba488e560583b20a6234fc62f0d3d580e1a783b2ac031cc446755ff8e52233aafdd10121fa388c9bd80d72bf557f60528174ab0356041da55fb8cb60afa43fc15524d9096612c887eabf31b3c3af4263874a098a370c6e10dda155a17ac1210dde0bd2afbc5bd0ae90b9e024805102e9097e173825eabeb07ac8a055f38c1208ea9a2c39726894b8616e941e855b0ab497055f1823204743f9535b8e8e4d6aaf2c5992bc957be2c981d4abdb0b7caf5c6f5234957a608b81351f2d579e8808e22abcb01340ea55e3a20243f47f08375182557863a6815d096237642685143a28620e2aefc15d2bbb14ac8f453b3a766233aaedc5910959576638286f528d9575e29991e8abab0bc488e55d3871e142c0908180a2a314340909150a28f0e5c286882d2212451a98bc5590e29451e9fe91470f414ac600f8015019d21ae2869317269920be02d92b085e720bc43582f2a68b20b4884912505de4472191c13f0a420c8c9a2818aaba30e2cabbd577075d573eae78cc5069a3402ae7c343068e333a8acd15905e957363828574ab9700a400d80ceab930f241e184a69f2720c44414f5f9ebe3c9407c8f92a8db1a14a3655c788d60fc424055c580b20c02ae1cfa31ece03e479855c1860a015c18155bf8056007406655bd8a46062aaddc39b0e1e144c3d555b980924bb2adbd59f009a0c02adac40125b1507642b941ca6734ce415f54958ace1704a4a8030ab67164c2c78306ab634bd418355af87e2501e2959406ab5b03d434082b8a7034e0415c45638ad6158c3b141cd839a0c1aad5d1130f6956a61279378ab4f06ac0d482b6ab1f03ccac755a58ff61a72ad1c43d23f1568682e901104ba3d42acfc3012afe074aacec5990ca1566e0f782b8ab330b5c38386f728851cde3ca8736ab2f1a1c3468574ab2b05940af8030ab2703d4a0b8081ab16020415a55918b7e1e12a84c2d72a11563e15c93a903e600c218dc52328560c6c0c554898f265222ac6c05100a60c1aac5c2bb056a17140fe52e181724b82780c3ab0a6a1f0493684c908c93be677c8f0101f203f47a95589891e13faac3c387076956160ec8334a9cf539c183532388ce119421e9322a85b0e8ca16558394de29cc0185581a1ea4c2a7f0c523220243f47f0557f86021674182557d8e3e1352a2dc2d728b520c687e942a84cb20c4132429590c20a5261fc12b187d4dae0ef81dd26d524c687e886f126221e2abdc129060955e63a38338aaef448c88e542785ae509aabac7070dee50d29bec2d726f9217e42f9446aae7084481c5571a8e20e02971c4fb017610f49714e7988f639e2ab7c4f709d212a2781c0ff1e0554de2dc9536aadb01448d648c58a422312ab2c24905820a02aaec6832ab943ae8758106a9bb0e24a6e51b9a37200548d45339922211aa80ad565202a4ce478e5565aaca0834109900caad70fc426648f191fa23c29b6c15926d955a61ba82f90501559e0b98232aacb3c2c1038f0eaac704d4a0b55018732071ca8055619d060e02aafc5c50d21417e819829120bd557634493a6a6cb1c7c09a9364aa3b16eca8e875eaab7076c81b52c789a201e496355598cb64deaaabc7252631555608b9553872e4492aa8c3f308c9553e246873f0dee52e2aa6d3692a97529c2ba55498d1e0afa8e8c52323a24deaaa3c0f5057d551622e84d0a2430e5c890554385ae0cd29bbc39726ed4fee1cb850d27f53e260b882329e8752ec94e47bb8ec61eec9924f019e023d0c07f8f88aa83138c273846aaa7f379c73d82151d113be67808ef901f63c62a9ec713060554ee73d8e5b0412379aa9cc9250c1a54de2dd87c09fb73f6c8dc8284aa2304d4a88553583b60d2c819553387e254c62958460aa5f0dd413f552d8a5631d2a95c58d0b1e5202a94c5c900fa07eaa93c5bb0ebd4d861cb9125106a4d82a92c075014e005c07b5523892613faa90d3fd21d60402a8fc521261604fc8e8551d8aba1832a8dc2f707015466a5d82d90701545e0b88338aa2b0934a5355138dba1e12a88c11702e9479e29994bb032e119c0a991e6813b02746a6550b8c1208e2a82c0bf22d113ce1cb84f2aa03012413f54fb8492) (q (ReplayFast.packedGroup 6 0x10347984b818a624d048cb83a50f812df61cc826f038e52925b2c59728f515ae32b856b09250a365be8b8116ca0d245ae41bb82560172086c7c90f8a043436286bf037611ec3f685370a2a19f4298879102ee0eaca37949f24da48ec0ab815508d6521421f886d060e069c1468c3f0a6e0eaca4f867d28de14c4936815702aa521443683070a2a48ec235843f02e245f41d581770f22069c146805329ae59fc7878ad68377043422585370f8a145435f86b90d8a11ec33e85310f221eb4349819b0322467c89981bb2c1e5a6c0ba809f07be0faa0ddc537033603ac0c881bb18ef582c335d21102e906ee29b819b0a621e443d682e5259e00fe7aa907b20f2404c83b803f0b4a18642c2825d0cd631dc0dd52cf8a6e145489981a72d364b8cb4f43eba0f641947f6907920ee419c2d2861900e210141f593c30cd504363e4867d0a6e043423292cf0d825a82b51c07b009a029ab50c19b075651bca4f926d01aa171c0b8815524761d8c21c86cf2b274b9c18352cf8cfa043429b87c50a2a1f240cd853108ce10fc27e84650f220eaca37949f24da171c0b8815509921d8c2b982db0d9e0a34406830700b630fc1b395931bb23c6c82c903704124b3a086c537021a066a971c04d28494a5e3c882d7252d4786a42886c98eb146429d431780de4772086cc750d821aec298867d27b61f143e483ab28de03d4086846109ea5a8416392e32d460c5c11c809f02e603ac18386cf0e261584a5d8c0d23c15a8e33e853128de4f6c16b875702aa50240d482892d3605d2971c4f501ea0eac0bb853127b6069c0e194bb05b24b8c17d819102295a863c885310cfa4f6c1d580f5059209a40bb8399227a03acb4d91692c165a7e0c88174ad3704acb4d569d88e22b62a8cd5192d3a081c1098f14ad3b3c34106900eaa3340a479c8205209909a60bb8399227a09a40e39518ad370494a5d56998b361c4a0afc39900aa0164a40410d8cfa51bc1d58c750f8a1f2429887910b8e115407881770a6e145491e967d0daa0ffca4b8493021a057caa1828902e956c659094691681540e33e853128220e941ff87570f8153be0e4858f2809532e4ca894321e6267281cc38903053c3ea6590332072085478754cba9963c741058f16a9970834104905a98eb31d43f6548da1e6313a98ac125025603ca63ac5370f8a1454298867d27b61e440bb83ab28de31d41cc913d291a1d543a7967d26d2438c36385750b26163c98a548d87561e440bb8c75073244f4a658531291a03c4075867d28de14dc3e2851527b61f242b194852d32118427a83ab0f2205dc1cc913d28de1f240c894ef0d8e223ca76803105b2540aa77d4852a6e1d8ca77861098eb532c298948d01ea19f4a3780f101d605dc29b87c50a2a4f6c3e487912b62055c63a967d898248f2ad8c3ab062e51bc2b194850cae1b1ca9b86110ec615cc16d86d52cba00c46069503824a0452a65c67d28de0eac0bb948d0a624f6c3c885372b620e6489e950307e21d543a790e32995540e1d5879102ee0e6489e867d28de1f1428a853127b61f242b194852d320e643e287c90cfa51bca4283ab0a620644a8187632a6e59f47c3842eaa070b6ca81817310195a6622a901aab6319f429895b107e254cc27a969782ae1332ad8d48d0cfa51bc0bb85370f8a14543e487910ac6521432b86c70bda1d8c36a923d0f9251bc2b187c5290a195c36385ed0ec61b3c0c8950302e656c2a81c43102ea04ac7c3548d8fda03d433e8531074a1f043ab82d728224f6c0c8948d2a8606a4b4b918721c651ac2fd81c50d8e08f44479502ad2f0e9407a867d0a621f043ab82d7291a02943039683ad0608f2b4ac50509d55a4e24391f908861332b48c4711afd5a3e89e94a5a94a0e02967cf8b2d0e3eec83d8f1b206e41ac01b92cead1b15942ac8712aa7b069c0d6953cad17139c23056898dba51a61c5946909d541d683a8f19206a41b482b876f121d54f62b985612a795a1e8358f1b08224192b42d40107162052b41d2e708715a0683c8f5504ba404ab3fd0771e361034833567d814259f25c0c353068e2e02b3ed49708aa10da5c4d04121363d848479099211616c40f24b7d96be2e241a58b7cacf740dc1888fecacf316c48e9549788f654cca4b8460acef2384b3ac88d076d59b628285031b3d536e0c681d1a20207427cac4f508d5203618286cf101924260c894bb05b24cea406d57f29b51546440853e801359b484d8f950aa20024406890895db0e1c1c58aecace711c46be47fd8ffa0edab38c46b08ce11ec91d566f8a3212eab36cf951e4e03e47b055cd8ae2159c3b140218042005409946f58dea5732b35c46709fe1224acb5113a2264d9aad2d5a5126d59a63779158accf121ca145145a28a1e82b32c2d3071905660ac81f3067558c62ce8714ab9f0f842564cf199e258c467a4cf18dd633c25ead5cf17aa2f2c1a08be2821f0cac0875663809246a2b30c027004203daa3cd13328f213fa0d8c1b12021597e11a8233014a182a7e0c2ed05d63f02087c10f2cb559760e1809f0465596e36b82e2a8e7076c1a59473263d59662ca871aa5c3053c97056578e124b5ab2ac3f909a13cce1038f32abc70e84af14cf18dd233c2b29c2d322b159464419586ac9f14aca1449318f1624c2b26c3850769592e1c587a0ac931cfc24684caac8f) (ReplayFast.packedGroup 6 0x59164809644ad871e0c35a9405034e5482ad8c537033614dc22795b102ee14cc36293db0eca0e645c455b18a6e56c40cd54218732071ca76942106015ade1e485710ace1d7c26a55b18a6e1d94227839902ee065489e819101e214cc01f87d90c965a7c5c4812b23c65aac2b8855f0ace4ee48d68f8f0d7e4acc3ae8f0f1eea26da6a3cd47215a101c85d558d83560a02965c4051e5d351e2068413214d15be6a18cfb274a351a227c44f0d821b143f6853301ea4f6c16496792a41113e96587cf021a15bc236844f0d7e112c4cb87ecaa47416478d820f2025265e3b485370a2a05dcb47966d2d3e265c10089092d3644cc73f8de71d12563473e49978322065407880f501ae4e0c78794cb2d36251448d89968adf4b2ca9187cf0ade1fb283ad0751e1e5a722b7c56f2d565a7aa91c10d25961b1c3c195232b61563603391f0aa4756348db513588e234ec6c091352a4551c62f585f70f061ad4a5a81ad06ea552a965d6b507361e3c29b819b0a664b2c36293db2d814b2eb5a85372596066c0ca80f101ea05dc1cd878f2d6e1afc11d96c10ace15b48bd947123155b060cd817717114ae624792b8ad7f2b941c996bd9686548c59056bb88e2523469d55b1ad1e56c2965c10d2d6e1afc362846d0a6e141c0cd80f501e214dc0cd8191032a035c96593832d733c3c56c5383a706465c96a52cb8a7e236c40992cb020a023448d8c4ead6f5ad41cd878f0a6e066c0bb853327b62e22b5ac03f2d6714dc3ec56ad82ba550ab55c53327b65a6ab4ed69d17d55a3e7ff83dd1f02166c183568ba3221b1ab43d3a5162547ae2ca91eb0cad5a0e2c78593060556c683596871e363d5407f8b2caad3140c9d253418b220f8a086c10d0c0e11ec9a08436a93f14142818d5c9acb1c9c3988d64a68304349a082c50c0e527aa91c51b1f9d527e1e28537293e45b411c81a703365486b4d969ea93f066c16b969f281206a4b4d549987123f3a9a0c10d0c0e11ecb41410d821a39e49a0415f80b6057aa10c3992ad14d0623d810d086e4d0423d810d0bf23e1c21853cf85020144a105341821a11ec21b8537007e043423d845b0d6a17b49e7825126814f3e22d87bb0a66438c9a0c7d92307006c00e856b87364e9c3d5445b89c65a2a086c56b26820b0c6ec8399021a460c3e785070d8201fc1e2847b0a6e10e40cd80eb2d3e2404092969b1ef20c0ca8c86dd2d5904368c1856b0d820fc422d845508f614dc9a0839905861eec0bb810d08714d062b5853729320b228c1c56b0d821aec1f9807f078a11ec01f853723054b3e28d940ea307066c3ec876502ee065407a80eb073644f4164969b04d2460cb478901049a4e9c1845183873644f421c839b00aa057c143824d274d15ae22d845508f614dc8c1860308721b1c2cb8e830ad63e1a8c1c537007e1f641cd8765078a3a0c5c4c19b032a5a7c89e969a92ab404c81b82051e3515ae1f8847b0ad5191e2ae93ce8ad7006430187cf0872165c28a810d06d60e642b584fe821b1f3c08643eb8c8e3e1a086c01900b2016c28a830106f20b6ca91403f807e0fac29b8d90807f14c433e83eb007e04344aa847b0d8a1afc0978909047608f40e18fff17125aac2354b89825e14c433e93bf010a461c9a0848725720ea48c14b81a366132a4aac5310cfa0fac08687c90a6e119c23284f509ce066c1d5946f293e2e0493643eb807e0fac16386c50d8204343e287c90cfa1a4ca9096b30456089404380d30a624f6c06b82010a6e066c0c8817328de389c04f96a9060e52ec36e87110dfa15a41f08763096625545c490c521923f2c82490030b4a474a4aac5072b624b3c4aa56b3821a5ac629b96a5033559e60d381a904715486b58803ea59f4b3ca908a80a59f031c4e44909834e4b3a1f5c90908961afc35c803f021a19f434985370336064471393bb2c1e027ca5d83c30f5a0faa484c67d007e04343e4853127b6080429b819b032251bc09793bb013e24240d68573035215a4a048763096606a483d90371fda3eecb3c9058ad63043429b819b032202949dd56afa8ae28fab56c9b928d22672b54c2d7074a0cd2943c2d9250d15be2b0856f0cad4ae616c92b8a78f15649e353f1893a48f201fc537007e066a9f5d17d0571469637e91a4a73f4ab425482ff094d1eee00b801501ed00fe08687c90cfa14c43d6869305ca0eaca3787bb08f61b1435c86bf27d6527c936923b01aa0554235948509ea139c2548fff244600fa965d2cb273d4fae33e87bb0d8a03c435f86b908f604343d6869305ca5a9497193f1007d1eee33e946f075604343e485310f76119c232949f24da13d42738b818b8e13240aa84ab0dfa1d8a3ddc10d0f765ab497194250262013c024867d0f925aa407880f517025abc1cc93eaad5f19f4180837529c24fae16493eaab6311c4ad853eba0ee3d54809903720d641ec9f59064ad5b5a9408656ab89ce13d425456a98a620eaca9b86110e221644a2747bb8f760432b53c399060955ee18383050732074aa4bc6fd2af551f61cc947c8f7719f407880f5170214c49ed946f07561f240c8812f2d4a028448495430ae615a4a4b84550f755a96097969ead431bf4255567f822e4d82a52c8bb093151eea6781889a8b44746a253c3a1323c9c820820d171143c687883b4a683540c8b652cf835208ca908d0b7218a))))) (q (q (q (ReplayFast.packedGroup 6 0x3e8c798904921520a442098bb8928704340bb8533001214dc3b2803f0fb20ff4035968f286252d448882b88c83146ca6543fd8c960e6435f86c10b7a119c4de84e7087a250a1f5d3091a29064e79592cb1e7101ae0868533001200fc29b847b2aa2119c27384fb087a10fc1cc853302ee1f6432589432306033c9e7400980d6002408681930e120ff435486af01160fac8a99203268d0ff600481930e1201ac299810d055a1afc04583eb04aa11aa1f5d23b27750ab6299870908ce095609780e483270434299800900d65ad4add870f0a261ae4353846709ea4bec072406b801214cc086803f0a6e11ec03587090c0610e41ea812f01ca119c35386b1060e069c95689a90475039627a84e7095501ae23d85330fb256ec38785130d4e119c27a934680130434004806b0d4e14cc35c8467087a119435a80e50f9e195c38385990f0a26fc91d929c81cb14dc01f810d001201ac35385330d72119c27a93bf08ca1f643d281930352172c04280e50c8248eca5c4193821a002403586bb0d6a08ec4cb406b8d4e14cc35c8467087a4efc35a95510872165c32b87a507360fac973801b00b2520c3204009821a0ab435886c10d8a00245c4968f0f9e59b4232803f0d262fcc36e86f70e0e064c16294d11222034c9e1806b04aa146c29d88d722120ff423896bd07122c821fecd7f09d6351212ac2551b0101ae8628f31042a01aa12ac4711685064e2998467087e10f427d84f508ca4efc0bb82c9281e0954b3c8239221615d417f82f905fa0ff40c9838097e75a3cb36853308ce10fc23287850e3e48ec94e941706da0d8c164940f2b820804068806b226a4b3c5a1406ba19243148548f671f463cc4824841300d52e262998467087a4efcaa884390adf4b9c99f86f70e0e15d400d8f868013043429982ad0d621b04362846709ce10f429b803f0fb250343868bf30a0e11949df81870d2652d4a25828b282e0b1491d8009293215bc5c48e1f1aa1526628d945b8a0e5262004c0d30a0e36040048b891c3e4314798821518392e262388b88a8970b24a0796790472442c83a540d87361eaa5f9c4392aa2460c7c341938062064c08a4909a81a14f2156c2ad28b6181411e89090476512c4d492dd021a2fcaa70c389252b0ed494a8884935311ec21b93cd0d8e498caba867522ae26a48b6533da67a2352a31c51b0f65516ea2d847b0d7e0434a3154cb87123e7aa5ac3a32c21518eb478bf2a8b70ab4086945b28c61b1c931867902ca3c3c56b54638a661e04354946308ce11941b184f5253a020c39a917ea8e310fc2314ad7a0d641dc78d8f8b082a03f456b54638bee1e0c35494b5277e0b6ca38545b855a043430186c724c619e40b28f0f0a0e532c3018439279a4ab4aba933f860e26fc0b6929c937f0db41b1830282cb4cfc0fd83a302ca4a72156c9bf055a1afc11e81c312121abc23d810d007e14dc3ec945b0a664efca0b83a727523032a2dc23d038608ec4848533277e503c83a846aa81f45b44059186a0eb0e6c273843f0f56303417f817497e7034c83b8f1b20ca535c2098b2c937f0ab435f847b132f5a3c01f907720b23c6c832821508262fb45fa8bf30a06146c3b7940e855b043401f8537055a24244cb86a90d0219e433a823b289614cc0bb87d90eca1e9c4a184e522a60f14042915701ca46cca5c4997855a24242998177021a00fc29b846708ca1b1c27384fb087a16f43ec8943873626fa156c2ad0cea19e434086a90a66043401f894322a6034c6ec8ef92d71250e29b87d907361d940bb91330f561c3437d87a722ae06ac787899f132d0ab6299810d08ce119436384e709f610f42de853302ee043401f85370fb20e6c15691830f564a2c3d3952329ae250a4dfc7a70f5525161c989018a363e7a15cc2b920f63c6c83290771f1640dc2098291041a2ee222fd6770a7d0ab635f846708ca10f421f85bd23060342086c45f0a0e043435886a9055a50c48eb8f0f0d4e0e644de845d0d5e196c01f8537033603ac0788437128a55d4b4d94ed120125164a289a108e23dfc4df5025a5ce501222fc537007e043435386790cea117c15683990d6226f43b287d90d5250c48eb8f0f08ba1abc0cd8177032a06443d39543086e5b04b4e96b72b9a40944db49bd834e5632156d6b105592406480830493531d043c24997936a26a44cd956913790ab629b819b055a1f3c086845f0d62117435786a9007e10dc28389972d765afa156c537033614dc01f87d907361d9408682ad0d62117435786a902ee06544cf94892456243411d82e5086e41d29c1d463280901f603e9382a84313c427d8460821b14dc086819a989b0e5c626410dad4a04329e7c1a703565382943c44f0fb1478e06781c7279d46b62459286a34b0b6c8d24b89967e5a1c5a14b7d882642a24cfc17728b5113e32595ba84d3141c48d410d8a6e066c0c8819501e203d42998177089e0e64086853716fa1b0436282c727b65a3c9c182692a325a74a908b891d5237cc7688413133d09a629993db01e203ac0d381c704d25aacb2291e696fb56c43e7844f073214dc5be86b90a2a5b0c14191ad23c65082b61c0eb0a6605dc1cc81a7038e033c142837d226654825bec191032a14ccad8844f07324f6cb6186c716fa54840d596c5ab9609fa5bec53327b603c40758177034e071c5be94bb2d56) (ReplayFast.packedGroup 6 0x234e3c987911c86391c71e8e3b2d721d9c3af84b30ed20fb48f696a480070c4400188d3244a3b02001c7930f22213c428830b100a000c04984b300761d9c75c46518f261e447368e631cea39843af857d00761da448f43599cd2168cb5e8f0709aa08b410083590b823bc47018e471d8e10349128851222e2014476800101264a0c70c80371dee09cc9d58e3486b3168cb5e8f0709aa08b41bc8373066a08043c885cd06b20c446ee8e431c7a1034328876123de3222328c4f109ee13321acc4f109ee133410085a32496445c476884f1ee6156411696bd0f2a1e3c3c887610ed23afc1ac828b05820b1432889211a1a37f47008dff191b15e434a85e09243168cb5e8201124237f48f98dfe924315642d18921191a0d5a1acc7910ec21da410085a32496445c4768851100a213c7b9830b0ab208b4b5e8c8906b21a4c1638a1719213436b5e8201081a0d5cb5b82e523913246b5e82010a9e37f41ab8093191b0b9401981d699133774721840d25061df4722435986b2100494243598f221d843b4878f191232347008eed081a000c1ac8d11271a344a646c791191a285c6894c8d8cca285c6864c899912285e76e840d1bf113561bc8373066a5af410084f109ee069c11d85932d96285c2d185f30bde16e42de84d51dd23c1c1b98379066a39ec73f837d06e60adc3c88c911c6e39c418a84b9191a34ac3328d289923025442888a32d0e38e2646cc91191a1c946494a17834e0de41b983352d7a08ec2c996cb0f2a1e4cb5d8575078a0de41b983352d9a5b3c3048e9b1cd20f1427884f709aa39043c88311145e285c51187251dd15b3e27884f7078a13541bc8373066a1e445068a5b14be1cc47518e750622391ab66cdf91d7e101c75756cb8f2a1e4c27887910b761d9c9dc8574ad933abc2078eccad8f112475456c39d7e101475756c18ede3a6ab5fc41f07c15af61158e849d1b170c74656bb8f2a1e4c0d383c30b3e15d2b5cc5a90b56398a9eecee127ba3b32b5bcec11d62101c6fe56b580f2013411080a6ad63166ca2456ab967a18dc5a056a58afa10148e5569d8b561792b43c07109720fbab3cc77f238959b634b861904ba18f29e7c505279d5916281941486b70ed41ad8296ac2319947bf55cd8a3a3e7aad8c3950c6e377aac6c7810c2555d64458881225555a61a483aeaa9b0164aa5c04f02e9548e41581809097212c900499b933626741a08998aa4309cc956518d8b6e463284bd023212e3f0e1788fc2aa270c1c08b95078716541a9c6c51f271a017aa7fc50f094d538e1018f129eef147429e8f772855531e2929324a9072cf42388d7aa90305cc25649098a362422a25c47508de2cb2a24c50f22194ede1cc81bd290149069db864f0f2a490239dd5530e76062aa18c51b071614f446a88d721fa44243d995130f3d4f3e1c59415259e235c4709109111a4f0e275876d07654efe16b92d6a73b24642755349871618dc9a49586a7071c0ca065347869e117a99fc6890a62118299ec385069e444a98ec38f03010ae615c8464989b0e2462651af8efa46ba984c12729fd06e602181b8a5f703b4ad4449185c21242128c68704a14b2e01c9022a573569c98e52878a464e7245cc51f1171377e2828ddea35b0f5c8d680309f2b0e247ca4bd18a364cf429d4b5f97d22f44a8f8b5ea4273cac2078f38a3c70c0c93b8300a3070e4c0c1515382ba489a89ac363067131361c98c4ca0eb071c180502581ca11827cad24f030507460e88e229a8b049495c4d159e32081481a4c1d89e2118a5f9c59b1f0d2e26a63828495af13c427d846682ff02fc0bf49978a561332276c4ed1f291e9e04183fe8ceb172c2ba42ad835a0ab215cd42f07fd0ab61ba82db2a9505968be84ca821b084c102904a801300243f6406b84a618b2004c06b0d521ac408686810cf20024a1881651e1e0ab415c86af15ad0ae635883990d4e26f435786a90a6605dc73c8439279a114caba9405039250d43c982db060a128c81242ad80d61aa4358810d0d0219e4004943102ca3c3c15683990d4e26f429981770cea19e435786a90cb600fc29b87650fb21e9c283969d23763dfc60e42ad80d61ac400483990d4e26f435786a90a6605dc21c8437279a114c15683d5286a1e4c16d86fd29c50ab603586a90d6214dc01f80090d4e19e433a86af087214cc0bb8399137a1d943ec87a720490956909925e80d701ac08680090d26095415c86c10d8a0b1c1618465055a503cb4789972a3209cc9e18b891e72082c78a4b89842a08248264997ad3a265a15cc10d001201ac12a82b9055a1c2435c812f27050ae6004810d0a6601ac5c482550ed25a3c15c8bf320ee419478d8f8b20ce01848f84bf3a0ee3c6c10a905885730434004806b04aa5124a078533171250c4b4782b892871c1c4a14b89a77e0e6435f85eb0bee1e043c186b508ce26f427a94b90add26a60af83de928707242d0456f8aea0934aa642558a664efc23d95510c06119c21c843d0ade1c2412a406b801200fc29b9287021a14cc9df8009073200fc29b87d90c9601ac2358465087e1b144d491e305050ff66a3819280d70434299806b001214dc01f87d90c961d949df817707fa250c36282c70586119ca0784e7281a13d4a5a89a92a325a745c483f92bf21cd25c4c7611c3e2ffa4d4c1a7038e41d24cbd0c9218a)) (q (ReplayFast.packedGroup 6 0xa84aaf45b38ed21dac3558ee6856f1b0c43996c11d5e15f42d9871f056e0ef41aa8ee10d2a186492f88ed11d23b9c3c286c91556238a474c35510e65b04770925f11de459c757857d00064bac71880451ff521ce15b8edc8d87234c74242b7856e3a1204bc209012d1aae00187930f1e4bacab78712856f0adc361878f0f2211e43ed42b790e623a415b86c3231d0ade00185930d56021c1aa837d06e61e4435f881f056e54ec5fa8bf10cca2ee2474c0030b261aac77248739bf2164c1f3800309f613c421686ab25c611aa427c5f10ae90d562008a0d06aa3ffcb6646ab8b721aaa3b7cebf1bf2102c7664355941a000c02683552bde20bc3b796c31d811dbe506800306aa20bc02695ef0ede101476e476fad863ac21aacc9100ea13c40128a0d0f2a13ec3c981a706aa1dbc760859319f615d23b7cc9100ee283471e80791cc601d471082e5000613ec278837306f25ae474d819704160c4419a8ad316ba03744398bb708d6175c3408bd686ab3244172837300ea13c403b819700f2000c3c7879106f223a474d83351cd23904188820b244a212c5ed8bdd16ba213c3b78f7328560d54a11893a91d3332476e8c9100ea283420084fb09e2164c4744cc9992201d42788a0d09f633247448cfb8b7211aa664cc91004a1e543c981a70aea164c76e4c918006013420080a699133afc76e840927b9288e7578ebf08063b32506ca0d0802288a52dd01b1dd128be3b78e9294473ffc7574a1d8c321a5431e4a0d9242104c2008df900065a8a493d5f10aad248676e891f834e164c1e540038006087c742490f80763faa33ac7950f260f1433a463991f650f431c48f78a0a50c2472c7930f2217243ae41e7880a46aa001c1e71dba000c2f985ef0f1e1e443eb489d9a1e33ec66483451a8519462a68ecc8007069c2c983cb045a194474d80032d7a1e543c996bb0aea2274752803b2d9a08043c9879111ee1e0447248f79cc63b1c04b8851100a48fa44ec4f106e61e441bc84f71d5e101c47b83371d2222743048a5f141a1cc42658a5a913b0de41b9833704021e447348313145e288c392889c91ef1e043c9879111cb1d740ae875e913b47dc8c6465183ce5af46fe822d1bcd0f2e3ca8793078a57da0f3c1e719110bfe0298273236d079e1e596bd0b9e08ec10082ff03ce019c8f8840d0b52194444e854e8ca3103403391ee83cf0bfc1e596bd0b9e08ec74d80030402069c3288e611d4a01942d581e7012e445c47688e5082a3aa42248eb5191a3acc469c6bd11a523962d58927113b47cc34988d31d65079e75287930f223ae42f084c90b8e48ec2bb876708020c340f3465184020bfc209857d0ca2201447a969d1cd1194610086511cd10bfe1e58e9b0f261e3c3b487711dce1674389963105fe55ba328c0650ca117863ca84fb06fe13c42748eb91d4a0f1480d43cb9d360f2c64485e1113a23763b88ee6913b3a6cb5e85cf04760f2c64485e1081a080473488dd006a23942bc857b1de6227491f48e5806a247a2f0c5e1094a4b9a46ed6bd0b9e08ec46e96bb0f1e15e42bd8e171de609cc9e348dd84020f2c6448e69081a4a34b4e45e18bc239a244ec80511a623d4349854e8bc310340338201113a00dc71843cbad76168c2cf83c32d7a173c11d8e9b04021e5427d837f09e20dcc274879106f2069c1e58de51bde068480d85c3066e380c700876f062624842f088d31a6e28746ff85790c32323447788e50e560fe469445e1ad76168cb5e8201058e1aec8e48dff05ca323497788f287970f2cb5e85cf04763b8426ac6bb11a50f2e1008e9b2d7a173c11d83cb1d7e5aec278859f034e0f0c274879509f60dfc80d85790b463ba4734876f11ee025a1e5c69311a60f2c64886951dc102563ca87910d220a2c73340039d361354001822d1db9000e26a8003012a39a42f088d30cb61dbc2d38c890e3e0804032809710a2445c40288ed191a243c17288dd0ca23aca46ec8d3045a0804b5d85cd239209cc70a80350002023c20a80f91da6112c71545e18ede32241008693058e23742a784150826103468985e10d8a3aa22f0c5e12391344e7328e6125be398a46ec76f11da23cc47a91171ee6201404b8e3700c60c541ab865105ca47247304095800613546448201012a2374688c6b11ce1237646e8065124e104c68845e185ca243a04ac8dd11a617842bc80951cdd17863b785a70bc223b488b8d13082a025c6958e709a2739a4032891291bb1dbc2d3869311a602547378e371ce215e434d80631a56179447688f51fee201446e86511a2534ae209840d1a27343473148d38f2a1e3c469409580ca025488b88ed10a220143b785a7121e0b946898913012600048f985770066075c13a82731c29344e032809510a220143288d11881a3242686c5c32d765b1a648cebf1d5e3b942e196ba99135af46fc49218f2a1e3c34986951bfe234e13a959c86b31124700400389aa08b41bc8373066a5af410080031bf239a41ac85c71dd1194620991e486b301941e287950f261e440d396bb0aea15dc2ce83591dba234c328876691a7391c77b877123b91946032879309e21e4427b84cf0ebe1da48ee8e4086b33b742098eae80071354116837906e60cd4b5e820106b25aecb668f070f261e4446980031bfa37947018ded06221d7c2be876903cd000e46980030ca1) (q (ReplayFast.packedGroup 6 0x1a5c32d862f078a11b41aa80030f2a1e4c0d3857503a6025413986c707e635ea04ac04d0006074c12b857900820d540d380950bc228bc92f88f114390256026800303a6095c27883c5034e13a43ca84fb06fe406c2d2857900da0d5450e88ff11f622644779233252616cc70c406d854e248402081e700da3a946868eb480db079c766806d012a0a9e0208ebe812b02541ac406d83ce3b3402082a71d8a01b40208ec5010e173c1aa80031d2a085421a86af17e101b601d806d0af201041aa87950f221a4c73f86b31cc65ae40328e9512263b1c2e092d10d210a9e0f38ecd08923b920f3ce851d9a0a9c0f385a500da1a546fc843322ce1b0c036857900820d540d38e9b042a178c47691170e5a3adc2ce86750bc2025c730472d86aa00ec72646c39d9a01b415386950b4a079c6fc84330c32000c74d85790f1e085436186c5182d1b0e36e84f709d2129c36289b1135910ce2d286950c3215e41aa800311de240c2f18e0b042a397c9108dd8856f382c72d42a783ce01b40208ea51cfe37bc2d286950af20d5474a8215246e23bc8b383cf177238220f3c0411d7e0256001809480db01b44698ee0812b108cb51406d8d863a2a020c1e7008201b47068e8107ce13ec27889b280db079c04a8eaf008201b476883e7054e3b5c15b8ed30afa0d5400184fb09e20f3c8b388ef1d2e082c3b88e6524be1cb476a42b789aa3a02153c57d06aa000c27d84f10b3a3a0426a92ab1da638341e7889511fa0a9c12b8a1d1daa1cb4732820b1d2d0a9e2ce800303a6013474b82151be501b60f383e7284201040f383e70d521e542dc84fb09e21e443488463054e3a02020c1e707ce000c3ca84fb0f2613c43c881a7117201042c985b90aea007494586a90d22118c8eb82a701ea0dcc3c88a8b29f6260a020c8b91d5e079c020806d1d12268c775858306aa23a473688b505fe224c709406d8082079c1f3835500da10bc6bd406d9172010403688e903ce268c04a83e7000613ec278869b1cde08346ff884f08c501b60f3804113460f9c1aa8873056e021c03642b79d1610cc34d8d7a808322e43588e8911721ac402081e707ce13ec27884630006475c7038e5b00a602540f383e70006083415b8de69367014c13991b708c5010645c8eaf00820252449c893079d0106349804100061ac47448e1d23ae396c1058e7a80db079c1f38003109e379a020c06d01f601024d1c7950f1e58ea4d0c5b90d220a9c23148b987ce079ca1048b587ce21ce27d8c1c88ef03ec23b484f809a0ade03a93fe812b079c15b87950f1e025475985990c9e1a9c439409586aa000c5f5809511711cb68eb8462812b0adc0f3835500061e543c981a70b261cb404a8eb90b76269c2ba472d87ce1e543c989a10aea1aae2dc9420812b164c0f382b71d520d5400187950f26069c42786ab0e5a1a5c75a8e7d0b7223a404a8e608d57000c1f386aa909f0f9c35494208e5b1cb44d9884f18291cb630185ed136e15d2355c71f09e21e4427b84cb16b90ade1de835500061e543c9878f0f22069c15b80450d56160c3968593116a2fac60089a71346300c7fd85751122168c2f885b90b7617b45ff8bfd0d2e18c477a872111c522d60f38ecc8e5b1aac15b8045022e079c1aa800309d213dc396859d095e2edc50688b51dad28367f5915514192ede77788b5892e2fda396c6ab0b060adc02281e7077a0d5400187950f261e3c3c881a7176e22d47688c01134e268c6018ffb17fa18c42ba88910d2e168c88b8eed11c6455c2e08e6d1de21cb490048b5976e1aac00188b50d362ff245ac5a90d56160c15b804503ce0ef41aa80030f2a1e4c3c78791034e2f5c95588b51c1a1a541e78ed51802269c4d18c031122459c318857511de238c2e096a50e423b625ebc1e71d012ede3558583056e01140f383550d262edc2d485e311de459c7f58ecc976f1a4c3558583056e01140f383e706aa000c3c981a717d6269c7fd8433112a013447e81d304ae4874a1a8eec916b160c2d485e311de459c7f583cf1c191aae0f38ecd06aa000c0d386ab0b3a09543b488b50f2a1e4c3c78ee11dba193c2f58603134215d245ac00309f613c427484f7116a1ade77086b71c1d1aae15b81172ade079c1f3835500061aac2e7842f17da125c77346ab856e045cab7800317ee125c3558eee96bb300c3928bf8856f000c27484f71c624bac25382b6941b16a434d92369173079c1f3842e856f000c15b8bf690e70f9ca1046ab9d42000c4d387950f260dcc1bc81a70b2615d42df85bb066e39cc77b831317a50ade00181e70f1e300428487911806269c1aa8beb07ce1e543c984f109ee069c21785930aea17c42dd8bff09961ba445c8bf884ab167435541e786aa000c15b8a0d10e63abc74d8ee90ee2079c10a820b1bf239a474285c911a649d41448ee11dca095471241e79d361dc477485a9250623bc4769167222e3fdc0f38bb71c6237e45ae8e6922fa4b0c72049ad935a50f46034b5da44a2d72359c6b311d12ee613980d2976f16a496d4a0d856e3ba4773859d0efa1aaa15bc2b70d8a3a1215bceaf10e60adc772857d06aa000c74d96c1176e5a944768ff7177239a48eb8a0c977301cc4894bb784163a144748e6896bb05bc7204aab9cda1c7c1b983791d3e0cdc104831317ad28361aa924500da3892474c7950f22) (ReplayFast.packedGroup 6 0x138e0d181a506c111de23b84950f2e0f0c28a819b02ee14cc757913289a70b0c95d447788da134c46b853f14e50ee61dc847709c62a348a4868c89c7152c2a1865109c6149c89944e38a9a3b2223bc477077200aa250c3c5079215c21dcc5430a7e0ee41e188d709a61aaa1dcc54314b20e5c28687890772173431c847b005624f44ae8a7909c6145c298852b0a66128429e8ddf151629b44c188d50c6618c47bb84850e561cbc13388ad115e036443444e38a86173401585510a1a1e5c1e186b711ae135428a84e28d6f0f141e4853d0a32146c53693e515151ab630480a50869138e7578eab226512861e185170a86143427184a10a7a235c355c4d514c912862a185cd07860f243469149151a1284ae446398a860f0c8544571930e4f944c945518a8617342b885510f2e0f0c28a853f09aa235a2a8ca7f0aa2045c9b0955314ca20d4496911d0dba57222a8c6390aa224aa31cc39707860f2488e93110dba12bc53245cd8a9a0f0c7548ea70b6515c6552850d0f2e157c2b883c312d61a3404e914911961c54546892b095a43bcaaa45438a862962017c5cd0a7500ae0178025003a00acac145e1814a18322a1c5430bc2221431c468d92d602744fd463980be28ea2f0c3c309aa299453984d31d5e3aac2d9c5470a9644ca2a1c46d07860f1421785e10a86235c88484d5223a299437485b314fd178623683c3078a10c428b85cd02e24ee22e6c51b0a32145c23683c5078e2a84230867d152e11d44b345b38c0629e423a895c8a87143429d44d5905a4424a32955289a720b48849553092e447223bc3c30792143c23b84a1a9ea12a223bc3c3079253fa219c49707a50f3e0249492879b41fc25c8fec872b48cc207928886b3156474c43558f02182a047c0f9011d018e031803927950bfe8ba83a127810ade38793be854f0e5431b85050f4109562549343095508563b88bcc83cf1dc461c41e58b2a0f74250849d0d721e9492085430a6249520e9c5c711bd01b602d800327da4ef2001c00300da3b32033c09d15b500163a484ca8007000c0e992eb1c62001474d96bb0b460d547ff8429084e106c6fc8edd1d7e00dc10a806709a5074e00292e700060014417836b06f24b5a04ad6c11dd102461cb88151c0901b6001800500da3b8472a8e8480db024404a8de700060014956862f06fa0dac04a828508da01b40e980052d76000c417805b078613ec278837909ee069c231868d00ea02cc07b8f792d36303408a406d80da074e002841f1ffd025623680052d76025448f86aa812b025400292e7000620bc1b5878f0f220de4b2b87d6812b000c00292ad058602542368fff2d760dcc1bc843703a61724a8b947683a711b40028fff012a10dc9738003105e0dac1bc81d32cae13c41b9879106f213dc0b88335099a1d820e9c005012a5aec2cf83c30f26069ca1a85cc812b00147ff8091083e37e2048c46d000a5aec04380911ffe17b40e94091810e11b400296bb1ffe025434b81e5086e170c04841e58b723b9204ac00508da000c7ff80952d76167c1e181a703ca247c2dc806c83cb021c3ca84fb06fe13c427484370cea406c5558ef0812b021c23680052d76173c04a81d387e610da04acfff0009024634d86971dd901b62369420800b000c036846d054e02446ec808506b20a9c001891f000a021c036846d06aa074a048c0911cfa01b40f28355000a0a9c48f80911d121a6c487916711de0ada048c1e5054e247c0028355012a3ac4736803b0b0601947fd889b100e079c04882091d3d079e153891f000a01b407e80ff1c520bfc7094095800a079c730820d054e247c002808700da11b41aa80030129079e03681e50d3600141aa890f22ce23bc70581e7042a397a0f3c355000a0794036869b121e459c4778e0b00062ff491b85a51a2107960028087054e247c036846d08720a9c48f800500da11b41aa800309f62fac0f284d51dd608347378dd90b9602148ec829f05710796153891f000a069c7448e8b041a166433a8e5a80831a5c90e40058082001448f8e7f000a010448f8def25ea095c752859300da11b41aa80030f2a13ec2788791034e13549558ec31c12160c1e7889511fa0794349869713423b120f2c7950f26487476285b90d5a29e42ba400580da11b40208003000a37bc02693ff00da11b427d84f11d39001600281e503ce3b841e287950f26069c2cc84d51d1a15d20f3c1e71d66135473e41e78b4a01b434c83550afa079c2ef88ef22ce48cc00184fb09e213a427b86b683cf1da412a83c50f2a13ec1bf84f109d2069c7708ee70b321dac52d41e5800a3bac26a8e88800b00146fc8edd1d5e01b403d846d000607946ec81e706b34764139c29f15ad079e0d381e50cea167474781a703ca19d42ce84f709d2129c036869b1dca079c24b81731c61079e0018dd90d02366a0f2ce851dca01b434d8e6900063a6c10586b117f9074ea9f809588722faa002c06d06aa000c34b80051bfa37b42d28de7012a375c0f29233112a22dc0e98ddb03ce379414f8dd883cf082c6f541d38d2e11da04ac06d0cb611b417f8ad6800b3abc04a859d1dba13dc27484a700da0eec2d285790c320d543c78ee7000a0f345308d9f1122459c47188ef0dbe4a4a002c3bb0b4a15e434b861906aa3a6c3b8925f11de459c31c80051fd5025676e804d00da)))) (q (q (ReplayFast.packedGroup 6 0x24f676e8e850d821e3c3c887830fad1ce6742878f0f22269c76e8e850d821e3c3c887d70d8216f4337876f044e1e543c987810bfe39ac8bf84b31d363b9c77487391cd11dbe36086130f06268c2368533127a1dbc20892091d5d24f6001837906d60c0c74d8ee7041e24f24d3c9870edd268e3c787911343261c76649938006264c7278e5905de38b24c9ce3305da0bc471749919b2a33848a48d88926f1e0449b4273844a49d413949878d8a15343ed498389f613c427484f71c1d25ae001820d0426392a2bdc0030afe15ec72c49679bf21054766427384e637622f3c4e909ee179a4aec59b0ce924f61768bc4926f1e4c3c8952692432f045e183491799247e1c4850721e10c6602f9103063111de23a8f9e878b0074142828101664612133c249074255820c7c3f924a500be1ba8367060100ae6a68db319ce368c99e8dae803b00bc4c1818f0056141c13380d7003a0f121e4c353076d0f1651d818f005600bc23b945a805f06640178a8b0056141c51d891f282900be1e283c90a6a5a5c0cc802b0a0e28ec017891f91c2244e446814a88bf11d422f48f18a36141447848b78a0e59dca0a43c788ea14fa1cac57d0729007600e83c5078e14c4235489b8a364d5a432c4752c21178608b818086b7476c1ad82032ae515b68b788ca8acf097483745338006394a228c7f70f410f0e1be83c287733454811435ba066081c82d401d803a063c015401d92ba114428d801d0772196c1e283c70d0227743da8937127224ec432883d111a0c644c1853308c6035c1ad8a3a88a311441dc401d877222dc2b3847b003a297a2b3c5070abf11b432d8f7e88a322dc545444da28a4dea1e1c003050105fe08b817e8773196c2b68567078611b41dc8691089a226c3c7818f0056066c0bb82432266140451d83891efe3e8455043b9831e00ac1dc83c308da196c228819b1b2252d451d8481279a173c1c4853f11b623843fd888d0d422abcab48a1e88ef146c28e8992878711dc00e8a59078a0f0c2af44778cb615b42b383b90d2217845458983031e00ac23b937b127222040c7912b0055243e2838f7e8bc30f141e3853301ea118a2afc4310ace157c1e283c30bc210ba478c38b1f9d23b61a0838529f9234e28388d291d314647e7402f805e14fa1dcc3b90f862a12469c3892b9922e6a2594828f470ea43d148b78f8a226a45acf910765226e1dc8a84912b0d241db48939f120cd2439c0032565213e1d19444902b142c37791308937574c99b849a8f4719fc15d476b8e060e6c182472d85ae0e94abc46c385a60d1439483228d6f0e2c9a846ab872220549af468d8972402a328c52f2d2d18e628984a88b6706f4183454991ae44249af44a1868e0eba23fc1bd014d11de28b851b0a3a146425043cd8e12513a0c7c18f079a11fc0c785490d5211da2b8c22f03a915461c49106831f0f3423c83c5078610c42a485670abe063c3e885e0831f0f3423c84770a4e0f141e384630ace15b42a88691056603d432d80d7078610c42a4855f0bc21e040b885b306760ee44c88abd153e063c51445518a92159c2af83c507861f2c30587a30c1915261e283c3079a151623c842e879b007452c419385a6454201dc3cd20cd009629284cc803b00ec1e1801d004a15140c982310a91151600e803b0a8a08a411880250402416481b85511082445c90081712cf515461e1801d007615141189065045e404c2b890790402162c0db82572b7e3d522a2c3c30aa218e41e293e1080215122a8c0250d8a154420290768b9b12e47a54571803a15c420086b90b9918e61e283c32d863b722e6c56d0abe193c3c785448ae300ec1e283c327de4f82012c03b003a0f140129047044a419a012c3c5004a408400e803b211a419c11890bb02e205cc7fc8fc9244a44647f145458a8a1202012c3c5003a00ec1159066803b00740128401014e00ea2a4d06b080641920c9c1932152101486241938812100c856403b8802159c2af83c5078615c40c98d4700761afc307403b8ae20f0c1e281931a8e1afc01d8193078a0f0c8468407211500ee10083c3078a064c6a385710802159c01d84070a9242d42e6822727ee411480f8097007221348ce86710cde42ca2e6c1930076101c2a8c3c320c915260c9855f0ace0f0c1e28d4708020d5201dc55f07860f140c98d470ace1004305878107860f140c98d470ace100401d866f218100ee1e290c303260f0c853803b0ace351c20082010ae2419c11393f7208e40842a88096832715c42a486bf078a0f0c0c94549880215c42a484808b670f141e492a88a930f0c1e296cd0a9215142b8c3c5078615c47958f2f08063cc22b8c3c5078615c41e283c32152101c85b4549878a0f0c9e88df488ef149c9ed43b98772152423b4545878e0f242a24549878a0f0c2a485b30a9a46622a4c3c50786288c23686508a8b15242a284fe8aa3446433844778b9a0ee423b840f080610442a883c51e5e42ec118906688ef17342a8847707720f1485b8407080a3cc4862823120d517361e1847721520f141e190a70aa20ee4204840b07863cac856823120c915461dc8401004a007405384770772154479883c50b9a100c79745cd87863caa2b8c4110816429a2a8c3b9134e02344ae4543aaea0ed226ac2d707324d6223bc02b08ee299423684d511ae14fa26ac3c309a9) (ReplayFast.packedGroup 6 0x3076097953c982f06b40d38c15a9ee0c0a606c7b50d2e14f25f8c6eb14f52a4600d8029019927fe5f88f0a93e727cc55989ff0dde2a4a4f9ca9113e61ba44fe4c07a03240ec1028f2297eb1e0419b4bf1841240325f6d0111e2e08148194a918dd61bcc5484a0b941611c450d4bdd8a4a599a0f4c7d103d2045c5ee89ee97d70d041db4bdd946e0e141da8885105a554c54041e98fa22a044f78bdb146e0e440f487cb076a220c8808e23150d07a606b87cb07220ed44418885150e442441691012b7a04d487e937b0cb6149c0d3854d01ce50a41c8912503d205d25edc19912fd2f5e302960e978b0294a854bc386860d345034bc1ad5e281a258c15d09612ee6296963684cf0b041334bb78ad206a42b981ad066a0cec1d2875c93af25e406e89d6975727444e086eb13a52dce3c0860c936b26d44cc86eb13712d763ac9214965f0d8c19a4adb8682594a56bc67f0f812af6b558ae4902f041440b853c955f02745974aab879a3ffc9334aa5825e5122550c7890a1221ea54fd4cf290d2a5e1c490f6951b11c429f4a8ba80e119409a865b23a12a162c7886c94ff205c0824a798a322832539c7550e9e09ca536d11526cd2996283941484cb031c13293a294c30e2ca5447f78a36140c3fb935e94bf0fc44cb4a5b87124ca48004a59905a4424aa9912d0f3d28ee375834f2739126e285812109351a0e344868304e528be01c820500ca4fd4925426f84de09ec1c04a298b761b5c1394a23862a0c4481e43139fde0c4c7ef4a1f8142026c0184a17a40645922e1d48f2735023e31185c304e501867f488770e3500d60308035011d2836281853a903b554c40e93fc93f7149493449dd8d9e1df43b149b78a6210f4341846693671d8c94b875c803b00748d649b1803a51f22b7c01d0add15ae00e856a855b007415649ad803a5a6a4d3c01d2629268e00e966a8deb007437a49a1803a56124c3c01d2b29260e00e8c0c92cf0074b17495d803a591a49ec01d2b1d240e00e959891df0074acb48dd803a51b2401c01d2bb11e6e00e955c8f0f00748f3476f803a4c8a3a5c01d28691ce600e8f4281e7007407946b3803a52ea33bc01d297919d600e902c8bcb0074a3545a5803a4ae22d1c01d241d15d600e93688ae30074a2144fb803a19da278c01d0e9513a600e93ac88a300748b94373803a4e9a18bc01d23450c3e00e8fcc84e700742ba4031803a00c212cc04f2d7d07ee10f93bc83ef01342b841e58a0a146c228416f809e0f7a04ad197067207da031c06303f607940b7800306d60de47298e9b0afe084404a8ebf09d2472c477919d1fc638c493b83031dce1dbc3388bc5007237e41128e84812b05bc0018e531d36084403181fb03ca06a42e7836b0f0e1e3c3c883790cea461c2cb859b1dc20c0c46e8ee70ede33845e28cdf19ba1e6c3c2874d0e3e48ec8b68cc11c82505cab2830f16e630ac12c942a80c707ec0f2816f0006394c74d8eaf06e60c5c40188ef012a48ec720806304e502560018e531d3608442bf80951dd2169c2f2431780060c5c72943738006394c74d82110afe3afc1b984e98f2613c43c884f70ed243b404a4373a39623bc18bd16725b107ee0f2816f03f65b0c757841304e709cc6fc41fb82de079474d81fb0dba237400181a91ca6084418b86750b2e3b841b9827384e63a121b9c0031ca608444b38df9089200e477286710b4a386c64643178b9e3afc2d48a17081232247668317233a23bc6468ee50d663a1218bcebf0b9e285c00184e91ca507ee0fd8e9a84e71e3c3c8898704e507ee18b8df90352000c7298ee704220dccb6496c30b9619d422485951dca3b842d286950c3207ec481919d09d306dc4c195b91d0907ee03c866d05163a1411281fa86e700740018e53042215fc0d485cf0f2a1e4c2cd92770cea455c2ba8e3119123b942d185c91fc61a5404a9620862f06a420684131dce3afc4ae8eae83cb05bc2e780030e720c5c11c893d12ce39a474d83731bf2000c1be84fb06fe0dac27884e906f213dc2098e531dce3abc2cd927703ca488c1808e311dc20a1c70782eb04ba2eaa1b9c0030b9e08e46fc800306f20dac36e83030e7210347298ebf00721dbc3388373108248ec88b92251c81237646e8e9a927b05bc2e78003062e08e45f58739800624f439c8e4e927b000c108820b1c9514ce2d591d2862f3a140b7831702e214ca2f3c79309d21e3c27b87150cb2166c254457b8efa19648e184a88a6714cc3c787911d3639a47209225109a459c8ce8fe31c6249dc75780471fd6268218bc0031ca605c40b787390af6179c74d8e691c82237418b45e78f1e1e444c396c9009e05cc2f347398422081c72f416f9dba3a1436087390462184c3c1816f02e6264a3b7ce9b05da3b9a0b7cedd1d0a1b0439c82310c261e043c1816f06f2000c1b583030a660dce1bc8373066e3a6c734876f1dd105be001837906d60c0c118837d06e61e3c2df95b929ca4f9c143833902de264c770893799da30b431b8ce88e731ce46fc476f84064f1239cc0031ca63b74742876f044e080401c8739127a269c49b89ad13623a8c4d18e74936300e44d38937135a0de41b9833700060dac1818e9b1cd20bb41898cc0935b3a847398ef7247e434c04b493786e60de491d8335126d269e01c8e9b1dce3afc73492730ce1268e3388843247d)) (q (ReplayFast.packedGroup 6 0x2fb60d481a717d907060e095649bd7128c1ed93de9bcb121c29583f9000937863ea938a9bbb4e8c6324165922205926edc079009a16744394327865a0c9c1c040e380d202ac0714dd78f4a39726cac2dd270936260fb92f50b26069c93885bd084a183c308954f0add2f6e0428bda9a871d0416f83389a6f0b0c89d49198a0a1bac48c88ca84db09e4136920a8b0b16140db947f2cd934ae35787da9a53146cb114d158242296a644c52d1911344e1c292f09a1f1d34aef45678ace3d4a554c385155124f61d0893c84df000c13741fb800607ea67dc51b26652056090881499c305dca1b4433808a10ca50ec5791439266e4f0899a99130574b154c2b81ae3be260bc00324092f6e00192b4945306b45144ad787522b5a5e1c50f26250ade1cd82b69783163cb3c4bb780064ada0fbc59303ed0f0e1b583c29573000c6f04ab58006395a559c1a126d52ac62e494948ae30e842b84aad8a565862554c34127612a8e1c79124927b569c49e49038742240a3b7c52b0edd26a68c889a88adf1d2c2b74a9b870a4eca4b3c3a512cd2a6616d949695271634a774a7585be1b6a536c48714bd28c624584a8916b22d429d4a1385ba053c8e049f38f1e590a4f3c3a90701276ea9984f522c9272688a937e91a70e2428e88d3076a03ec882490b8a0e190219fc9c914dd00a619f878f00520e7448593e92279242e5188029073a06ac0d389e7074e0e8c5098a6d13e6572c143862f14ea2a1c4ed851b121529b6014839d0356069c32595cb050d284e19f8a1b14622aa404e89f905a6290c1c289df06820ebc44189310e4e284c5514a51870a11da518c029073a33044f34a2192f60eda50bc50b02420d3c52d49e7867e066a014c0291393272451b802d8a0e43ca014c33f0036008c01680292b0527865e189e9068e279a4c6c1a9035a4cb24c4c3f1142d261682f8f8292f72634510834113f90cfe0cc854d0f8e1f4c3e885690ae625ec5228a4914a225f44fa833f28564c6449c80d7107a56f409a89850ebe2f0454583f1146211cc8664985835206b48e0433f835206b438f87270e4a281c19f8a3e92f71f4c0cc87c7130a262455883890a462a7c4bd89e0930b1f1c4c28a8717b652844ed49858f8e2a1c0cc897b8fa20e241da888321fa29b438f8a7b21fa06a40d59367152625ecafd83a1141d25ee0d481ad130a25ec19fc15d07420cfa549c72714db50ac4bf4a69941e2a1c4bf951f14d1284e3e88a6e93eb27644a88a4512fa528452849f388ea29d24ebc831154d274637886e50aad273e0d681a713970e6418049c3871644244169125034e40724e0c3ab135f1d140ab80d513335514a374995835206b4a0449798dba3382418c96d124e20c44bc8a80931b0d3c1a489e692f314342b085730e2a0e241da9469110a27cc4168cfa92db07a4493c1a713a62a02418c927150220c43e6896c92ef0e24a67496d92f225b42869349139125b64bc89770a1a273c2e1896c92f325dc28683890356069cabb8f95012202fc317828707322fc24bbc97715322ab450189d1152627f49a28341107228840cc8bb7131a04d4a2a49778a1a0d241a9834f132a25dc12b89af0ad215840d481a70596597a4bbc995035225e44e589c11386017cb548199110604d44bb910128a925e61c48a9313ea252c0cc89d7184625e24caca13132a29b44cc8a938732305a536c5690ac206a40d382c12cbd26560d489cb1382270c4ca96a92a1204d44bb8a2b8a42514c0a54a138a1a280c879896c940714349a449afa69226ba4eac1ad034e48c2493c7cb1063249c41881e9034e274e4ba86dd2a2525d628694689063069c0f49267071206a40d68a9b15722a4c28f850b0332263c4ba89d510620d8c1cc833513a604d40c58839105a4e6c4b8483183d20e240d681a70602045c0c088311055275655c8a9b2a3e28924bac51f035206b40d3871f0e62289419d8337026a0d8c0c583011072045c9814941a83a511a493c5690ae61d744ba89d514062a6428f8a130a3e2acc2868941071206740cc898d076653ac048957714b63e544418135027a160488090fd1a1e0634a15937b13fa02ac397872b0c32249a509cab3035206b419d8337026a0d8c1d18c89131a27f4b20818a940727542b985690eba06a40d68a03069e0cec19b813506c60e8c644897913ea4d9c87f95bc940727545018a6d1535280e4ea8389034e1434536957714b61b743758117060e27d24eac5730ad21d7455c8ab513aa2ad40d481ad034e0d3c19b8c2b140527561c492e50a1a069c41691092aa6447446581170dba0c1c5014975871206b40d38a13157228ac55a8d15112a55dc44286dd0dd620b45019553022e0c241cc89d5288e25d2509ca132002220c87e8d1326ce29a2509ca1315662a6451087312719284e1a48a2514261c949c64d1594560d2455a4d1395324c2c5104d11840e3792687c1a9035a069caa18c2b86c630aa686d15f18e933060bb8cc099f7554c670c1172891337e28d87b4852b1e2c120866505293376063817c923b1ddc48e83b699931414a344cc18f220eac89e4a9192b22a444e44c9187523242548ca91018e3d52648c1a903564f5a511c3b3123a1de2178c2f11f6d0c4e6488a2306263f9a511c31d144640ca648d06314463fba646c82b2ba52fc65f889ee991306b40d38c2b8602) (q (ReplayFast.packedGroup 6 0x294c4f583a525a923264638abb074a14a429083c1077a25cc5278389107e12ec38f87c1153e1a3c4f2483f87760ef446188c9105a253441f90391d7a3ab40c680fb01f2106c20f8f30918f143454144d989b2231c9b3497187164f0a4b7c52f264925b618e8a2e843b14c410e496985ae55fc0d692d492cf1bf4014433f867e065a4b0c24906ca0b741408d3700a6008a4aed6911b61256616381bd298925361df83c110f5136626c84d70e4a12ea4a5c07f22fd251e28887aa927f316c616914918c9249e6788cf31b861bcc6e8490385823c42477c5f3037a43ec5499405049a1bdc014425b84b643c246fcaaf19b12376127919291270b5cb53484390863c9c102901c9087080c1048f0c9063015caf7480386da44fa3cdc88b1102220c87e851b0a0a30346f9478788ea4e821aac5bb06a9006e00d8a1e811f006c047468380361a0a3b7c01b14e50f1600d83c483a7006c0e943cb80360f2a00ec01b003915be00d856e8ad7006c2b5474b803651e239cc01b13591c5600d89a68deb006c4d146b380361bd2355c01b134119de00d89868bcb006c4c145c38036259a2d1c01b12b915d600d8ab08ae7006c4814571803623ba2b4c01b11b9158600d880289f7006c3cd44f180361e1a274c01b0edd114600d874a8773006c39c40f3803603ca1b9c01b0d650cfe00d8676861f006c2f242f18036168a139c01b0ae907a600d85708363006c27d41ad803613c20d5c01b09d106a600d8450834f006c1b9419d8036237a018c01b061d00a600d8272804700c400dca37003600a4011839b124d00a60ce90588047006c1b18a37033a06a40f481a706b606b41a9834d13c22fd44fe401b946e06740d481e9034e0d6c2b981ab0f06006c014894b069a1c54808906102e60bc200dc19d035207a40d3835b03561e0c2b98a370402008c00d894b12e20d3438a86ab254a05cc2568960803728dc0d5833f00361f6c660819a803706740d481e9034e0d6c0d58783146e0cfc2b982010036008c35f8603014e0ee438a89f908e227b20d5ca37036200a441881b1005206740d381ab035207a41ad85690402158430686b505023a0c35485730eca44f43ec8c91074a33044f085c313be58e44c245c3874a06742b481a903d2069c1ad82010ac218346488029146e170c49f41b1834e06ac0ce81a903d20d6c2b482010ac2183435a82810ae628dc4b7894b128e0d4c0d84573946e06740d481e9034e0d6c10085690ac215cc0d683010606045c09787830e2618341c480290fa64a544b4471583d206740d481a717da301c17689fe83d3224c0f4819d1522069c38a839d10861f7c35a95cb0505224e4d2819d2c1d210e0ce89a515221c541ce839913de0d8c0f481a9035a069c4b687db046a08cc4498d910c121e04043817101ae0c4c503894d141625645124715833a2a4438a89bc8373210c0dc47158c5e07a44d2819d0ad215840d481a7046a08cc35a81712cbe1e0419d831314362534014871492a30e144804715940e37cc51241e9833a069c0d58a9103d20e74b6241e983d206744d28a9112da1c544e7839918391c564188a4d134a07a44b6819d0ac206a42b981a70e2a27bc4a89019046641840b98fc083d326940ce85690ac206a40d3965f033a269454881a9034e07a4ab389ce92db06745eb495194921bac4f4433f8fa220c20ceca3712a2067419f896d07161a044be83b5110606a40d5897f150e57ec1d08a0f21fa1a044be934d14f63784534497d835206ac1d3954692a30cfc0ce87cd12a125b66f68a80867f37b419f8a8092a3066c07a81a903560ea4aa4433f9bda0cfc4a885370fb525464b6833f0a6e06746f68a4512a225f416089c5144214649c88a3e92fb25f40ce8b6b059d25f63f6833e92db0cfc29b8ded034e066c4b687db1982274c1cf496d9bda0cfc29b87db033a0cfc47cc53716d6066a19fc19d1bda15a42b08573035a0cfc3ed93e912d202743c883a90cea066c5b5839e867f37b447c419d9bda067419f896d0fb5243e3328475121d25b66f6819d067e20c40cc89f4867f37b419f88f9906228da19fc8f9067e37b40cd8cc1073227bc4b68aa71486286c02f8341138622124b6c33f033633046f6839913de0e0c51b8a81252a0ed4442850728d20bbc4e149598ffa58fc08248f9931a066447c833f1bda06a40d68959074a0cd419b88310eb205b44a88a4d13b229244be8a3f139e52448a189e892b306746f6883113e923e60ce8ded0f9606644b689f4833b06743c8833f058e37b42b485610ae606b447c89d9133a25640bb83ab1362263c50381db0f92266c4f48a4d0ac206a42b98a490e2a1bac821498f932a25660ce87cd033524fe4b889e31372263c51280dd068e536c28e87cd154d23e60ce833f058e37b4418819b19820e64540850d13de1f244da834d076e22148848bf1223906765438a371bda2a046f6883100be2214884882d110643f41c5833f0f161a4c12b9553223a381408b86dd0b0227544f786e505d221e430e863d11f20674537893f28c634a42d688e2867f28dc19f8ded1062275c4b494d913990cfe29b833f12b12eae3759468944311d4ad8497b85a60d822e1c505007e25ec510888522125a542e18baa936b26d4a344dffa61a4d9a6fcc1352af937ce2828a609bdf440487e95bd269e50aa6f6c02912b1) (ReplayFast.packedGroup 6 0xefe988915f14190ef62838f9e81bf01a406f83bb905a001c1cb850d2aa6060c084803d25910d7643c82d11fc10c6e3c5910121fa0c6c43c414385ae4d92008c79b00bd003e1b18fe0800f229c53e89e913c60eac453899d09b2001c298871f001e14640088a4f14821d645048143007e27ac1a289188287001c45384d90fbd00464ce800f0a3213644f18007114e27a41d585310e3e141c0088a3b028627dc01f846e8287267426c89e3000e229c4f483ab0a621d640a1853f11c2223444a8a10828713644f18007114e27a41d585310eb22674283871f002228ec1c48a1113e20d2401f934b14461a6c53b4011800e2a0a007c4d913c6001c45389e9075614c438f899d0a0e0f041de83bf116614ec3c4835d11aa293c45a88c1134a276a003c9e30f8a29dc51c899d000e29ac28c8542800f004451c899d000e0d3c22f89e913c60eac0bb815701aa2ab44b140078966105c4f187c5000e003a008c41713c61f1451c8007133a274c281800f93d2278c1d583bd14ae27c45358157048635141f883b9187e0b3483340078dba267428383c1077622fc29d88d7117612641df88b306ba20b40c088e1111a235446089ed0022003c00383bd12ca2254b018123103220840a184bd122525964f189e90f8a1b744ce850707820eec45f853b11ae22ec24c88d511820ef451e8a470e161be420b8683146651bc4b2871f2cde290245fc8bf147125964f1879113d205dc289898c917f267428c88bf12270e244f1899d0f8a244c5478963123b3e741e349138dba27a44f183ab02ee1c2c37c868328de1c7c4898157155a0352489c9a3123922fe4ce86dd0a0e0eec1e08499122622fa455c48712f9229e4f088a71511150e1c485431339229e4f489c1114e267428383c1077e1f0c45587891166267428c805f1481229e4458881114e1f0c4f483ab133a38444d78a9c914f220c4f483ab133a141c1e083bf0f1222b428c87c9135e2674520846f952a26544b24417933a0eec1de85d708de229c20b49f58b221a0a4f7c25902e927b60c389e989b2066a4f2c59b07b9278e54489e1933a141c1e083bf0f16146c45949dfa6f6388cade942b0cb6035c09a871f1359276eb378a9c93b31d2439f802893af121cb2749d5a22a1eca4e9c3c10935273e1c494fc939b1234a5c49c585a60d14b3449c38c9a1eaa4dec1571771267626c8a708a6314c44ce49bb8a3e56aa4dcc09f25c2026401149b58e8a26664cc926c9193561c4648882935b13bca17497187e21ed43d9865b0e3e25c24d3c3fb132d26961a4834f144e4df4500498d931a47e24d1c349069e285415b89f693430eac3ac9426933b1f0433e87de93372b5c3ef4995878e508c47048a78a7e229c46c498f875603524c2c88128292326af18def03d60b3a281c51907760f042818a0d1192261446b876d294926161e083bf0a7622d446a835d1159232e2828d0d1195260644083c692f3485c1b9495b885642ea464c3c1077a59bc8b18a78864b076c19244d989b228e2463d109105a554c4bc911c89b313644c248bd8a4a47a226cc4d914ee1f343e98a891506148c463469587c22f0a26cc187117a2a0c1c484d914ae0eec1de83b51106222487e88a912b623243e38a8926f61a5420b495b89b2295c239895a9193136452b83b511121fec35185d70fa229f245ec9810a1a232445e8a8891930e2c3c483c1077e017ca348883110a1b74456882d0a420604535811728921f2c464498d87760ef41f8843f12de429c1eb81aa89371bbc24d44d989b226124c3c2d7285926160cc898093070fc44cb952d280e123424786a929e211441ec837292fb0fc432844d989b21f1c4be497f8a4215424beca8908f213643e88a3914fa20fc5358973952e4d9a41fc523107e035c0c69319107a1c7c49c955908f2276a4b8d1a12a65253e1c583b2929b1ba4a3448c994fa1ba453148c59106052a28bc75909a1136654184d907760ef428b850f0a4e29ac1f88ebf264a3aec85391f902b605441eb843f0045145e28b84d9119229041f88479149628f43e588c514a5232623c83bb077a298c8a48a6b07e2429c46288c901ae25349e4952d1ff21ee455b9153245628b48468311208d25361cb813528f523261f88989280e1194973815d02da1ee48d78307140923161e083bf0a462a2c55080d71072388a45ec5231189145e51c88bd14c61364464851709ae28e4a3486dd14d6121ca24816d2ad5232651c88c787161e241e083bf0a1a517427048bd87760f043748509117a5002462c78907820efca1184e09187035c41fc3f11515136626c8521107e231c41683bb07820ef41df887b0f120d7475e8ead12e6060c20d841f1d9603fc6fb483f8a420f041de8839110a230ca2b84bd097604d438f883f144e017c504483f907220fc28688851157052c527483f8f960f041df883f157625cc527878b1c46521c27089e5106a11e495f938f207228044dd80fb069a423a41fc3c1077e1e2427088ab106a24aca608609107e55540ba483f81420eec1de842b254e429a26cca7d07821364394813f1189136626c852107820ef41df8a270f12253c504850d107e21ec45584bb110a24ac4b844d98a420f041de88c90f161c9425d88c309b22532464c52107820ef41df88c711921e2443d88ab110a230c49584bd097604d438f88cb12e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12341fc84f106ea247c0df809f0cd60a1a04bc8b90a6e12040cd831d02ae26d412181870a0e3f2c0b98f811e62423c85480970e3e1e045248a66812f400c25984d1219a45b418a90490016209404b4a679212360218ec1570486045c18e880b0e9a489c1d195e12d3e11749c9809f09e10c7608b853702ae26d43ed82432006042418e877d0f02423c0ba90cb218a528c48a9048863b055c801839d0486061c25990cd09a228dc39a83f922da1234824891f00de0c743d581450f06209c862908f10a2082c8ea4a63873a0fc4295964914be1344272877d0e92247c3d54a57a4fe118a529d0490622423a527c437149b10c42c88f8693cf1e4412489e693eb0fc4a9982a913ea10da42aca4d10aa2b42526c34d068e2bfa525c6c50d7e3c3a2b5c91f2a2a15aa524c4132189291e7b58f3701f23e9a522d16d04720b324f5d52d099a120424789ea94870b849c249e388f60fc44f149f193e22e7a520c4751b6928fe0de82c721f528f651e8cd31ae61bcc6ad4a3da39e33543748ccc947311d46a746438c8619243b786a728dd230e4619318946f139495e4a338c5a00a2517c19112dd28b61ba943e944f067421a427f84920b0413f4a2594fe14fa511c77d06092886001951a8d7b1af42404a1f86e6123c91e8996943711c46c04a158be217f40144a1187f21d24268433f874e0cfa507c48d099d2766aeb8f850c9a19144ec4a0b88e234ea2afc99709da157c90146db891a1b6a504c4ed132d281e0ae92be8d5b0fc435649ed82b627b2502c47519d128063258d3693ff0fc48a949fd85ba27ca4fcc5051b7d250e139856f0bee250a4fbc249058609fa4f8c6f30dd22de24f6c151004527ae00d843493c747340ad952c92fb09fc141858d25fd238e23d897090ab0d0456947f580fe008a1c6c7f50aad0dee23d8982843704240a4811d13a10866017837a836701041c687d31b4a01041c689e30f8e352c59c89eb1b4e0e246d583b511122154442882d110643f48808a6703322e4c71195bd28564dec06b80db01b204d438f897d0e421c8c32d865d257e57d48a08ce517f207641a785d90436086407c81b302fa238c2ab49eb80821f441c649e39b4a2ce4020838d0f8e06644f1438d871a368a4f4c43d00610e366a59499071a01043e28daa923b0b5c67094b502aa0e8c03e940890bb4bec011438d923a368a12fc85d070a090412f838c93c736ac5c994a1194524766d28d4b123a2ce24f0c1bd22d124761c4891c9303260444549db829227461858012931b1cf42b449638daa0444249491f8c9a191401448199f26225238eca972855150e2c088ae8a070e3c0c14041808236a20afc4ff0db2124a020c0410a06057c6a5838b167214340cc8a6128d20ed46d58b9314ce160444188850a462a5c880882d28561ed40c6818b27fa554c36485ad0c32036c06c80c513a1057e59c87cb1a9614343e683a90a521e444b182490a8651a434786dd1b4e2634b0b94f9073204bc48f93bf01ca0b040af80f32671057e28689630a8651a4530812d131a1b74317815f0959140e0208b390a06352c3e6871c8a871434a348da70dd2365a1e7c3cf2351140e281854300822ce438ecdab19460c640cc8b928a87140c0208b391ace358c64b94a103322e1a281c0411a962ce43e5819912c60e2c1da8883110a369c6518a67131a2e4c880882d22121434b0b839901ba062481c818128021e7c08480c1018a365c36e8123277e206468b813b0fc101066d1819b1a96010459c85430e3a352c59c838b0a0a140a38ecd4b00822ce438e8543a916150a38ecb390e3a258e4b28da512c64fea38ecb6b0081169e0aa935b0e8e4e3a020cda31a96169c59c854304ae1c7402087c913191c7612b803f008314141c580410e3922be457921c8b4f352c59c85a70a870e2c1da85431109169e0cd8d4b0b4e11bc4c6cce52c2e369a2d3cd4b167214141c5846f0b4e0eac28145a79a962ce4282838b0b4e140e281871d920236aa2d3cb390f5a1da41c585031946017c4418885111233246f9929514ce3694672886f105a4d143fd86dd0b0218c408e82e902321b949fe80c10b4e1a8468b815526b61d1c6a1898d0f091a8646983208b4f1c7433185a70d4111be1c5805f110a33246f992950dba18bc08b846e93a705b41dc48b190b622c24e8c109135f1fbc4584543905a150a4d2c2c72c79268e163823a92d30e640bb82d702aa0e8ca5a944d0e7225a24cec1bd132b08e43c18306931b1e042ff868328dd1cb60aa872c92fb36ac6d387271a2d25960638c5c92c718dc62e49618a12592a138c79304e1247e1c583b519ca448444248af91fa22ba24cc7e11081038e24c83e2800f001c0714913800e274240ec00710391b8600386e091c7001caf848d3800e2aca3f4c0070fd1004e00380128fe7001c3f947e1800e1f82457c007115d22c600388b08aaf001c2ab48bf800e238a3f7c0070fdd1f9600387e48e3b001c38e48bb8bae1de245ac0e7091603ca068c3cf01a246dc92b4041800e14146518dab14ce017c28d94691be6220c2c090fd0f6a1ecc334866700821b2487c48a791ae23849a296748f370b4c98f4543a88e3172298d4891365140e23a8da489b3234c48f44bd84e6258224cc019092511be41693fd017e0e649db82cd1711105e1cc81bd05ae30521e0d0f726ad) (ReplayFast.packedGroup 6 0x45c29f846d0c76180c1f88e79085e4b9c0278f870e0e45dca6f43c784860f1a237c5bd09a10f1e29b846f0fba0e247ce800b26fa11bc1c486510a7e0f1c52095691a351946442882d21ce045c4448813131e035c0c8865108da22e41f889ea8ca33e5c082446f87120ed40058885105a439c08b846f0b471c0c6a2815729da1dac1b683b888df270400585a308de36fa321c47b07e2090c0ab94330ca256bca9684d12a5212340ca96ad121919060c8873902e90dee3ac833a8397121c9da40979f76125c832400b8a6e066c0e588ab0a6e066c1bd81cb00c6002c04b96b302ee14ac32140978396025c320864b0a260e743d5870b0df215bc22883f908ca19ce0bb81571559190e28981572d2519061bd800b2d650dee0e5898f01ae03c4075837b03525a7c0438b21141628921bdc0970cfa51bc3aa874f0ade1c7c4c780eb01e2035c0e587c50a0e5044321800b035219041bd969f010e19cc42a8b41167e246458246738a6e2894238895d19ae28ec6be4641889628ba1bdc2c70bf61b1a0e5c5370336072c04b800b0f8a0dec59085071686505446b88e1105a2234582961d2ba62d221bdc0970c82055c1bd46418a0e1904505853f11ae20b4665931d02423522320c09703961f14283800b0dfe14fc32086728dff286c2388d7d19ae0d3c45b467391ae20b46d095d319dd18ee50d85a30ce5072e29b819b012e14dc00587d90cfa1d9428a8177131e51bcb3e81cb08f654cc27a8650839714dc28a800b0eca05dc3ec898f012e19f4a37967d0eaa1d3c2b786430cb2055c0bb8a1f2a5a072c36286bf0c75002e00587ec8aa7378429583f108f6180c4f19649085e0f54228400b812e002c2a98487276a37946f087cf0f9214ac0ab88290e6a4c9438f873f22da15bc4d287f70dfe2c045958aef16222b5428d82d3068646c237fc8550dfe146c4ea46ff961e2bf458f86ff15c11fde28387f7141624246aa47f78a0e1fdc28d87b3127224ec440888d0ce614f23fbccef195a348460186ff83b62aa22a9c3f108f6180c0d583d7085d002e29b800b0335106629583f108f6180c73c842f0142106416186b113c50c5687b87b28017025c414815706f6018c3e787c90a6e145418a800b0d8a1ae4357855314220dec0bb852b2c9213444cb856f0efa13b450f81cb0c770a0c97485a08aa7055c50881770a56110c22584ff098e0354246878506c60dbc2b7859d05010c5618a855316022c8c3fb8b288aa7146c283853b11ae2384416888d00be26d218ac6ff1699002e04b87cf0a6e1454414815706f6018c508948b02ee141c12b85530a36002c5058c950a7a235446d8f7f21fa204c32d86690f6654b438f8735135a123406b8a1f04e615bc0e586c70aee408c16381051bb2400c4b690488017168c28d878b02ae28440c385070d26095c25986730a7a3dfc47b88d521fa1ecc38f9003211e1cd43c283150016120c246871b104622cc139857711f6187c31d90c69053055c50887810bee1cd4246856e8ce714dc02f895c8b47146caba4553812e1f3c29b851502ae0dec0318a1102ee1f2429589911436154cb2484d1280e54b4139856f0f0203ac50f86b12422072cb0582828aa7055c801837b00c6522c0c381770ed212cc8478553219a1e042d190c48aa70c542a988290015168e84783fb0b461d3426391b5218e114c22a904914a643247d1820b0ce510669738f870c92498c14191b914ad06ae23d83f10a560dec0d580eb28e1025e04b84191091270e0279228909314dc3ee87df0eca16c40cd48258a2610f421f8031035212aa3ded031123d16c61ce8513090e14ac0bb898f09fe10f422b946f0e9e1d5448f80310f55106629b80970fda26f40ab87db073a276204bc5370b6220944e187dd07e2025c20c846d167e21243de89eb89a21ee4a9647bd8a0e14ec0ae87bc9093137428e8ac109362b2220cc0970b6214dc41287dd07e214fc20c884909a1270e3ef839d0fba0fc40bb8157273219444c7899909ca123424780eb0eaa1d64b2d891f003651343d5876f0b1e289a4dacb4b2ba62c32454d027113b2d24585914916ad21263ac87bc904b14dc0cd85b10a6e1f7404b815713321d643de88b90a7d1ef646b88e1105a22343de88252ba62c02412d5d31616225457f47bd96462d2444a8b148dff2c3c8a48b5a8b6314dc0cd853702ae16c40ab8a110a6e090c04b8507136a22e424087db073a1bfc38f874d0efa1cfc48f87ab09ca265c8b692cf2006294c58f474595e22cd4b088b308dff0e740ab8a110a0e14ac27784d1146e133c18e848d0052247c126862d0f56196c22e86dd10163dfc5878b4d16562b6c58f466b813e50e20cec1792b11025e04b83f10a6e06740ae9227109213420cec09707e214ac29b866b0fba1f7c1ce841914be134427284f509f2123424787550f7a596c3dc846b289a247c4f9876f0f5602e42c7819d13d519ae04b8537083216c69e48a630e8a1f6a20cc537181d0c761ce86ff1385025e04b85370fba0c740ae87591332066a18ec537012e1f7424088b90966066c0c3824302ae26649b787b92a5a0f9c29f90032192412446d85b111520c74529908f0016209c42892c5244a023420c431d913a423a0c9c3410325025e29b84810336090c0ab89b50fb60e7404b880b0e9a4ed491383a327b2578422e80eb2726)) (q (ReplayFast.packedGroup 6 0x2a1616281ef2b5902261ce82d7289a0222541c2d71505022616b83a501112a0e884882d26ed022699381a70eae07c404446ab8c9a1e9432286ab2062170a53bc24f14f1157e1ba8367060905fe0de855f02fe0c1a18dcd650e4a341212dd6510716362c18d825b1c09277e9a48c668993045ca9142bd967a4e6c6304167905a277a0b0c0f514ed028e297941716ba485434780f51e02571c0b0816709921314240843d087e008c3b780a302ca0b3c15e40a387b2028c30084349503120c4564387870e0e145714a7f9bca1aca33dc2c50cf6566a53ec251005129ee0f5823894f30e848c541f3800607ca53bc681270129ce1a58324906720cc9cd47118f165992030c0610f0907361f88a7282631c4409881cc94e743f4880852b250e56f4a1584f51bf106ae1f881aa9483290459f426d800609b2538c045245929268fa8a4894430bec5104a2d873228b2537c39926b9256e20f895a844308846ed4a01873a2802535c0050365240e124890294d31dfc5424587a7da2f6a219c5870865299e1178d8880c3166c0304a638a565a4a132c39304c9079e10881e694af035c073942893bf24cc41c89de86130c24317944080d711040354a49a12a023a519c38f0e2d06ae30181ab1cf128bea53802883e709240f94a2782da29b24eac52b22da27544cb4a1b8b7a132a1dfc397077d012e026804a93df465486c404b809600bca8049ebabc24e224f1c04f1f0d27667e9820b1f6927568b68b80936b1e54ad149a980f205c42a949a59f1603f478d4533841614ca4c8c15b134d1d963b284d08a5b14b4306498393da297a4b6c5fb00511e76126879c92b3036c06c87ee897b0bb47e1419d8a56115c0ce41f383e612f4ab0484383ea210a25ec2df03ea12f24a1c6ef174124ee243857b22c924963c7851323f123ee6ec93890a2f057428b4639890e18e2296c3f70b761342131c52d04c523de21b84310b222492459c3f10a5610dc1549537243518562ae86149157247c421c75b06751fde23d961a8ecb12343af474f8a56098c3ac95448e8b092c8c946ff809e012c254407780ee01ec99246bf82ea269c0d4464b891a192a10cc1bd04311abe218843700aa19463008f8682c7058c6ca464b8ea629d22bdc57b0955082678d9059041240da321d05920ee082c81b4097812e41f2320d0230c763c94102903e8c77083ca71444f8c76113c1078209201d18ee42190408bd30fe42dc9530883313e420c45b1a04616c41088203209516c68488207207d168e2ac929e8abf06f4a5f91368aa745b48da84d0889f210c78a4419891a58a4a26802887d711d465343c78c0a269219fc01b2d3d002e2978157067d00160028537271500161f5800b0a6e00fc002844f025e1f64639954f0ec9001600583eb001200fc29583c70a6e00143ec864b0a0e10645958b27259e4e945e8871f1622196c31d855302ba0cec4f18dd92a4a494a20cc3eb0a6e002c01f80050fb2192c00483c7033605cc0b8863b0c8615ac2af93d51416400c5298cfc800b001420c968e87d70f1c59083eb0a6e002c3ee819b131e4e643ef87390e890fae29b819b02ae0fac3a783c70a6e0fac3ed8a390a6e002c240870329da066c28383eb2a9e35140ab83c70772168c508837306da05cca03943b264e503c30784e9059a3c3c32d8f7f17d106760ce80f28aa70e640de82c71f1e55b42b544198c0616c42a986030b621062002d54f073214ac4a18a110cf20fe4002815702b6473427686b90d8a3f6a2d8c3f1001206ae23d925b03550f1e29b819b078e002c37f85b10fee0f1c005853703361bfc3ee85b18a6e002c01f819b0dfe1e442d887de8ad70e64a2c455f807e055c29783990a6e1b1435f86af00121f640b9864104322564b5192e309da13321e3c56b0abe14dc0cd8157078e141c0058651167e2d0c9d292cf16261c7c2f448558b8e16ec21b484987ba166c4d446418c96055c39a8a3709a21234a0683f90e1a15ba2b5c55f0a6e066c005856b048619022b5c19b02ae12041f88a5f0fbe1f749cc84d109ca1234b0687550ad51d160ab8d450772071ca76802f0e1a13ec3d294a70ede51ba320c55f0a6e19040cd81570fba1d143dc882987e254b23a2c157133119062af85370336055c1e3800b1172400c3ee937d26de294c589455f8016157c29b819b02ae190423d954f2d1e28444a14641801614dc0cd855f02ae19022f5c6b50bd628ca320d54f142215bc4a18707130626a22afc5370336090c29b800b07d6066c0ab8d45078e141c3a284810c8214dc24083f10abe2d0a3a7ca630fb51d161e3853700160fac0cd85070e891906075801b0c811d160ab8a112a9e14dc3ed8a630e06168c48f88b913521d140b99383146e3cc4854878114910fae4e0819a878f14dc0cd800b07d60f1c3a7803f0fef18ec24383990c8604bc0ab873512de171c3af95f905b651d21e3c537078e066a3a7c5370e9e066a3b2cde50add1d3e1f5800b0dff04bc1e6815718e627bc4b743eb8a6e0fac0cd44dd89ba28321f5c3eb029518ee40587390e9d0fae37f863b078e220c442888b21fa20b444090e70a7e002c08b874f07d65914005864314350fae6ce83eb1b411d3e1cc82d7074605a49c2907507711bfe1e38651807e002a31dc3c70f92002c1c48f9d0712373c3e78507073220b481c90e7017e) (q (ReplayFast.packedGroup 6 0x23643fc88d5051e11d406b872c851f23046818d590e520a3c8978be5026a13ea0f2c769075614dc9368d9109e604d40a68cff0e5207940de876b113608e23b9c7690fbd0226044891c89f706f4537876b07721b7404f8773221508261048d5089e70e641d5926d026a05340b6912f0e3e51bc27d876b060a072416d868284131f0ca4f87c3063606cc28c853b11ae08242798b2884131f0c29b84f31ae211d410480d70e721cb60c88f9714490826396936f0f8649b46c8816d133a0b341048be6851f1ca4147489b8dba1dca1dfc51916520efc591471780fa004418d81b3164214648b08c42807f00fc03e431b800a00fc16589a126de263c06b8d450a0e0dccb2e8717113622cc18d8b209167556c61b489b95aa09a45d747179a06556c5f2470f964e312c1348d6e863711d448d426988ea09a215ecb1115aa54d459341e599fe356c5398be080fb00440f2807d1656141c59392cf274a1c7c4278b1080fb01f46aa428f90de21841a59473051e4dd203ec07d14d6141c4408d5080fb01f40d982bd0e3e213c18d42bd8a0e4b3a03ecd4502ae01f415e83a3296a0ee439c809f2d3d0af628d82650a36141c8b093a5189501f6283807d1aa24e9467e407d82ae0e8ca5a807d2d5909968b08c3683cb00440f28d5504ca00140d989691642141c4328d030e6228e448442659642146c2838865189209049d193a1057a20ac23684711a0643f46a0930b12e206ca0f2c0111aaa00442838265000a25a40d981e50e2e2c420f2c7cf12d21a4c28381e50e2e341a0f2c507259e2f44395872f0cce0792132c01116420024621851b04824e8c9d0870f04ca20ac2368603014a18bc87e82c9265e337a445ca5320051c3e28d8a0b27410b6638795bb04ea490a15ec2d7296a213ca0480d70e3e07643d9910f0525079628d91610a36141c29d88d722122f443c5839703ca1e7c271854283b70d24661401183b6320c0ed8af303b6004415e889b14d632a40bb82d907563844470888d07922254645808917750b662838c7511aa43f467d8cac857b076c00882bd111614dc16c489b805a3082445c88b14d60e6470888d511ae238487e888d19f60f2444a8cbd177e324c0de8a829117141c8798c25279e309a15ec0110a6e0af416cc03f0fbd0af600881db197223c465d41db857a076c58242bd83b62d2c15e41db85b200445a5888b0596516c28d85190366055c6a281db16860eac9be83b926de597444d853f11c22234ac383c9159d226e23688b9014222ca0edcd4502ae2bac5ac82412b0e0eac9be898f11060ee49b78b1b01ae2184b2e829303b62b72445c03f28b6146c5a148818e4a4b3a16ccb4b05b11daea7689d3060d0b6628382d9007e0e2487983b51302318216cc507071243cc1da8c67130a222a0fccdc9283631fa008cb4b00220b640fc8af307120ed444190fd11361f0c5a147178e624b3a16cc1f900221f3c59e41f9802207e415ec50721e630b20fcc38929c20ed408b888b110207e4153ce11036507e63b582d906da1c0c183815702ea01341dc4011857a00440fc8a6b11c62c120fcc2bd002207e45718b0d054e448cac341f9857a00440fc8c87119a307a0fcc4750e2e0ed444190fd113607e42828fb1269206cc4e08c3483f31c5c1da8885105a4e8c61940118d2600440fc801114d62d04471c51907790046008838911c614149a489c10082146423b8ae491c70e2447143bd88ea0e241de401193be2d5c0088c27119a2bf25abcb5715f5277e1c483b51106221487e882d11362de428289de96f332049d18b5a96af00b46124b558e8257b215ec2bd169729ac576c51928b50af615e8aed16aa2af46f94b35969a4c2c58a4aed8f922bb41da888b110229945a148e3876a2214416850715110af615e8717076a221441693a318590af647187c907120ed4442882d274631f428282bc91c714dc3ed88e307120ed4442882d2746319a471c8e300820e241da8883110a43f4416930b28c61c7c4278d1f288e30ea471c51b0a5e055c1c483b51106221487e882d28c61c7c8f485071f3e11c44718d772836313a598c619115d2cbe7df82eb05de405c9ca9086963f0e943a38b0f829e582206fc05f11062214880818d01be062a585c0d706bd2bc600c801502d52b5e9098f30841b3cec86a820d209d025604a83349593170401444bb890a12ea55dc365165d205616e812726751ffe2858d148e231c4449946358c6a26ba17ac8150ffe0bd254ec109023e001a12fc82d230605f426d825e937f0b5ca5b4905903e26fa296c52d0c25234e1c48a9c85eb0e3c17a46f98a261eac37c824d849a241218fc3a52c690496092812b004509161cb878905a6046437282ef0de20d8418f824511a523ae014843d11d52ade18387a522d12ace1a489ce834b121424d41a38346069443c4ab18dd60e446ff4aaf838e008a553c94b08cd2a06291878b150250a24d5c50f095512864d58883094129661cb8a5893b74d9c4ed4a9daba60d349274a95901605a4b02414593a20512187c30f0f81276eade8e2328560424070872713b52a4e23c82a890331c9c40c49e98f1e27a443b464d873a19342c787aa9523114c37a4a8f87f200a24fec249074227f24bdc39112f52076084881c951704d445e43eb87d62bca37cc6f90e16170a544cc6527362d02543c24f0045) (ReplayFast.packedGroup 6 0x51623a890a81930d1439488ba8187071417a85410022030c0648b23028a263c6228d5b01ae4e8c13488351ab224b43e291391ab9051617a80c3164606cc1df8c44819307140648519138206ca064c2f5018631140e282f501862c8c3c387c91ab1030e2a082f5038a15a41de867b131e035c2598011030e141c573895f16922bd41a7958704823e54a7088830192030c08c8861052e0a4c32d946f04c61c7c58a8a9b03ba05122bac67f225515a60e289c10a8200441c282f5038a06cc28c856915ce141c23b87c918d515a60168b368a830bd42b48c450a820bd42b483bf164515a612183bd85ea071400481b30a320ef42b483bf185e31b4465834f18de117c3e28c6a8ad300245838b4909bb159470843bd85ea07143e48b37005a0ef463542f5838a0bd44c780d709ba15d48a4849b138235cc3e2870e89bb0e242b496130021126eae9882d11ae137424d467f870a3e722b4c24305e915961a7967685eb0bd400481b30a32384446b882d2ba6458461642f59672384446b882d0012574c58241c5838a141c17a85650ad2146c33d8c4527464e84415846d08e243f44b88d3c8cf700b462d45698ad2357a2b2c1c5169a526459142f585ea07146a442f58a0e07141c481b30a32159400882f50ad200b42358c3d076a05541d1888329c2532c94e90fd022e11c4075946302ea314438f8b0f00350bd62b280110712071457a8ae7169a561c12082f50f16220c43c8155074652d44308b0a8acb071400485650cf600b4617846b29a230f233dc5070ad343cc6384565838a00245a68b0708d6534458a41c58aca355428d8569038a574a2b4c5691aa915d612180108ad3146c0048b0122c230a22b2c56500220484a70456595da150612181b288d74c2c87a8bea860b11ec41442f5969a2c543888b3485b70b4c1a282f4856b35d4a8f8d06801f003c696400985ca002415e4223924624ac88090ef044506364418885105a0632111c18b031b44043c4818d03460b6210fcb8317524c2c5d141ef942a1e120e2c82d11ae28320d3c74d140d05864ac8246826324440fe85bf086d03be150852b12220a7c276816481d30b5c9b6800b02490206b418610801705ec53b40098a6e066c005800901ea15042d387c9074e49b40a9816d060e157c0408dc101d2087c11682bf131a1e12074c2bb056a1a1411182f10f090206167958a80170024005853701ea3642005c00901020e6c235800b01d249b40a6815302da03bc098946f0d161a140d38305060e0b6c0e24131a4da05b41cd94850ac604c40b08c3f03de069a0b0c153029a0e9c0bb85e50aea093c2984131873614d41d3953714520c12077d26d0f8a0e6c1d382cf0e2e1c3437d85690ac9020629b800902c211ac00580e924da05b404087df0cf603bc4ee855e81df0b143d14081801203a4936816d001614dc0b0846b0ac652141d3917d01020dd41b3802f0abe567c40686cf026215a42e386b88103020415f867f059d03a607480ef024a5a7a235c2d702aa4db4936969f01d204920b0c5351335002e0ab846b001500260b0941702e214dc00487da8d7313b4aa0939e886710cc44b8a70879313ec3c242659a4a4c2c6e5400b9a8a002a0fcc0a102e905863c7839b02c20b5c0aa936d133e470412781f5024a0c120b0c1610e0607e461f94170bca034c97d42619aaa4c2c67e41f982c21c0c1cd83a701ea505c0a681530e2e1f3c16741618e6e0584162839b2112098454283750609058639b824304ca11b40fc95bb0d7605820fcc1b30a32141c29d88d511ae238436c876521fa20b444681f926164e8c61d4265848606cc39b853f0db20994add86bb0d720582132c8e1111a235c41688d521fa1464283876503f24c2c13283c9128a31020fcc1f9079235523b2c8d521fa2d0c9858cfb16351b66470888d11ae20b446a90fd0db24e8c5d78bad112a2ed239bc5370fb91cb648892c686070b5c53c800306051c1e20590ba8def269483545418e0e1bdc3be8540838b07142b44717ab161c5c1ba95c08e2f2a1cac54709a00612e485b45f58bea18040144131ab8204c44b346d995a64c2c5704305874e05dc39b81a7060915969f5946e8a8315a4a3741298252008a0f7c1ef221514763b284cc83f307e45ac44fb8aba15643b344f385b2062a278c92312564404877818b2a22554a25fd551123d037e50180de88d704ac0ba43bf8a32458218dc5070a3a235446b9101105a53842a0818d153a40e2171c82d26550b66034881d03010af600887ec82ff00440bf8b6e851f057410cc75b0676172c268417f8a3a516c64a403f8dba05fa008c03f00223252104c565262d07860f0829883cb1b641714089813e456a03ec0c7185900fe01f8011199500fe38b801100fa00fc5908089063606cc28c853703ca1da43ef95bb0c5e28e410493f311b61fec6a7933117bd082609783990411079604481e51aa1082616c821883cb389c09783990a6a0eacb2b8709079a31cca7682db01ca0dcc3418aab09e2106c2354089863606cc1d5879102ee08240f283bf054e0224104831b03660794588872926de0efc59184850a320eac46a88d911821fe427984bf0e7204d43b484fb059a0af20f2c20907561e440bb85370ee6022429b831b041206cc2838c7511aa1dcc46c87f9118221bc1d5936f03ca1ce406b850718ea)))) (q (q (ReplayFast.packedGroup 6 0x353c28388811aa61f3c6a842918522235c41695d31a9114c628380c90fda00442988b21114e5052298c531005a29ac06487ed0022141c440853f0cfe299229fcb290f9e2c9a298c0c9005a29ac28388810a361fb40088b2116822cfc1c283c108d62c64a5a80f101d6098c5a3870102a606a4b4f8373009e12b2064c7ed002200b453584dd070a032227ec00104c62d3226ec0011aa90e3e884882d072e4ff488e8e0509c60e3a24dcd51063236ea21dcafd15f24cf4577438f81821604458431f896a10ec45642bd82f603da081cb430003000408188f900110a9e1248399057e45e42e4933909fa14c2005c399001603a416b929b26da2aba000c0010ace2bb40d9400180020a9c5b8810316d600b2153c1870fd9040e15e800180021f2408187ed005a29ac1538001071e141c5b585191a9e2c8423a8c95146a14f46ef88d511ae18cc318886f105a44249a2931d0a061e7c08e811905d20304372831f19fa1a841228733028226ba18fc7c3075614dc18f81552c1a423a153c0010f86354a148c567054d00060008d5102070e142b381b30193141c47440018ace06cc26e85610f8a126c3f685611642353c0168001068a0322000c567036628e4016800116d63252000c02d073a144c00080c9877e33f2000c53f11b61fec2e888d90ff2204c46a886f0e5203241a187770dba000434f87aa80030b4c32f832103420a443708a250002040a24dc5491c22159424d8d488acf001401645618ace15840168005036615a628c83910a0a3f3a2b3c561005a00140d988cb1aa115860168dbb1aa6141c00281b3069e59dc63a454994d600b22a0c5bf067514e658594b489db090441942f3871e0b940d7882f28a20bca257c2c3229d0d0e1a1879a85e70bcc98e449986ca44d218fc535063e1f7a238c34117b1116e2478982877f1aac1ce86f885eb17dc17a43bd82f227f20bfc17f19090e1e12b802c83cb044c0f2433f82ee287a17ac6a90bd50bc6284894c8003201c00042978ace408a149d1011c46058443c42639c22585446b421da08a42b49128ff483f3422c84e84971f89077630f866d10b6241a0e7c045033e126472841c58a9238420acc15d1051054e0a78814805b00b43f6414d81ce2924901413393220712087c5130955030e0e984aa814735240908cca811304cc0bc91c680bb05641d08b0f004500b601683ab0112087438f867d0f8a1f24061800901a60e7c28380a301ea00440c8810f08da01746448829029a054c48c8a3b068a33f20a9d673167d053629b895d168101763e483ab043a064407880eb03521f1402e81f906e64c2440a82e1290a1d8c8e283f301ca4cfa02ec7c90756087407a819101e203ac0d4867d0f8a14d43c88177029a2054a81837308b6118402e84f50dfd0536a428297238a0064ae7410f8012030c016808901461f243e280f50022043c28380d31ece14fc87488d7105a44249c38a88821f0024061802d0112028c3e487c501ea0644008844b12de043c0d9405d8cfa08743c88019052e540c3ab875108b61184871802909ea0f6c257859d00b9043e28c85070a72235c41681dd2742098c6ee40a38cfa0eac10e87c50f9214d4a5a898f24da52140b691c501ca59c2044c53701121f7c0a680f1018603ac0d4810f01a622e429b8009005a028c16585350f2205dc289867303663d540c881f906e64c2440a848b26de12ac91e84ff0e161e949ca803b087a115c514907920260d6c2c2907a829b043c0448a4101a6030c2368537001200b405182cb0022364477c9059069e2c82044c0d30186043c45c8537001200b4051846d059600440e780f101d606a43e185070caa02240a98abd08ea28e48798c6081130f5c05080890299073e06980a3059652d46c8926d1df24dbc0b695f3029a1f0c32a8abd02a72cbc82e410f8a6e0024061802d01460b2c0a9810f0fbe14d43c881770a6e144c835844512f203c407581a909020284b4f410f81a614dc00480c3005a028c165898f1b2206cc28c94d70a0e043a0a9c02d0186054c0aa8b1f26b652d41b9809f025a05d20a9c0c3005a14dc00480a30596141c4de81b30a32034c0878153039e0e1a0a9c5370012030c01680a3137a06cc28c82cb0f86141c087936f0caa034c2408153039f035c07880eb0322205c0d48f9682a73644936816d2be605342f281cf26f20dd412981530efa0cfc1784153a8de57ac3448683142a1acca30414d87ae12b4980805c821f0a4c59040a38146485434780f521125344a0b80d3021e054c0a692fb00460bd42b187df077a463c9b943bd8a260f5c25684a900620fcc27642f587561e440bb87c305ea1cf43a1839f095a0f6c33a41dd8a0e07721c3cd911df10cfe1ea84ac85eb1df42b0946e852f158cb2d9570852700241c38f9e805b030c01681b30a5e055c8f485070e3e4b3c6338177018600b40d984870a5e055c26691e90b8e269c0e289f9052507162438825124900b60618009038a00b46338ae508e230b46278c4308d609a461d402d87260a5c17a93a3005a20ac43090fd0f1609840aa83a329a252d464a80d704820d7c43c42f58a32516c59042978a0e0a4e5a190f31aa909a60aa94b5102a03ac07881a9067d098e2b68c62838b07146338507001230b41c789011885077628c8b410ada2cfa0e2c5192742141c59089451685) (ReplayFast.packedGroup 6 0x54aa26cc5bf09b214f2403c44309fd1fb61b2952e842f057425881a7042e57821f1c42b009e0f8a144c5cb0511150e30c85428fc70e3c45640018002249a3f0c00111bd019e00080668057000401547bd80022f523d1c00119e11e6e000916a8f0f000450c477780022c5a3b9c00115ed1dc60008cb48ed700046d8476580022c923abc00116751d460008cc48e87000468c47418002342a39ec0011a011cde0008d2e8e63000469847178002360a388c00116891c3e0008d988e1b0004691470b8002355a380c001195d1bee0008dc48df300046b046ef800235aa370c0011a7d1b6e0008d688db3000461846b980022c22355c001199d1a7e0008cf28d17000467a4689800233da342c00115d119fe0008c5e8cf700046234675800231a2336c001179519a60008be28ccf0004602466380022fba32fc001182119260008b4e8be700045a845eb800232622f2c001196517460008ba48b7f00046c74575800235b22b6c0011b6515a60008dd28acf00045a94565800232da2b0c00118f515260008d788a7f00046c6453d8002336229dc00119390e4e1c98cdc887710ec88642378a46231c49988392856062c38f8a8a837f147433c952c81931e143eb405380a6240c97080f280a7589402982c1019207ac0df828324ba163404f823684f3196436d40539206014c13c82c103d6598c11940c98d025892029c90301660b04124853b01920a0402980ce8193192474180c88a770b04b12890303d6092405992b12c3e46a4b0583c5037e49742c682368a6f007c21f8dea8a63163492e451b8f261e54014451980022c9458b83411611141e0d696328a0b0d8c95745038002374c6998cf70326371a27ec07b07fd07860008ca481c300046d640cba0b6414c2029054815b164c117860e812314341c5878920023e54ae880911106221437286f10c6221840d1882d2aa6046408e82e910f202b406588090fc21f8c45f80e10cc6078226ec0011729136600091491b0511de0008dae88eb0004673418dad0a063222fc58d22b90636286838920020634a7544198002106221dc9b514fd10666188c7926be31a21f5c3a90d1e03cc9d443bd8f7201ac3b743a7874e2ddc3748b7a874f1bac4a1438793de1b74468919521b50c1633e830486872b5c1a190c5082242b21a1c41516f90c860008d69199e1bbc6ab431b9e2e415c07f8f5085232b5c84c84132115098e78b90530822415a130c26118161bac5e442618dd21bbc5e741f58a56284420c84ce83e727c45d341efa0ee1dc482c41c5800235320a2c74114e9040e0008bfa813b000404e402d8802024a008cdf1292100261c280058a422a7a000c011005a00243f6948b020600042a483892b02040c00081ef028a00b40048011049200143f683a7038a346a0f7c0010712040c2a49581005a00240088249000a1fb41d381c5162500065908507005a00240088249000a1fb41d381c50a9214640008a390a7a235487e8260820713741c485070a921464000810308ee36e20e2c39912d2267c0aa884f11ca550a0d8c78f077a002a016c1c5005a0a440d8801119961364a458b74838b07bc0d881c503e623c466841f3838a0a440d88145199507be0d881c5052207d42a485190a0e07bc0d88a050a7a235487e81f32616098a148c1b1160907d667c814519a907ce2a4802d002207d4a6881f283eb0e7400883a121fa09240d8942b26ce1364afd871f03ea334a0f7c1b1038a141c28d853b11aa43f42a4930b04c60044a6881b103e607bc58384d91999098e65f8aff028a331a0f9c1b116e907be0d88011051607bc26c8949063507be0d88cca838b000467781b1836207142a48e1111aa43f4131930b11ae07bc9a288b719f907be2a48e1111aa43f4131930b1a3d06c60f981b1002200b42a481ef0a0e384446a88d721fa20b49858503017e280468d838719f907be2a4851b0a0e14ec46a88e121fa2234985964d162106c60f981b1002200b428385491c22235c4168503017e280498e811711aa09241ce83a10a26000429b92550fba1eac256831d0c8a12ac0d684890f0a247c0f785bf0be611a47ff96332bf6113c5b041f583ea1c043de8f8484c7152470888e1111a000426e8beb1a4107ce0d88011005a141c2a48e1111ae20b428180bf14024c7400084dd020636e422f8475268e0d341778dbd18061c04160907c8363141c0d8851b0a762384446964d05210716008853729a906c628385490a3214ec470888d09ba2fac0d8800104c6349a0d8c0010a9213f426e84d9173a534400840c984920e8413881b1058609241d08271095e07d40f98273050100462a4834307d60c8406481c50fda004464a8cab08d6229c6458a8d04d2326a190c7ed0642071400887cf0192325499e8ca887d71fb419081c500220004577843b0f9e15a457d43438a9207143f6801104c63282190c0c90642141c1a143878a3629421a1c51b038a1fb40088c9514a2329a190c0c9038a1fb4008850715de0fac4a841c5805a29ac5768531019214fc28288650fda00440168a6b119607141c3851b000235446a78d49146a15845468d3b0c0609a41308cfd126624d439882d3268a21c41a1832117be076405289a28ac30e4446a88d721fa44243da87b30f3e1e8433486670e561bc4457453f8192146c3f680110aea00b453580c9121e)) (q (ReplayFast.packedGroup 6 0x1440ab954d0a5e032ca5a898f07be47a430a83e08197055c07580cb0d7e0352065c1572a9a0dcc247899700a2066432f8173270a0d941ba8259038a165c2cf83df0ce646a414387570ed6250433f40518486032c02882cd0202066414a809d0f7a05dc0ab8a1113821f6c099866713d6040e0e281e1295e1d0a028c1570486066414a809d0202040c0bb8a111382032c3ed813301aa0142099c48702650146065819902ae090c14a809d0202040c240854900a207d428c81c508ea0d043a141f59382066406587db0f1e090c0ab87830f0228dc39a9393067e0ee40a683630f55014612189c103320a540658157013a040408185490fb6284400a809f0aa605d41a1805100ae17fc3c082330e6a0b2c246839d123e051c0fa410394da029430486ad25ce0082080c2950332032c0ab82430746202c3a695e122a627fc07580f1089619dcaa6809f0a9212c41a1829d20d6098c23988328197066414a809d02ae090c06583a310161d34af08d0f22a627fc07580f108961f3c302867709b2553404f8342819706640e28157019629b40cc85490332090c0ab80cb14da018c29791e90f021df424389d513221f3c14a809d02063ffcaa683e105ea021c0b980a701ca53141e386b10d8a28cca1783b501ae2224409810106db031c33f42f58d7e14dc0ba4103895a05cc1a186c5149608ec08142e38d561c2c8a486ee8357029ca1283fb08c500860ba80210aa608e4a8c87bd0ccd032e0d58157019603567c0954b07bd032e0cc87cf0a2a06ac0318295013a13640ab8177019613d421f84ef1322265c3c0967d088603541a1851906da05cc3de8115013e008a065c1990f9e14541718295013a06ac03184d902ae2844297817709fe1234065856f005211440698a33038a0ed444288892212204c20c856705ea1e1431386050d823c243de95a08acf0a540cc89c102ae14bc0bb8781098e351c2b3952d01ae530a065c1990f9e145417181ab00c60a5404e84d91382055c29781770bee1e1426383fd0ace0cfc04f804d0f7a168428c86bd0195159e2318d2b14110b8e3e7819905c60a5228cd08b211e103c84c42e38dba146404e850b05c61aaca34868a8a331c2c4ba86fa85c7142cae9882d110a07145f594690e610a560cc89c104860a5428c81ab05c5146612189c103320a5468789870f9e1c4435c91490be50b8e0cc824313821d941c487730ace055c297877705c61c448f48aab0e3e1ae428c8beb05a6198a171c2431382066414a87cf0332142c12189c1052a1d941c485f322921ae4b448665022e0b8c0c04665aa9e35140ab8175060e157c17a804d07720db41b18a2285eb13bc17a8784852b1d941c487730ace055c2978b3d0cca0f0426b83b51106221487e8861105a1ec40c181810e3e02fc08b91e909a22a540ba871122da1ddc090829506261ae434282cd045616cc18487030be519a61c48dcc8ccf19a433687ff0ccd1b863f088d30e2d198e49888828a771b8429d87410942198a184c39928d2298436e83088e77164c3068cb10c251c1e8498707214a1a6c8514707a1261c1c34c90a08e0f1a5c84946c988123ce2086d023021a3ccc789438d882a1c1a187c6c9071906361d2830e828f0d8ca8640e18a22193201fd2dd2b8a0f7a004cb3d01c200246748d4f007e36940c681471a3606644328b96828f038459e803f1b4a06346a7883501c20024674885b068e2ff43e88db70a1a0e24a2b8521027e20e439d882d2212045c9cd93fd18c202fc0de85b3028e45a20c6cd4f1b6a25cc6dc879b01c200240cc8b970f8e14840c68db68f3725cc6dc80e107120d241a98d1b17fa06645cb87c71b6e1434879800518c2014c65342dba1ee4d9a01fcb3d01c2353c01f8db505b636e441a800919d20e2440c85231a362a7c0ae82d7194e4afca0f871f17fa0d4c1d842db9b6a00246748d4f26fa346c41f83491b365a143cd403f81c22cf442780e1001233a442d88331a360d1c5fe87d11b6e14341c490f318c206645cb83192832362c653882b0f3e0b0401f400985ca353c67480e1167a22546d282db03322e5c44b8db511020024653488181c21f444404897912a3694070933d2c2e36e43e38db685b722546d28d1b0682216c6da883f05b6366a44ac0e1106a22546da834f070a0ebc4418885105a574c6cd883f1912275c6dc489590b60d044198d1a910336dc28690f310b631841a6805317f921961c480e10f9636e43e88db7001f003c1da483381c21f2c6dc8199172e219467487d11b6e20cc6a7486582ba0384292874d23d2366c2588199172e1f2c6dc95d3105644047118d4f01c206645cb834d17fa07ac65380dd1679216e6a780e10fa236dc1c48199167a2e5c1d78883110a440441693fd0f9615346dc908f01f6388a427c7cb1b7120fe68d8db501c220d46a7838906920ebc44280e110322acc6dc81b3118e1e6a41ac199172d205e375838b129e53ac40b888489e7148427945ada2221ecc2d6850d28d229843788b309067003c02f46778cee5824011400f85ae220c0078884904b11e441f481d82ba4f223d7c0e925350e9ead287ae857b05dc15e41f3874e07ca180c37900060c0240bc4d726691fc63f882d48cbf071439b865f08ed1cde04e87568cbf0d3c23a45e58db61cdc2f294af0cbd1afe24386be902b143455848098732) (q (ReplayFast.packedGroup 6 0x1cda0d3c1a72bc10a4e07e80fb1df5065e21b833f001502ee0bb84ff0176065a0b4c3fd0015037e05d87f4801734ec0b48d810a9206641dd8d7d05aa0e241da88851716002c0d980df05260bc46bb429385aa35fa06fc2c30a91002e16a838900160a4c290800512a6037c59943bb8f96152216ac54907120ed459684db05a9002e0058c9a85270a4c00487cd0a9104f61da88830f12068c2869617110a20b488084f31845002e005854909a60a4a005c50d0a920a4c3e6800b26920022005c1690a92002c62c87cd027a1f1c62b413d87763152005c4eb1716152414983a90f8e1f3427585010366002c0a588832202515c3e58d7d0a7604f46bf453b9b26585c66d400b8712018ca7c94cf00c6515c0058d088a0315240a588850a02231c26945018a921f2c6be88852212134ca008d7689a71f1c6bf42c3918e35fa149c1691b0102469a2809082d32cb414981690a1a5232149c2931afd05a61498d7f0586335c1c583b5071614ec0b48885105a44249fe8e05017e18bc28080090a462a7c2698c9a8587095c0b485490586452488884eb0a7a29746c28b8d0a461c749bd823703661cac2d6453d8a9214f4161c293058613ac5c742c3852605a46c9853b070a148c54f8c9f04920b0c29f8d090742304c689453f852615241a088ed17d61ffc0d9888317ba361a29dc53b05262ccc0b48b3d0a9214f6b0b853c8a77152429d8199158914ee29d8d090a9205a459e88190a7b1f546be453b96060e6414989bf16650a4e0b48d7b0fa615220b4c78b0a9213ac5968389076a2954a698b8b1106221429194a1220243f40b491090f6a1ecc883818b21e60b5481c81810cc2197406d80d91afe031408482931c0a1fcc36586330aad14bea2483f900611466291910121fa56f43d99367026a1c7c45e81b28a2b53e40054501971613ae0cc854882d3152487e84d70a1a142c6bf8d7709b636043e887b31afa1c7c3928727036634242928487117a50a40b48b8a89b714346bf87c70a910b5616a87c71b010b56442882d20721f4c00480c1018a4e6c1c4818114aa220c87e87d11afa4d9c0d9821b00422e2a10dc78b21fa44041c48e232b7a50ac9bd94a1103201a408487210cba086c3f782d5052501f603e8b04844b0d8c1b2822502e20cd226cc7970d261f541f443bb9406313a174ca03002504f612b8b8b0366004e286852107161e2461183b52a0e2984a348883110a18c488081a3105a062c9fe813d026e02ac01e801307761fbc3f48005048e21a41b0887b0d9a0ba442c44a187c25ac41ef420787524dc20dbc207036e097442288fd143903d607a887e830b0e242758e050dba18bc2d99327022e0614516446399d628f46ce95d3105a2214b26427982ba1d4c16f91e904f1110e0e2838508e910662b283c70ac10fa60cd875700121dac3e28021013a1f3c01543c7870a031c12f43c5858645c2099c09d02650ee6010819a85c70274171438d9f7a1a6c7df433fa4220e343648f2e84c3098419f8c1a86e717641a8877486bf420434b9082867f1e5c1308c090de62f32190c009180218dc5d8430597d60d041698f951106136c43c42f5804206ca14ac2c524c50a460638b4284c716f49cb42438062055a0fad19b2d1507c60ab8694832b0e641ce820882af2f0c02c94488243143c8fc41038bde25b2080c54d2a59032e0f8891f078902363c587890ad1019e0bf95d30e0100860cc802080a333ac1a08d1c8043040403381730042014408187370d56197c065808d0e1604847e24103820604060e2873700a2197c08081c5296a0084028865f0196055c297848723d24c941fc95f9095a129c08b850114b5019e0ab806702e9040e03387370042014432f80cb07120ecc442882d011a015a080c38901270ecc442882d00ad023631c87d880af015c0804067832a03c407580510e6e06a404680670265023602887370cbe03ac07881a901ae090c0ab80670bd61aac190870b22b2574c415886106bd019e02880eb01e206a432f811714b6015e285870e8043090c0ab83ab24da1d3c4cc81c501ae1c7c010809d1a8a1ce43b98777077205d41c4809f0942019a010c08d0126055c028926d0e9e071412180eb26de26643aa865f03ea027c35f969f00ae008411986c10fbe182c16581030c9907d6046809302ee055c028926d0e9e07141d587910cbe032c297833f077214043f381f504c61464118905884c714fc29e8741175627142df8aad0e2d07d60ab926d0f220cfc02881c501d6197c35f81038a020edc442882d02010236049815724da1d3c12181c513321c7c07880eb01ae1d541d580510cbe032c297810302e606a4046866707721b843f3829104c61b0430941038cbe040c82c82cd0d8a14641c4853a82074dbc30986110f8a1b042c785e520c212b43d1408d8486055c936874f00a2024c0bb81c503ea03ac9b7865f0d7e5a7c33380570dc2546404686130d823c5a049c17702ae0144936874f038a090c0fa80eb01ae4dbc3c8865f019612cc1f88a5f14da0c14272848f067e006c2188f0708da1ff40498667059a040a049c0330802080404988011fee0fa484641f58c921ddc35c9617138a17cc556871082671aac39e870b138a1b6a080c389030211d4090870e819701440ab954d01960fc452f84d109ca13dc246833f296a263c4868a088197) (ReplayFast.packedGroup 6 0x4474987803d0216048c36f87f082ff1f0c0bf86ef024e1be43a387370d56066c2d3887f28de0554b1985eb01ae117432d81d90532218c9a284b882ff0e243e18747024e1d5c39b81b302fe11cc345964d000a220c2e8886110fe51bcb1980d72c5905fe09381b30e6e519c3a3819b10fe51bc0aa963301ae117432d81d90a1a0e241da946911062214430882d0532554c0bf82ef097115861af877884d3008413491870971155e2a681968aa73c6c20190648a6b41dc83283fd20cd043e2cb864f021e278a05dc1c5017611da016d1bd0059149e43b969888af14948808a571c45111638490cc877f0bac7e840278142009c00d43ab80ea065a182cfa31f3610147d4423f8db60694385421b8a4e079491a928083cb49fc86840cd849e092406641778dae1d7206fc50f090e4c9406f84fe82731e145ff40bb80621cdcb0b8474806307743b4876b0e6e197c10d87dd076e22144168057077e00243b487dd03360eac0bb873708ea1d0c16987570ed2197c1db8885105a015c44387f9110621bc4308443073a1e3c01081b30e5257fc09a813924da035c01881e513ce0e040f0823f2a1e4c1c182878d018a030435085d50dda1dea018d26d0a6a0eac0bb85130f1e1da427f80bb08ae1f042b180f1088a06a4255853507561e9401895370e0d086e34983e883bb19fc0a5888522120774633838904360d241a78c3b185a06649be8b69056a06cc63293110279086e10d8b690cfe077463385530f8e31922a9cae50cfe0e240a58885221220b489c93112ba24ff409e8c2d18b61b7455289648437066433f41dd8296220c0ee90fd26ce317433f80210a322da20eec14b18b62b9433f850b0712271c441888521fa20b49b390390302317406280c10a4a07740cc8b6883bb43f49b38523153e50ac9bd821b15021c8c0ee454f8a32220a25ccff3211a12e484f45178a2e430229fc40f0a7d1526a5f92968a2b0e8428a453f86be1a8a29ec9b70b8514ee1af90c48a631b3c56445178d1a4382130c6dd28920982275c17b02f2006a269c39d123e50e2209c41306be2b72262c04f0941128e86090cb07d642ca12ac50f04a9127e355869f22261a22239d4d50ee1116e1f88516880310042ef44598802178a20ac4011ff50fb620083ec8017174c00544138bb6002a208c4130015103e239800a881b1044005440b881e002a204c40d0015101e205800a880b10240054403880e002a1fec40500150fae201800a87c7105400543678bba002a1afc5d7001503be07793888117022c85d432d869e205a18dc59310110c0600b83ea804f009c22d42e58d4a14c2170c4c512c50b661b58300858716441f142b58f8e1cda159c2c328190abe3e8873684471434111427d872e0b6212fc38504bd09ee1728b2e84db143452c425b8a1a096a0fdc51b1361074628d874a800f272400381d0824f1f2c1dc40d18e7e283a045d0050972436a042c5bb16e501b6068916d024e022c02d93ed1ffe106c0fd85cb010a161c2cf87570a4e01b47c381ff08ce13d4312802905be10fc011826d23660cbc00e826f03ad09b616f859f00b63e1c53a91a52542075c93d832d04dd07fe3638191167901b604587570a4e167c02d83e500064fb47ff80d122da049c03685cb010a161c7c381ff0c5618a49d788770916008c8c9827b04da034a13dd4c904f507fe014848924990346093808b0006016c9f68fff0836167c7c380d10eae0f942938a9081a3016c7ff841b01160abc2c387570a4e07fc13e80d083ff049cad4808b0eae149c2cf805b07ca000c9f68fff083607ec09382af1f0e01b40f585cb04b202142c38023091613fc31280292c360b8459c831b06c607fc1d48a9903ae06a408a84ab026a27a435982b328aa20e441d914710e22c745ad82b52c022c3218dd179057647241b38a98855f000c2cf805b0b0e4fb40fd8fff055e09641af83fd07ca149c18d817508b2114c0444459a7da09640ba852708a6128a18dc0030b3e016c2c393ed03f63ffc03681eb055e0ff41f28199010a0c6a1fec08b0ead0d7e001859f00b64fb412c806d1ffe022c2c381fb03d60abc15882ab144205d49f680850eae0f940cc831b87e2116422995d502d50ace5618acb1582585c56642af88360a6e3638009032341c4275835e824f4b9c001805b27da049c1fe859f04b205d4001805b27da049c04580850b0e064491e8487093a122c0b583330f0a09ee1c38b3e824f022c28787568117000c02d93ed1ffe106c2cf825903f6134c77c8f8701160a6c91c923c8117022c042805b0b3e3e1c00193ed0b9609647ff841b03f6134c77c812722da054c18b8489093e00a422e8175294e09ec1934127a7da0acc45a829b02ea049c079429b832248f4287819a8117167c02d8f8700064fb412c8fff083601b40fd84d306363be420082010b0e47249dd809d07ca149c04582b327e204bc45a84aa81170abc0c8829b05ca000c8b691b3061a0c9c15b808b08ba1f0417e87d7070e1a4c87483571ee623cc2a78f6c855f0abc196916c8a033c6478e86991e4113ce07f8f1c89a7016c8d484d289d741c434c869b2109136e7c68f1d01fa41b2269c05b27da07ec2cf82591ffe106c37b43fd893e48f2148c29118cd0eee7af82931e063d121a1c00b099645341fe433f868610e400542d58016184c1a142c38a22))))) (q (q (q (ReplayFast.packedGroup 6 0x454c258874d0faa05d497680a724fa4e3c3c290e50e364254030942e830b05fc2478023091a13d4099802102ba061414c811b26821b04a17893d020654941344185826619640bf84e509ee13d4295808907be0cfc05381851152128c2608387113906161dc833f026619640ae81850f9a1d641bd83d3070e5ad481190cb097a33aa0c2c133004205743eb8185098254b4a0386b100c1061632c938f070e2e64654849b1b7905fe0ae89a702fe05e60bd8179004505fe1dc852b02ba133c3a68025134e04cc2a58063098e0f7c21f802302c605cc2b4810b02ab1b041344133877205740a98487134e018c099802302f610fc09041338772143c0ae8487025a1bfc0ba411fa02641e42df8f548237184c070810b0a82182a081c2990d6a01ac081410b8c2603848a640f5a6860cfa048c56f1be9004e0b99353060e0d8cb5a96ac801f0b5c031800f007e0a3c292815d27a64d4c94d957f0a9a085cb5a954306760dc43a9880d00521f4c337804d02fe10f40d584c7045614d2007c17f0a4a0574097848709564c949e990e52521001e59080f5158e004c291838901222c143ab800716820abc59f88191626003c1a98ad902862bcc1e087d31679003e00980f5158e0244582800716820abc59f88191626148c1c489570eae0ec488983b329b61c7c59c8883220243f428c8b370a16296c7ca811f0156281c4ed8af2800f03d456380130a460e244ab87570a1a042c59f800f1626547c59c8133046e2cf459b815514b63e54a75811f0236001a0aac091160a03d45638013001e2c4c12d8ae50712362c286834728322b64415818482671f543ab400f80260e2407a8ac70122003c582410b802603d45638091160a206411f8b1306a62b640a1841715e6042c57240138eae2d0c00987cd1679004e3ab8b4302aa1f2c59f8091160a0ad45a0830d01ea2b1c5018ae5082e2b641a9813300262ce20aacb4301ea2b1c3ab8b1303962cfc1a489cf16720554099c389076622143ab9685026508fe07a8ac70eae5a144a7854f166d02465908091047e285c59b423f8eae024407a8ac71642585c5a0961d110614643e38b42812302445a08b3f0fa21d5a048cb3f0eae02443ea8b3c81232c840488a0315c9024659080f5158e0e4412b80911b9d072e3e5875682ab1f1c5a04133918e2cda07ac1990ead03c65698ad115c22b744358ade81d713740008742817715c4a994061a0ca41dc29a840b089641aa015c061067d000607a80010e6e00840154067a88e02ea000c0670002136402b81c480cf1cdc22187570002136404694d106da1dac0aa83a30a1a4ff4415882d10c2221402f85eb0cf614e42764001a9a200240008b550eae1f6c92a851300ce071439b81cb088606cc1da888501d6147c1e081e081d710643444067863a0e743d58645123e141c0d6959080030e8c00080090eae055439b80f529a252d407580f101ae00840d98067026605d408b81c51cee1c3a099c087020a103c052801b05ba0252033c443101e204440990fd105a222403383b5293615d2049c51f06290006349809307d21cdc0cd800102661a24355875100be220c87e8021261606ca099c7570d260fa43cb82e30d26024c1f487970e6e066c000850322921c3423582f481271cdc221819b000204cc24f8093047e0bd2049c737088604cc32f8092893f197c24f82f482671cdc3ab84d90aee142c09986ab21e6015c36c45778df61c2c28690f300ae19d2099c7370886574c4168885076a1d5c26c82e280031cdc34980f507d21f2428687970eae197c00086b7026515263ef81270fb50a6614c80e122b914466f38e8101fe381a240c38507221bba1e9c40f0011077e1838a2d264d0386240854d0b1e164428885930aee17fc2fd858d01c212043e385c321520024811820104ae162c4238899108a23f4420908f21960bb402390c71d92067c1e985d11b7633ac31886e328060e642a488bf044e0b0468e904903be32a22e8c76d0dd2433431f87b90c3243222e1d02301a60c647b3825d218d120624085110bfe197c84744818bf6180424040e181c214442c685fb0bfe1f742a690c681c3170c2a685ff0bf61f5c2e185930a22408c2ff80e101a616fc7b345c38bf617fc3ee45bf84ba0c622d9c07327c5100e8548f31080642da2a9c55320cd144628885fb001116b62068f3a86330c6462145118a2218042c9858f0bfe173c2078b210b5a2cdc59f92432c2e2c122d6cb3f0dd2500449487f90ef60d3c582967f060d1446300840f0eae180420785ff164216442c6858f167e2d04288864d05661f1c5728b051686561c442882d2ba64cf459b8bc30365169e1f183c7233643522c3c4cb0f02065a2b7cec907c63b6a2b4c54d067d159e79d8407217915962188651032d11ce292891102ca0092208d0af082243521e3c40d215d0f1681192cb008e3ca218cc1dd18c50a66354861284d34194835840d1e35090614e942e82ff152c39b41238e9a28da02bc1230e6e1dac07a802103660e240aa83b5110a15b423a882d271a4d1402b871f04d20cea091c12309ba03d40f083a107121f6c34083c5076a035c44195e70ad9048e26e876b01ea1d5c18c856c8217561c120810b110903d60e2817f0eae1cdc32f80f5076e22140f080bb078e11d207ac0f50335042e1cb8789105a44241b0955327fa) (ReplayFast.packedGroup 6 0x7fc28e807b00c61a9c1398173040e0c0c03084c70ebe10fc3238a43004653b404f804d29ca0d6c130406180c226b20dfc23d02e206fcb2a4303a196436420590b280575a8c1ad8307005506fe1398837001a08f40b882190e92171c3aa81be84e708f40b8804f0b2e3e1c12cc25905cd08f6103819904320dfc2cb81cb047a003489486b5032e02448c88217090e07fc35d8063047613fc1818fff25fa1894a8c865707f248f41398ef90dfa03c60788abe847b1ad4b0d423b847601b411e4239847208f4162916c8723423c845840d1e4d0dfe35a833e86fb432c79e840d21650dee2c6852c86db3d7483980ff1e450d9e19f836180ce042c237431da1ae432420290be862b171cb468386861f419c83583eb20c9009601290a9214e10148564025804a42dc1fe90c4804b0fac20590ba80030094000430388e6000217ac4c500010b9ea63800084ab095400042e3a522000210dc21b000107960f2800085bb115c00040df81be0002130c26100010b56297800085a7146400042c993560002121c2430001055e0ab8000856b128400041f183e20002157d0d1000104860908000852f20940004237846e0002142ca93000109e6463800084b7251c0004247954a0002122c9fb000109065e18000847f5124000422587ca000210cc5250001085e2878000840f1f4c00041ff8f9a00020fac529000107863e3800083971f540004199833200020e2c47d000107063e88000834f1f2c000419b8a9a00020c2c54b000105fe2a3800082d3081c000414180020fc42a2413388f20002091c1c114f9046e1e98006820310d40b44047808e0f42065c92f2999030655c8d111bf902762ab8000811b067c2c4830f0ce1019e30980e10c15015e78d840720cd00c68bf801524dd00860109012800300043ab4021a0b2080c81b4001838a000432f80310d260fa41db8885105a019a000c1c524a202342b680cb00ae0004018869307d20e2c04e87bd075e2214884882d09b20084020846b271a26ec397872b0f0e511c70285432239008601084dc800300040cd408d8f9200c202bc0310d260fa401884d9019612040e287c9011a1814349850d21e60ed4a348a611106221436e86f110de068c41687852aa64ff433f871f023a030402b8743105a554c08c897b1552233c30e806f0c7a23f43f440eb8a6a4604835403180620712065c09d08e900c604e84750336061c07580310a920e241a083af110a20b4884888310de002416981b30ed61e2488e8e05119a554c9fe81a306c218c408e81190182032c12387eb0fde244c0a08733119d032e41693fd0182554c08c811d2212447437886e50a1a1e2443782d30d42091425b8733096a1f8a018c19b0e6e1e5c06587c3004206cc32f83b7110621bc442818708ea11dc01880eb018e097caff956303c1032e39b844303360ed444190fd030e00840d9856d261603aa05cc59713c502ce2cb925c812b1e541be837f06d615cc181406ba1d64ff2012c48f004900ce87493fc80572f3460d91491811004e2fc86b50d5201ac0e8400f88b600361dc800b08fa463a005c15d001a0b9c00783b90a560574005874d099e13e427b849909de0034aa681230faa1f4406884b1002a086409980130056207c4be91ff048100ae3c2833f044200aa007c15d00161d3424c83b9001a005400b8125001d00ae3c2802b2cb219aa009c15d07720034005954d0faa12c4009833f04d2089c16740138772002c3ea87d1001a04cc04f804d034e0b3c32a8007127e0f4c14b400b801a00cc00a815d077208640998013013e05cc027804d009202cc08d80cb0fae02e434982d7060e003c36e836307322aec04a91eb0d02498c08082890015047e07d80068017001c18c811f00163d3481180fb1ef5002e0a6821100160d9c7b0908f072a422a0a6cf6d0b7e435208fc85f1801032e18687d301960e74a1c84d31bae192a065c2cf01961e9408f40b98026003404f811b01660124026804f0066005409983b9004214ac0ae827901721f5a08dc15d0eb20dec90a88fa8173196405c811b05061a9c13983f90201046e35886bb02021684a8a8a8e81731964186839f01961ac435d82c9108602e2065d05920fa404c0f3907681731684363802909d2094492c40b3801a004c024804d02ba046c36086b5007f0a0c08f4013801a057401f801281133be40ff40819e7a570c07e8fae807f0574099829902361b040fa82688027553419f400d82ba003498d83fb0e9a54b4a038299075500361dc817f0266057400682d700260204258874d27b21264007803f02e615a43c1890481034df41dc815d02361f5c044839b02e6003a009c00d02ba02041dc817f091e008c24681330faa040c04481730026003c88d82250932130429a408985ae0ee4099815d032e15a42608499007d02061dc800d051e0b5c0bf813302ba029c0d381751f020cfc14c80810202130424c400d877204cc0c287d10fa6003405383df05a900360ae83b902fe06143e887d30236139409984f709ea14ac044848f004612340ba800d016602e41ef814d073a072c14280cb1155072e1ce92ed04560cec143875b123d053607982cb00c100361dc87d30f8e1f4427a81330a560574a03846709824e3c19d8499029a557c0068946830b05fc272813309ee13d42958089077212340ae81850f96)) (q (ReplayFast.packedGroup 6 0x367cb0b8ce281eb0d3c0ed40eb860642747ec900b045e08a4817905105d60c44661406b80d6072c00440ab96ea2e445c28adb16fd01ae09381c1033201ac6df8b9b1aa603d40a5865b05ba220a035c0a5013e05cc15a80610d26046c0038127009a003404c8199010e01ac0558b851a9252848a488cd192a332c62182c1037a23bc07540ab8402021c1c483b511062214444882d2212204c082810701560314081822b20d5040e70286332046086428688cd223a38145518ff10dba18c4420830710ce2a045ba406b800e34846d08d550326280c6778c6700d635140de8399062e2eca075c235032217148bd819105620aac07540f59b7e2e6c6a98a9726f502ee10c8217090e05cc7718089282615ea009c01301120f7400585bd00ce1b0405d800b0b7a004c3088067001a013407a8a3f26aa09248b640f5801616f400986111a8a003405d80f503860f2c03383fb1d06008c21f812b02ea4eac0818185098d040e4e6810282573a0c10c84c3030a13fa07ac23322da07b406981bb10b902ee00585bd0026184403382071a8a022410c823114ce027c04c8e83004610fc0b98171060e29a43898a371fd1004e00981732b65004e00585bd00ce16440aa400b802656cc009800b01120134095812d017616ecafc810b2a3a0acc07a40bb825a04ac0cc8089009a086426884cb234205c424687d7056602e4a998989017649243dd8564817702ec05c412d8256004c044821903c204b426884cb02e212343898307037e184c96e8164837f0864265848d234227d2096c1e10b76042c30680f5814a03d4218412b83fe081c009800b01120864095812d0b7629a428e861102e20c1c07a8165845a154a096d1a10d5254c2095c207009a08642f6851d0a3605c421880f50996468427c848d0a4e1aa4014855f0c5903d653495928027002c044812b043205cc0b684d10b7614740ff8a4d06c1002e044800b02ba265c26884e509ea13e4009817302562932009c28f02ba351410c95b327a657f400d80130c1902260268085040e07fc04486a901ea04b411f81650dfa06fc12282e70b760574afc41bf8b22121c10b82190b7a23aa0b2c12d047e0224042820701ea1b0410b8487043215ec2f382451dc63a0c966923d00aa054677c8006825b0224042820701ea05b409692cd05cd03d610c8061048205b40978bc123d10226044806102e60cfa044c0890b3603d40b8825881eb02242cd84a5090e07cc0428217043205d40ad815102ba05940018f7900b605ec12a84ff07ee110401486fd01ea07520b2c48703e60224252859b010a01340b286fd005e0fe42288a2e82cb121c04484a502ea08640ae808503e608e40b29519026a07fc10382170332179c07881d707ae0154048923d07760a3449081bf03a60cb423841d7894a085c0428207090e24ec12a41d3846e2fa2044c23f02da022207ac23903ae0b1c11d4089847e090424382191322297c0d480630a6e07c2042c487043202140b9812d0112018c0d580f5067e07c44c880978a6e06a2044ca27010b121c026823f05c6166c04283d701124b3412282e70b7605744f683bd2bf10226243808507e207ca042c48705c608fc10c8217009a003403181ab05ea09547ff81f30122015443b923d136a114c16a81d30fae48545228088809b021411e804d04ea025c05c811b23763542042c085000d02e60d5806709ea17a204bc275068a08f4026819904320fc405c836723f6264426684cb0b1a0d0c32981710b760e74154926125ce2d941bf408584ea0d14026819904320dec3d4809707a60fc405c836723f6264426684cb0b1a194c0b8808505521abc973837f84fe39248e64097812e173c026862f0012052ca5886a2812f0dec0f08275012e08f48dd8dbd06fe052a1bdc275047a0134317834306ce0f4c8dd94ab1b750d9e1f880b903e50d0e2d1858d05ca019c32786252a6507ce4cb8171032d06ae10c80670216286a04bc275068a08f404b84f5017246440d5817109860cfc22f9530835709d41a280b9232213d411e804d04320d8419f817303e6005404c81aa8173123427a8275068a08f4026821907e254cc8fd834302e202e4052837b02810d0e1f8961b0bea23da04bc097033208641a183f122ca297c8fd81710862165c3b78b9c86870d9c4c88275068a08f40268219232207cc0b8833f0b1a019c1fc834283e746440cc8097047a01340ba8361060607cc0f08b9c83e719540f994ed08fe0c1a1b3c275068a08f4026817302da297c8c88366868b085c243823f144e4bf213ac23d009a08642ca8dd7042e121c4c887a50caa4bdc3279241073204bc9fc837720e909ce0cc8b84812f06645c287ad047a013404b87970fad025e003819917360134004823d03320e241da88890ff62214416888321fa1e943178b990a7e25c426b90f32072060418c80bf022e08fc5c895d316ea2adc13a92e7012d08f60cc81c1047a2e6c09381c1047a36fc11e81c106b6220c0a58d52847b09cc11e862f072e1434702844d068a248a1bfc88306b743f49bd83458cb60b72139c1270c5e52ac6aa423d833252b45c2404d8d761ad402641bf837e34e41a78d06837f0d141a08d72809b08f40b9827300c2072c0a0804c80c3121c171404d847a05c41038219009a223c2ca8a0f0e2501367418185037e08f40b88219001a) (q (ReplayFast.packedGroup 6 0x81c35386bb011a270c000819b00f6081c0e5818507fe098c03c80e7094e05cc18a8235005501e604c966300f102660cc82352a49023619f8fff232248a489492fd03e2005c00a80e7230e0ffc1318079033203da03cc9f706c612ba03bc07502fe066c03b833f1ffe464497c9229225207c40728015230e0ffc91a85a306b2119c08d81c10f5204340cc87bb04fe46ec5ff4077823601dc000833c80ef270c03a8785033646ec1818173095a36747e58497215101d60bf819b0b7a163435a80670382193c1728625009a2a9a038d0cd219641242da808c80df066c01289c30139015e02b806f00e201cc36082310c2501ce0cd906a80e301bc02b819b004a3ffc02783e10b3600fc0cd90cb218e3d9c811825d25da16c484791bb06320bb45ff81df19d501be02b800702fe066c08d806f004a3ffc027803f0d6201c407d830500ea50940cc82c5239901c67b284051ed901be08d8057033611a4360830e80af066c01381971ffe49bc00b801500de046c360805680df001c0cd8f672046431c83595c304ba1b0418c861303320b0407b403d8d6a0d52013c403004e3cac1f58f2e805f066c360811b0b764332013c403080e10348534021897a0efa000c17302e200bc010806905ce13444cb800109ee13e4246802700de01c401e801b25ce4084823895b1f921cb4a74832f00860c348a9824f03ce1c648604071804205cc17a84b302e605c4010802f00d20b9c161802700de01cc7da8429009a413c7f2904d209215e403885a90d3601dc1f688a311ea10041a5845880e701bc0b8802f004201a44cb848d09f213dc26882e70586000402781730966305c03c872d29d20cbc0538023061a454c12780a90e320c1c04c90051fa640a4038810900e5026604c8fb31fb208441768214813316a403b8fdd2016010c0f3407780e2049a037c027004205c4017806905ce0b0c0b984b300de41047e28ff3211a4264396810900e216a4186810280e748640cf804313a101be0138171005e00343969040807b00840b982f4804f00bc010806902e205cc013803d211901a6027807b083e029a01ec04f043212cc01e80a700ee01ec161911b1ff23f2485d8915218100f620f895b1ff214cc7e44027804205c425983e700e616dc17382c3004e3fcc802820b007a10a41f6804d2006228c80388f50af21a6c22c403da00a10140cd9002804f00840b883e705ce0b0c2db807302e612cc01383ef0622076445088a50616214c0a4924b02122762013c02102e20f9c17380010b6e01cc0d0802f02e612cc7e28109004e0fb400d88a501521fcc01e80431ec24074a909058804f0b0c84c84050336423a010c19b003f009c022802f02e220a4a96800d2d46007c824908f11160264811401f82e200bc0378045009a009c414800d2a5a5a8c00f960b00d2046c360907b1eaa404c83c80210b0901a6034812b0816413486a90d720523db41018584804f01140178171004e027c0a0800d023601a6034908e813f009c022817102e6027c25887810f0613449e48a67023604b4183888b1985027e2dc802f02e202e429680a114be4f24ad7855b09ca13dc3dc819d0d2101a682490c51116082c5e94027839601340178171043201a4013867d0cf20034b05851d2d461ac401f4069805e007c3548140808b00bc0b8872d001a01148eb95af005e05c43968133001901160b98171005e1cb40b1800d003602a4275830d00de12cc0518fd721364024022810900d2108c26890bf0b9201c404f40698966013486e8583082a2244410814900d201c47d690bf084a03aa051c171005e1cb400683f1014504b68118fcb05d6423a07ad1bf0d321a5c86a40eb85120a6a051c171005e1cb40b98163001a006c275830d00de12cc268899729d21724197832909ea13dc07a80eb014642347e280710b5e049e0848103a3be0fb207ac24f11ba487c15d40eb853e3fb2051c0a9014601a403891891f35028e186809f1f9216bc1f6889f22ce028cada8fb281472edc0cd842e813f0114084814910460c2c40d87e5114229c42aa819f07da408411090c080df00bc0b881730966422c7fa8fc70212028c037872d001a03ac853809f00e242c40a485af061622841f6409f80de00bc8eb809e81d705c4017806f0e5a0fc4006406f82e200bc84580a302e63f1c7fa8109033212cc822806f0292209c185885111420874075809f14ce1094a92901f0516080c0f140eb896616cc85340a39fea0c34188872d2089027e7cc802f013e01240cd80a300f60fc405340a382e2501a04fcf63023e066c854409984062f4a03ec0d300fa33a47ac8f530d2e3d6a00fc017003e029a017c19b005d01ae1ab8875233a162c0da8fb880a334740758d50805f05cc052809f056a003404c820102e20664035802f00a235140098023015242a48478fcb2006009408480a317323474445813b2d6a073c81140a3a18a46ec70f835f0b8e57e40ff800880a301848478fcb014603d402840eb9b3a36ec0c98cea805f029400383d3040e05cc04f82b500c201ac026800d013205c410c80eb1a8a004c2b58023004a034c0bd8103052a10fc4d48127005e4de422e812d08163d8c822901f215e06dc858412d829a40a2095d08b08164262093c59d0e2606147f44103860e157c11586c708ba4de2075c65901d6118c51e80f503f2) (ReplayFast.packedGroup 6 0x1cc236842f07e6026c2758001036605cc01f806b095a01f4001891101d61c7c05a876103c204a205ac1a701f62d7a03ec0150011000e035807308da010c0018f750271000e0bf871f00063764439859903221a3c0814003800600040b88173002a2aec9a995e503aa06442ae855b08a606143dc84ff0d22284c249406b80024b042ce82f905fa088497980eb0d9e07ec1b7877d136500fe021807308da10bc1f98001026200fc4ee901302e60c1c7e08bc6807f00fc098901302fe05c4039846d008605cc1868abb00fa582cb3180d3087e02d423382570f3a0a040668fc120fa07bc03540cd8b2a14c203ec17302e200fc55d929b061a04c4809804300e611b421783f300023d2407a907d0efa01cc2368173002a48bc0f0865925ee0b8c141924700fa0c8413d403f82621c7c809804300e611b421784eb02e205cc4888dd9065e0c3419480cd1e924bec00d933b01ea41f43be888f007d03d602181ef187103368098073008605cc00a960b2c3e034c06685a50602272c4f98bc701ea0bac7e09363071904c6809804300e611b421783f3013605c40b980151eea03ac4888dd9061a12641d08339161e0dd416f8023127a4bec06982570502247c03593631f8103ae0b8833b06262f4a056c14b10ae5372021c13d0262010c0a08136808704c4259927102e600540b88fbb007641ac2dd810b01d61dfc0568769040208a480990592cf6010c61c906900860bac61c884b207504c6216906b027604c20a0c46d002a050209dc46d002a04ec0a0c42b0586164493c804f011245340d98171007504ee09d813d800206ca09dc137084a02948329059002a05c47f6803b02124a64219907c826f11b4187800124e104c60b98fba825b0cfc21784eb0136028483580150402416483b86430422172c80988730b3241e434d80088257005439d833e82531d8c8f094850dae55ec0ea4127810606640b541219636103c69a410d9aa2541c6dd410397be03ee5b080f78e3a300a07ac01516c6306438e8be481e31e04085409782fe0f7c04b83e081d710b4ac640d58b7a019a05dc17f09fd017e7b885cd1ec900560e581ff0332017c5c280bb00be005406a82071aa503566aa850d072e1e242908725102a4c149b39319126624e441684e3107a09f40c540bb9aa2017e1038389002a001c02f80d501261a4c05d40d5871236f400a805f1b7e0316178813c80bf066400a80070d262e741c4851f05b6262c5d380c50a1a017c9c6825714c251a4441872f0e56160487e8b310f6903165d394d916d902ee1c483b5110643f488085211846515409b84b5017636ec9b38dbe81770e241da8885221220b444688830f121434a34944727fa38140d184e10b0203144ac861b11fe18f200ac015036502a610b812f2d41028e6a88b852aae355204ccf671eca101c77e408da3520792040c02725a6065a038d2b107fe45fc2ac9223067e598c024821a802b07fc00a8099011a0f744f2919b00e2072c0068615070d01c60038099002a023406a8015013202340b7919b25d207140cb81cb13ca081c261807101025a3c2314071838a02440cb806300e1027e000833e8133071400a800102aa0cfa046c1cb038a022202ccbc717a62b6c5fb401588f60004154808d0bf211ec30180890c0e00040cc8207083a3e1c973800b002a015402c954d0cb2057409881ff0d822554130836d01e1023600087f680f3291c07d80ff1e0901de34b87b4809f013c0b789c324de3ffc1f08aab042e07042ac8705034e02ec27e81730956039424581cb0236408c0108ce900ee425407982ae80ef03d418e4075887a00a2010c021212d012e0bf8460806b00d40cd804b080e431a01ac0350336159c85c404b806a066c2b38f34806b066c025803500ea3bac7598591079501d60cd807500ee0f1c855407780ea00d476f807700f204848cd85a7219d01de01a807700f300c486a4077887a114c22a84e7006a0fe476f90d51ffe1644937919b223e13a402a824302ae10ec36791a522961b041418ef92d022b9203ac0351dbe3cb47a0859107ba0f8488f8217002a45fc21d92070d8241e201acf3b00ea0f8c2e790c700ee461c106904f089611247d58fff21ba40ac935884d10a2467401c8805088e00d412b80d31edd01de1f190c71dc23b7c10c8fff2056084c03b8217090e201a03bcfff20564ba47b7844b1f023eac4f28fd5006a06e486f40758b9e1042038c185247901be83b840b20c9012e2d690c6808b16e4033403da0ee3c6c2049066805701c4847401f833601340cd801f02fe01bc01e82990056009c97c91910d6a019c2d187a5204900f600f819b00de163435a817f038247ec327402b803e01bc2c6803d0d6a066c08d81b302e2111200fc04b0056012c00f87a50b2a01d40bf81850336018c048833f1ffe46449149129093a21dc00a9241247a114c1ff81cb0d76011410487ed032a478a025c19b009900ae8c3801f0f4a01d40bf81850336018c03d89c307fe48d42d193c703961aecb4682091d0600ac073804b0dce5092015c4ff0dfe0b8c21f8128803f01d40cd802b0ab2165c19f807b003e0ffa022d3c70cae189415c402b80ee1aec3538207039601d40c2819b011a01ec4e18303008a00acb51801f02e60ffc2568263062a06f42314045811a270c02291868057066c0c2807500ee)))) (q (q (ReplayFast.packedGroup 6 0x30c1714057800e034c6d08d210726054c08b801b00da0b3c77c401383360d6a004c007002a0024017878f033607840cc8d55170a015c6a894a1192a01846a4801319fa025405e8ccb073603a404240bd834a574c0b381b2812b004c67e80611a92001c01781e11aaa00540048199170a528464a814303d6332c6f78c8c802701846a4819b005e06645c281e11aaa005400480571aa2547c39389c50366230c665811b06be004c065408587361e3c0d882d70f5e56dc973812a80c3001c017819b03322e140f08d55002a002402b8d51294232541698085105606cc9b3951f2aae24e467e80d7107a515409a80611886034c1c992fb022e01b416780031df101b64dc817480c300bc003819b03c2355400a800900ae35440cc8b85010a06cca8f8cfd056e332ca508c950742555c06b872505a6245c1ce962704922f7c2ec837306a21b742b0825b0c5e10841d382710cb612fa02bc1c1005d014e0f0802f805e04cc0038d530a1a0e5c071805700a612b436e911d125643bc0c180bf042e12a427a8a3100c200bc00a8009119a310c04a8d51067e029400d80a117be1d142ec806c80a702f40d980e300ae125400a8009000e354c4668c43012a35441cb850d03322e14290805319fa1b0c0758ccb044603e45ef4053817a06cc02b821701ea06645c28521005e0f5c1ea8061012a35440298d5503ea354c00380150012054c0668bdf0bb201b44db853d031a1224347826d177a3252036c01501e60f3c03682cd20da13cc7ab40f5826600ba05ec02f00ae025405a406181c600bc02b8095017a02242138060817b02f467e80e300ae125400a8009000e354c4668c43012a35441cb850d036603d40cc8b850d861484665822301f306f4a7340f5817a33f45ef827301d702546a8834b0e52015c10b80150012001c6a988cd1886014c6aa86c3027e515c1918ccb107220ec168839904da21c427c832513ce325205ec0e300ae02540298d5503ea00540cc83a519122e14a9b81b30a42033405e95db0c19038e02b80951aa2354c08b812f29e61bac66540cd83322e1401780150012001c6a988cd188602546a88417014a332c2789138808b3cfc0cd90cd004e03fc1eb808d1ee100be02b8015001202546a880531aaa07d4057810b00ce011406a87bf24d233f40d98729005e41fa057c35f002a046c0654057812a35446a983970a1a00540048d49261e24ac8778183017e02bc08d835f00ae032e0cd90c480af019c06a85a300ad02be0038d530a1a0e5c04a8d511a924c3c49590ef030602fc8a48ccb26c2045c00a8009119a310c0298d5503ea02bc18d80cb19fa0e9420b9538819702bc0cc8b851aa602546a88d49261e248c88091491996515c0d9813307e2002a057c199170a005400480071aa623346218d492292332c1cc80951aa24c3c491910126c2045c057935319fa515c0d98001016304ccb0d40af800e354c2868397012a35446a4930f125643bc0c180bf2292332c9b08117002a00244668c431cba278400a80951cba001c6a9850d072e35446a4930f125643bc0c180bf00122334621914919960e640298d550f222f7ca1c81c90da621b47ba82cd0752449c0b484eb0542378a04ac053034e3552029c0071aa60e5c2868789002a002451a8199170a2334a508c43192a032c06682370366547c67e80530742025466580af1056248cb0381810f3e045c36e82ef01620bcc07140af8a46440487e835d1c4656f43d9937b015e18843f5831e81c7054c5aa8249072e1434415892303061e8405f862f050e4bec128836526da07a41ed80228163085c29183970a1a1e2425684a90dba120ca79911d02320474491910121fa22b41ae8e2326f602c430f8160819b032c0038199170a005400494a1192a354c4668c43072e14346a491491996066c04a8cfd2a3e06cc14b80e31092033204ac0950a29038e000835b099205d2066c3990a460e5c286813502e205b48e895bd067e13c40138c730cb620e43d085bd264218bc15640cb802a1eb43eb40c183ee20bc01340b582660222059c5ab0622032c8ea40a781f2001a047c21714c501e67f4859b09fe21dc071407383360092037c01f00ad010e6f182012a32010c43e882e80770804166803b036501b600a8201059a000a035ca4700f23d1c07e8efe80cb045400d4043818225ac55a82051cd900f62cb808e804f10c40134039aa0e2f7a016c7690b9e000c01e80650086066c19f806d00de404c80a857f0072001c016806a80df20bc02d92ad0b3e4b9c9518399044a04bc123940b09164d4c093817480db01f400185cf03360cfc021803d00da06640d39013042641ac34c800701fa2d84a4e8c0280d740d407e80ff1efa0f3c7a7404380ca000c2e78015007a01f402185cf08363c64280869b1e3e07040594065802a046c039402d8b56019401694cc808704cc19f403f8336415a01ec0030b9e00f40998196800700fc0528002807f01cc236804300de013c00a800120ee1014833833d230e05c47ba831306760482001c19900e6005401f80030142046a01fc015001201a4039846d0086061401f84eb1d0e013c2078412807f010c0398171000206cc01d8173002a41dc34d869902fe41e483d85970c46170494781d109ea043a001c07308da010c01f812d000500fe02180a700f614d2001d0590086) (ReplayFast.packedGroup 6 0xddc0d4843d01e900ae9e481b302ea009c25c803b2a9a0d341a38a4f011a04bc97d805d1985000e30481c1000205c40b980a1000611a421281b3095a02542228517071201241da805f25f6220c442811f00ba43f48848c23043e2e4402b879912c1008e00c8781033601f40b38023000205c493884450365008e03e816700321e0c0cd80090046009c01580711296057a015c00900fa066c00c802d02da045c3c087830046009c2de839104d2059c0e0800d01a200ac0618593204600c4488863a806300e4600402b804e16f410080e1045a089c01483c52046185c015402d8f06007c01a8023004e16f41be839104d2059c0d381c102ea1e9c006802d045a089c4ca902305da05541608c8319de050c5ba402d82ce030c07795b30b2619045e98341178d008e0b381c11ffe16448cd911f2046488c11f8aab004206cc0188ced1e6202641c580a7003b308c5ba4019830a066c03e801900c6059c00f8023013a0cfc00e8785247605d4aa6809700fe4ac40af401d867e02440b3859b003a488c91e815e8047059c000804f00e601ec91a91be803b13d493b8079098605d200cc19b001200740c2817102da00640588437010610e40d381c10046587c06983cf234e033c05b816b007a02ec034849d0f0a0cc4195826b047600b40b2403d86d61e4c3ca82d907e604dc28d803d0262166c09183c3004a264c0218bc6804706140b8816d003202c40d98437087204d40d38023024e04440238f8717e60f22011c18502e205b400c80b1036610dc0418439034e07040a7802302f6016427a84f700d2054c1ea87850e3e0cc419581ad04a60e049bc838301ae308c0498b9c80b310dc041814f004605ec0d98439026a011c9738bf30f0a0ccc21f92fb178a02ec04a818a808f070402c82c8803302c421b8083087204d40d381c100322bc41eb805500b60f6403483f30366146c023806480d30b8424986d100d9019628d806500ea02ea023c37706e20da4741813b1bd2011c15e8dfb04ce0cdc38f80f70712024c5b340658382051402cc6dd07120ed44428a2b221244745cd4047817a29ec090401d83360704004801d087205d40d380b10366045c95083890f0a1c7c04995071b7d009614f82a1026d0076004819b034e070403e8001014a026c00181b3012a0094034804925f6011c8628445211e1c7c07d8211204620bc00e92e6808f0e241da88832202011c38f8093173a36fca2b82e8808f0ed4442910900da022c02f86dd0d36047c7fe8c2317350096004800101fe06140cd80470006009400d80a5012a09240d984eb014205cc0d381c107e60164171807700ca114c15280bb06f2146c16c833509f601b41c486dd076a02ac44191012bf6515c6904059804a0fcc001801b014a025412481b309d602840d381c109ee016407388b501ae03b407982a30166017408994f900da0e0436e8383184602aa02cc4f709ea02940018095036613ac0d38687054a0164059806d06761b7409c849329f20e2405583b51846220c442811f21fa20b49fe94dd04c901663599480803749d414480e70035011e0cd8025014a000c04a80ff04ae13ac0508173034e06140e08059092a0f34a4082e30e0a55bc96084f5008e0a240a44047a04642a42d8804680b300940048001000613ac05080ff013602940438185010a13dc04a824907e6016407380d701e60a8c082811310260e0444483830769016627b84f5012a476415280b300da0cec36e8139092615c4a7c859d0b620162059c6d50f6e284c3b34085804a0294001809509d602840b9818500ee021400d8ea900ca114c05d408589d602840b980770036019404284531d2e02ea00dc0a502e6244493a927b026e10fc00d408582e60284275807700ca114c05d8e3f1da202cc732407781e648f41bc811480cb05cc09b8803087e019202bc389076a22145ce8b9b1722147c049872b0e5e29843188485010a2a82022c51f00ed005600a8056800f0114003407982fe01e206ac01501a900ee00a803a8173005405c4191802a06aa0c6c01506c1019e00a80668237005408d418b8a22001a0c1c17f0b0d060629f800681bf05fc06f416f8726001a0b4c293000d059e207800681a305fc068416589b6001a085c015021500160028006802300440034163802a23220b0c17f054d0216042800680d701ac003415fab86001a078c01501e1056654f800682af43cc0034155802a24da082c105000d054e0bf8876829b30ac003414982fe1bd20a3c17f2c91050ea50800682835244003413f919a001a09ec015231d04ee6ea8006827305fc7f440d981b2001a06dc0db000d031e063800681bb0374003413782fe119a083c107000d04c600a8690825b005432740fd81fa001a094c015191d048600a82ca823b00543eb4119800e36f4a508ca8821f2e6cade8dbe820740e49fe84d703162e6a024c049011903fe05280bd000503e62828147037a025207ac17f06f2057a059c57d0165018610b80608167082c0594021835e0082075c13302b103a6099882881c704cc4c44025885e0092054c489015100c620e8030819b04ccaa840c9826654ca061c0150c1d02f600a82ce812b0054166408589be0e3a036c0150191015e099800701a64beca2a945f28ae04d406b805703c2485434789b724ca119407383f500c2511c6cf40618352)) (q (ReplayFast.packedGroup 6 0x2dfa004c0010006002c004813300221c9c39281b3001a2dfa004c0030022002c00481b30e4e001c38f8001103a2dfa008c0011739002600180010012002e0008b8500022e740a580030002220c87e93670366221c3fc886f002201f432d8013026603a4075813516fe002c4678b748027000c000800d06be2dfc1a487788023052c000888321fa1ec45ce40098e4a2e72003c005000e0354085811b005605c4040806e800f001c03e40018002004c002811b030e00240298389118a44040f083b5110a222418c882d1026031c0be81032bd2041a004c01100120014001878b02360e24462814b220243f40d18885111201f418c8e232b7a4deca15882d10261fec063816f01b2036c084865d0cc21c840838181006e18d2008c0030236034c148807d06be066c0088f6880270004099801303c2005400c8297052236840568008802b000400980d3026607840d980ff002a000c00281b30e4a555c06b814d00d602f4090876110aa05dc9b24015800a148400080d3030e0a447b38efd01fa15440514013802a04cc00c802f000a01f418c813f002500560028c4d0082148400b8495023a00bc3d68159118a440403e8319029604fc4428cab105a005200bc041189a00bc00180c503ba004e6cf850b02ad004600280b902363d9c038804901010006004801103c2004400b80010082004c00280030236485408580cb06be01f2000c01700221e440008249242a2d7434783a900fa006c06b9179057e45f44888a0880370014001810b0236052c1af88890042204c08280870336061404e8ecf2cf900060018005002e25dc00887910002006c00f8135003a037403e835f00420a64078818f00cd008608d813d1f49007e0c480dd003b32ac00182f11941006e00280030712121c0c88019003604d40c480dd195609e4442800d015e55a4094401b8f22467c0474019800a0222000c18701ae1eecb308189026a000417380df07f605e2000c0050f760f7c0c6809f089600040804017800a00440c38133002e01041f88001011201340588285149e09342c8876f242a1eec0714017800600444bb88c5118204cc1c4852128be035c4db8013242a1a3c38f8465026e039c1f383f5087e031425d80611b3d004e001897702820e240628caa8023001408e80030026005c1ce8389118a0ecc169807d1112221c3fd87f90032348400d81b3002225fc65680d704920e844818c030bb21dec36e825b0c5e007c34e84210cb609c4066891e8037001405a800c80330014001807d156606cc243808908da04cc1af81910195005e0018349069e23141698d21056e33ba009c003002e0d241a783530712052c4418885105a004c6d08d2119de300c28585e109a9004e00182db002606ca00bc003073a1e3c1c483b311062214443882d0ff2066c00b80191b42574c677800b036600445598cad0a2a3482005c00500020fc400580b08033000c0e691130365005e001807d06be007c12d86dd0ef5001e00181670a7500163b480038332000c0028d1d0012005c0a58883110a4404416910928ae06cc00080131b7a07846dd810d006614349fe8e05223a09e408b80bf0c5e1b740288309276e4b9c0cd812a800b000c5cc8009000a0c34001807d000e36ec1c583b511060ba40d9937d002636f2003c005000601f400481e11b7a04640d88163063100161868003001201f4003801719d60e141da8883110a440487e882d000a0e8412495d31b3a00646dd81e11b7a56f4711937b13ae589c60995fb026a035c32d8bff069a066c0128465211e10fc8c3801b18ee05a200cc2e904f206ca002c017001201f40018ceb070a0ed444291091106440408c8ca903c203740028dbb031206cc9af81350eb257746ce401780062e62003c0031732000c004831919d6561c442882d21d200cc12f8dbb195207840b18dbc800700643c18781034e066c0e0800900fa008c0018017026a05b40038389076a220c442910121fa4424087801d083a00840d98183028e121c8d080e30192285452786870f750086a2a8b9d008a381200ec389076a220c880810f095a0a140d994551722142402b4007801201f40cd80190046005c0b687810f0618240c28007083a12b400e815d029e008427a84f901ea41ac04a802523f900862fe85f10a3618240a28a15087a02ec1bb83711d060cdc0128094803b002403e819b0032008c00b80070106069c3c08783000617f42f8851b030a0074578816b02f2044424880bb087a285200ec41d0509001e004807d03360064011801702da069c3c08783000617c43048027000e454c0ad8183090e07f4973864120460c1c0108bc6800f002403e819b034e00643c087830046000c013801702da17f42f8851b0c1206cc79880072562587c0698055019e05ac1258893004e01548d380c1204600845e3820f0c8200fc13b8326800f066c00c8781001201f40d387830046000c7988027002e05b40e0815f01ae001c9739023060e0084676838b0039001e003908f20d63f2c865829d11ce4122015c44509a206ca00bc1a70f021e0c0018175022e18240c281c107120ed40188885105a00ac62983f502ea17f4304802d122200d400b817b25f60eb404a895502a252ccaf782f704de0bec7ed4035824a20c4227402d87ea10749e481750c120cec17f8dd91a860ce458792fb142a) (q (ReplayFast.packedGroup 2 0x3cc1a481c72a0a3e52003c003000201f40cd800700120784007961716ea04fc0ee850d07120ed4530946905e219a4442862f0dba2e4408b882d049a02a425680e527fa0f5405f8683005203e490685c70095003e0008b9a801b00240f0800f000600041c4800b069255a44428b9b2d0a09e45c8400b8002) (ReplayFast.packedGroup 1 0x33200045c28001000a000c0048791001a01f40f0800f0a1a04fcb0b81dd16ea001c347921507521454a42856302c253e4005812d0e2a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35341 : (runProg 6 (evenMask 217) (s35341,get4 s35341 0) p35341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h14 h24 h31 h38 h44 h64 h72 h76 h80 h92 h96 h102 h103 h108 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s35341 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3351,Z7368,(R u1 Z3 1)⟩,⟨Z989,Z4463,Z989,Z989⟩,⟨Z1818,(R (R Z5388 u38 38) u102 102),Z1818,Z1818⟩,⟨Z2670,Z6016,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z128 65),Z3613,(R Z7673 u24 24),(R u65 Z128 65)⟩,⟨Z1143,(R (R Z4614 u38 38) u102 102),Z1143,Z1143⟩,⟨(R (R Z2082 u72 72) u102 102),Z5508,(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R u103 Z2823 103),(R Z6464 u24 24),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3817,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R Z1354 u92 92),(R (R Z4827 u72 72) u96 96),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2329,(R Z5658 u96 96),Z2329,Z2329⟩,⟨Z2984,(R Z6736 u24 24),Z2984,Z2984⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z4219 u38 38) u102 102),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1499 93),Z5255,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2527 49),(R (R Z5760 u38 38) u102 102),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u128 Z3083 128),(R (R Z7100 u44 44) u108 108),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3422,(R (R Z7532 u44 44) u108 108),(R u65 Z25 65)⟩,⟨Z1018,Z4502,Z1018,Z1018⟩,⟨Z1850,(R (R Z5422 u38 38) u102 102),Z1850,Z1850⟩,⟨(R u49 Z2694 49),Z6136,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u76 Z182 76),Z3647,(R Z7718 u92 92),(R u76 Z182 76)⟩,⟨Z1181,Z4692,Z1181,Z1181⟩,⟨Z2179,(R (R Z5552 u38 38) u102 102),Z2179,Z2179⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6524 u92 92),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u14 Z478 14),Z3868,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R Z1382 u31 31),(R (R (R (R Z4850 u38 38) u72 72) u96 96) u102 102),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u45 Z2395 45),(R (R Z5679 u38 38) u102 102),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3000,(R Z6825 u24 24),Z3000,Z3000⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4276,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1590 93),Z5296,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2574,(R (R Z5801 u38 38) u102 102),Z2574,Z2574⟩,⟨(R Z3182 u64 64),Z7143,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3488,(R (R (R Z7581 u44 44) u92 92) u108 108),(R u1 Z42 1)⟩,⟨(R u29 Z1044 29),(R Z4531 u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1917 109),Z5451,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2762,(R (R Z6268 u44 44) u108 108),Z2762,Z2762⟩⟩,⟨⟨(R u14 Z249 14),Z3716,(R (R Z7779 u44 44) u108 108),(R u14 Z249 14)⟩,⟨Z1228,(R Z4771 u72 72),Z1228,Z1228⟩,⟨Z2229,Z5588,Z2229,Z2229⟩,⟨(R u128 Z2884 128),Z6580,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨Z532,Z3963,Z532,Z532⟩,⟨Z1414,(R (R (R Z4874 u38 38) u72 72) u102 102),Z1414,Z1414⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z5713 u96 96),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3029,Z6869,Z3029,Z3029⟩⟩,⟨⟨Z922,Z4318,Z922,Z922⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5340,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2612 113),Z5843,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3263,(R Z7235 u24 24),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3536,(R (R Z7640 u24 24) u92 92),(R u1 Z89 1)⟩,⟨(R Z1117 u24 24),(R (R Z4593 u38 38) u102 102),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u103 Z2024 103),(R (R Z5477 u38 38) u102 102),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2792,Z6412,Z2792,Z2792⟩⟩,⟨⟨Z317,Z3764,(R (R Z7830 u44 44) u108 108),Z317⟩,⟨(R u93 Z1299 93),(R Z4798 u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5616,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z2950,(R (R Z6636 u44 44) u108 108),Z2950,Z2950⟩⟩,⟨⟨Z551,(R Z4022 u72 72),Z551,Z551⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u31 31),(R (R Z5199 u38 38) u102 102),(R (R u29 (R Z1483 u13 13) 29) u31 31),(R (R u29 (R Z1483 u13 13) 29) u31 31)⟩,⟨(R u113 Z2510 113),(R Z5738 u96 96),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3048,(R (R (R Z6985 u44 44) u92 92) u108 108),Z3048,Z3048⟩⟩,⟨⟨Z955,Z4406,Z955,Z955⟩,⟨(R Z1761 u102 102),(R Z5366 u96 96),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2650,Z5976,Z2650,Z2650⟩,⟨Z3317,Z7323,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3372,(R (R Z7379 u44 44) u108 108),(R u1 Z8 1)⟩,⟨Z997,(R Z4471 u96 96),Z997,Z997⟩,⟨Z1824,Z5400,Z1824,Z1824⟩,⟨Z2674,Z6068,Z2674,Z2674⟩⟩,⟨⟨Z147,Z3617,(R Z7683 u24 24),Z147⟩,⟨Z1147,(R (R Z4619 u38 38) u102 102),Z1147,Z1147⟩,⟨(R u109 Z2115 109),Z5522,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u103 Z2830 103),(R Z6472 u24 24),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u1 Z408 1),Z3825,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1358,(R Z4833 u72 72),Z1358,Z1358⟩,⟨(R u45 Z2335 45),(R (R Z5663 u38 38) u102 102),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z2988,Z6770,Z2988,Z2988⟩⟩,⟨⟨(R (R (R Z745 u13 13) u16 16) u31 31),Z4238,(R (R (R Z745 u13 13) u16 16) u31 31),(R (R (R Z745 u13 13) u16 16) u31 31)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5265 u96 96),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2531 49),Z5773,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7110 u24 24),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3430,(R (R Z7546 u44 44) u108 108),(R u65 Z29 65)⟩,⟨Z1025,Z4508,Z1025,Z1025⟩,⟨Z1857,(R Z5432 u96 96),Z1857,Z1857⟩,⟨(R u113 Z2719 113),Z6148,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z194,Z3656,(R (R Z7741 u44 44) u108 108),Z194⟩,⟨Z1186,Z4706,Z1186,Z1186⟩,⟨(R Z2184 u108 108),(R (R Z5556 u38 38) u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u128 Z2871 128),Z6540,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z495,Z3876,Z495,Z495⟩,⟨Z1401,(R (R Z4857 u72 72) u96 96),Z1401,Z1401⟩,⟨(R u109 Z2411 109),Z5694,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3009,Z6840,Z3009,Z3009⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4286,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1594 93),Z5312,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2578 49),(R (R Z5805 u38 38) u102 102),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R u128 Z3199 128),(R (R Z7152 u44 44) u108 108),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3496,(R (R Z7605 u44 44) u108 108),(R u65 Z62 65)⟩,⟨(R u93 Z1070 93),(R Z4542 u96 96),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2009 103),(R Z5460 u96 96),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2773,Z6350,Z2773,Z2773⟩⟩,⟨⟨(R u14 Z264 14),Z3724,(R (R Z7799 u44 44) u108 108),(R u14 Z264 14)⟩,⟨(R (R Z1248 u72 72) u96 96),(R Z4777 u72 72),(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,⟨Z2235,(R Z5598 u96 96),Z2235,Z2235⟩,⟨(R u49 Z2895 49),(R (R Z6602 u44 44) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z536 u12 12),(R Z3997 u72 72),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1420,(R Z4886 u72 72),Z1420,Z1420⟩,⟨(R u80 Z2476 80),(R (R (R Z5718 u38 38) u96 96) u102 102),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3033,Z6907,Z3033,Z3033⟩⟩,⟨⟨Z927,(R (R Z4334 u38 38) u102 102),Z927,Z927⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5345,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2616 113),Z5851,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨(R u128 Z3295 128),(R (R Z7258 u44 44) u108 108),(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3560,(R Z7657 u24 24),(R u1 Z99 1)⟩,⟨Z1122,(R (R Z4598 u38 38) u102 102),Z1122,Z1122⟩,⟨(R u103 Z2028 103),Z5489,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2805,(R (R Z6424 u44 44) u108 108),Z2805,Z2805⟩⟩,⟨⟨Z340,Z3773,Z340,Z340⟩,⟨Z1317,(R Z4808 u72 72),Z1317,Z1317⟩,⟨(R u109 Z2316 109),(R (R Z5621 u38 38) u102 102),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2958,(R (R Z6648 u44 44) u108 108),Z2958,Z2958⟩⟩,⟨⟨Z557,(R Z4030 u72 72),Z557,Z557⟩,⟨(R u93 Z1487 93),(R (R Z5213 u38 38) u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2514 113),(R Z5744 u96 96),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3052,Z7010,Z3052,Z3052⟩⟩,⟨⟨Z962,(R Z4426 u96 96),Z962,Z962⟩,⟨(R Z1787 u39 39),(R Z5372 u96 96),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2654,(R Z5986 u92 92),Z2654,Z2654⟩,⟨Z3321,(R Z7334 u24 24),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3393,(R (R Z7501 u24 24) u92 92),(R u1 Z16 1)⟩,⟨Z1004,(R (R Z4479 u38 38) u102 102),Z1004,Z1004⟩,⟨Z1831,Z5409,Z1831,Z1831⟩,⟨Z2678,(R (R Z6076 u44 44) u108 108),Z2678,Z2678⟩⟩,⟨⟨Z164,Z3632,(R Z7706 u92 92),Z164⟩,⟨Z1167,Z4662,Z1167,Z1167⟩,⟨(R u109 Z2128 109),Z5529,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2835,(R Z6488 u24 24),Z2835,Z2835⟩⟩,⟨⟨(R u65 Z447 65),Z3852,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1368,(R (R Z4838 u72 72) u96 96),Z1368,Z1368⟩,⟨(R u109 Z2358 109),Z5670,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z2992,Z6809,Z2992,Z2992⟩⟩,⟨⟨(R u80 Z755 80),Z4248,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1507 29),(R (R Z5278 u38 38) u102 102),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2551 113),Z5782,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7119 u92 92),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3455,(R (R Z7550 u44 44) u108 108),(R u65 Z34 65)⟩,⟨Z1034,(R Z4514 u96 96),Z1034,Z1034⟩,⟨(R Z1866 u108 108),Z5438,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2736,(R (R Z6208 u44 44) u108 108),Z2736,Z2736⟩⟩,⟨⟨(R u1 Z207 1),Z3670,(R (R Z7750 u44 44) u108 108),(R u1 Z207 1)⟩,⟨Z1192,Z4718,Z1192,Z1192⟩,⟨(R Z2188 u108 108),Z5577,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u128 Z2875 128),Z6548,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨Z505,Z3881,Z505,Z505⟩,⟨Z1405,(R Z4864 u72 72),Z1405,Z1405⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5700,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3018,(R (R Z6856 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨Z894,Z4299,Z894,Z894⟩,⟨(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R Z5318 u38 38) u102 102),(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R (R Z1628 u24 24) u31 31) u64 64)⟩,⟨(R u49 Z2588 49),(R (R Z5809 u38 38) u102 102),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨(R (R Z3233 u31 31) u64 64),(R (R Z7156 u44 44) u108 108),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3505,(R (R Z7615 u44 44) u108 108),(R u65 Z66 65)⟩,⟨(R u93 Z1083 93),(R Z4550 u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2013 103),Z5466,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2782,(R (R Z6374 u44 44) u108 108),Z2782,Z2782⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3741,Z7804,(R (R Z296 u72 72) u102 102)⟩,⟨Z1254,(R Z4786 u72 72),Z1254,Z1254⟩,⟨(R Z2239 u108 108),(R Z5604 u96 96),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u113 Z2927 113),Z6608,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4006 u72 72) u96 96),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1428,(R Z4896 u72 72),Z1428,Z1428⟩,⟨(R u49 Z2495 49),(R (R (R Z5722 u38 38) u96 96) u102 102),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3038,(R (R Z6971 u24 24) u92 92),Z3038,Z3038⟩⟩,⟨⟨Z931,Z4358,Z931,Z931⟩,⟨Z1736,(R Z5352 u96 96),Z1736,Z1736⟩,⟨Z2633,Z5866,Z2633,Z2633⟩,⟨(R u128 Z3302 128),Z7269,(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3575,(R Z7663 u24 24),(R u1 Z103 1)⟩,⟨Z1132,(R (R Z4603 u38 38) u102 102),Z1132,Z1132⟩,⟨Z2048,Z5493,Z2048,Z2048⟩,⟨(R Z2812 u39 39),Z6436,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u103 Z344 103),Z3795,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1327,(R Z4816 u72 72),Z1327,Z1327⟩,⟨(R u109 Z2320 109),Z5633,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2964,Z6668,Z2964,Z2964⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4042 u72 72),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1491 93),(R Z5236 u96 96),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2518 113),(R Z5748 u96 96),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3067,(R (R Z7020 u44 44) u108 108),Z3067,Z3067⟩⟩,⟨⟨Z971,(R (R Z4435 u38 38) u102 102),Z971,Z971⟩,⟨(R u103 Z1796 103),Z5378,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2662,Z5998,Z2662,Z2662⟩,⟨Z3326,(R Z7344 u92 92),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3412,(R Z7509 u24 24),(R u65 Z21 65)⟩,⟨(R Z1011 u24 24),Z4493,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R Z1843 u44 44),Z5414,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u49 Z2682 49),Z6096,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u76 Z175 76),Z3639,(R (R (R Z7712 u44 44) u92 92) u108 108),(R u76 Z175 76)⟩,⟨(R (R Z1173 u24 24) u31 31),Z4682,(R (R Z1173 u24 24) u31 31),(R (R Z1173 u24 24) u31 31)⟩,⟨(R Z2157 u44 44),(R Z5537 u96 96),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2846,(R (R (R Z6506 u44 44) u92 92) u108 108),Z2846,Z2846⟩⟩,⟨⟨(R u14 Z465 14),Z3860,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1375,(R Z4845 u72 72),Z1375,Z1375⟩,⟨(R u45 Z2383 45),(R (R Z5675 u38 38) u102 102),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z2996,(R Z6821 u24 24),Z2996,Z2996⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4262,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1531 93),(R (R Z5282 u38 38) u102 102),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2555 113),(R (R Z5797 u38 38) u102 102),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3175,(R (R Z7130 u44 44) u108 108),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3462,(R Z7572 u24 24),(R u1 Z38 1)⟩,⟨(R Z1039 u92 92),(R (R (R Z4519 u38 38) u96 96) u102 102),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R Z1870 u108 108),Z5444,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2755 u38 38),(R Z6248 u24 24),(R Z2755 u38 38),(R Z2755 u38 38)⟩⟩,⟨⟨(R u65 Z232 65),Z3707,Z7771,(R u65 Z232 65)⟩,⟨Z1197,Z4730,Z1197,Z1197⟩,⟨Z2209,Z5584,Z2209,Z2209⟩,⟨(R u128 Z2880 128),Z6564,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z528,Z3885,Z528,Z528⟩,⟨(R Z1409 u92 92),(R (R (R Z4870 u38 38) u72 72) u102 102),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R (R Z2456 u44 44) u64 64),Z5705,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3023,(R (R Z6863 u44 44) u108 108),Z3023,Z3023⟩⟩,⟨⟨Z907,Z4306,Z907,Z907⟩,⟨Z1659,Z5330,Z1659,Z1659⟩,⟨(R u113 Z2602 113),(R (R Z5813 u38 38) u102 102),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨(R u128 Z3242 128),(R Z7228 u24 24),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3524,(R (R (R (R Z7636 u24 24) u44 44) u92 92) u108 108),(R u65 Z70 65)⟩,⟨Z1102,(R (R Z4556 u38 38) u102 102),Z1102,Z1102⟩,⟨(R u103 Z2020 103),Z5472,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R Z2786 u102 102),Z6392,(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨Z302,Z3760,(R (R Z7820 u44 44) u108 108),Z302⟩,⟨(R u93 Z1286 93),(R (R (R Z4790 u38 38) u72 72) u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2298 45),Z5612,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u113 Z2939 113),Z6624,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z546 76),(R (R (R Z4014 u38 38) u72 72) u102 102),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R Z1438 u12 12),(R Z4902 u72 72),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u113 Z2506 113),(R Z5734 u96 96),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3044,(R Z6977 u24 24),Z3044,Z3044⟩⟩,⟨⟨Z936,(R Z4378 u96 96),Z936,Z936⟩,⟨Z1754,Z5360,Z1754,Z1754⟩,⟨Z2646,Z5958,Z2646,Z2646⟩,⟨(R u128 (R Z3313 u96 96) 128),(R (R Z7275 u44 44) u108 108),(R u128 (R Z3313 u96 96) 128),(R u128 (R Z3313 u96 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3589,(R (R (R Z7668 u24 24) u44 44) u108 108),(R u65 Z117 65)⟩,⟨Z1138,(R (R Z4608 u38 38) u102 102),Z1138,Z1138⟩,⟨(R u103 Z2061 103),Z5501,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u103 Z2819 103),(R (R Z6451 u24 24) u92 92),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z354,Z3810,Z354,Z354⟩,⟨Z1342,(R Z4823 u72 72),Z1342,Z1342⟩,⟨(R u109 Z2324 109),Z5648,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2978,(R Z6719 u24 24),Z2978,Z2978⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4202,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1495 93),Z5244,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2523 49),(R (R Z5756 u38 38) u102 102),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R (R Z3077 u44 44) u64 64),Z7086,(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨Z984,Z4450,Z984,Z984⟩,⟨(R u103 Z1808 103),(R (R Z5384 u38 38) u102 102),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2666,(R (R Z6004 u44 44) u108 108),Z2666,Z2666⟩,⟨Z3333,(R (R Z7363 u44 44) u108 108),Z3333,Z3333⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3352,(R (R Z7370 u44 44) u108 108),(R u1 Z5 1)⟩,⟨Z991,Z4466,Z991,Z991⟩,⟨Z1819,(R (R Z5389 u38 38) u102 102),Z1819,Z1819⟩,⟨Z2671,Z6024,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z129 65),Z3614,(R Z7674 u24 24),(R u65 Z129 65)⟩,⟨Z1144,(R (R Z4615 u38 38) u102 102),Z1144,Z1144⟩,⟨Z2083,(R (R Z5512 u38 38) u102 102),Z2083,Z2083⟩,⟨(R u103 Z2827 103),(R (R (R Z6466 u24 24) u44 44) u108 108),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3820,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R Z1355 u92 92),(R Z4828 u72 72),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2330 45),(R Z5659 u96 96),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2985,(R Z6737 u92 92),Z2985,Z2985⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z4220 u38 38) u102 102),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1500,Z5256,Z1500,Z1500⟩,⟨(R u49 Z2528 49),Z5769,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u128 Z3089 128),(R (R Z7107 u24 24) u92 92),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3424,(R (R Z7539 u44 44) u108 108),(R u65 Z26 65)⟩,⟨Z1019,Z4504,Z1019,Z1019⟩,⟨Z1851,Z5426,Z1851,Z1851⟩,⟨(R u113 Z2708 113),Z6138,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z183,Z3649,(R Z7719 u92 92),Z183⟩,⟨Z1182,Z4698,Z1182,Z1182⟩,⟨Z2180,(R (R Z5553 u38 38) u102 102),Z2180,Z2180⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6528 u92 92),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R Z483 u12 12),Z3873,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1383 u31 31),(R (R Z4852 u72 72) u96 96),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u45 Z2398 45),Z5688,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3004,(R Z6826 u24 24),Z3004,Z3004⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4277 u38 38) u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1591 93),Z5301,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2575,(R (R Z5802 u38 38) u102 102),Z2575,Z2575⟩,⟨Z3183,(R (R Z7145 u44 44) u108 108),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3489,(R Z7585 u92 92),(R u1 Z43 1)⟩,⟨(R u29 Z1056 29),(R Z4534 u96 96),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u103 Z2004 103),(R (R (R Z5455 u38 38) u96 96) u102 102),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2764,Z6272,Z2764,Z2764⟩⟩,⟨⟨(R u14 Z255 14),Z3718,(R (R Z7780 u44 44) u108 108),(R u14 Z255 14)⟩,⟨Z1231,(R (R Z4773 u72 72) u96 96),Z1231,Z1231⟩,⟨Z2230,(R (R Z5589 u38 38) u102 102),Z2230,Z2230⟩,⟨Z2885,Z6584,Z2885,Z2885⟩⟩,⟨⟨(R Z533 u12 12),(R Z3986 u72 72),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1415,(R (R (R Z4875 u38 38) u72 72) u102 102),Z1415,Z1415⟩,⟨(R u128 Z2469 128),(R Z5714 u96 96),(R u128 Z2469 128),(R u128 Z2469 128)⟩,⟨Z3030,(R Z6889 u24 24),Z3030,Z3030⟩⟩,⟨⟨Z923,Z4322,Z923,Z923⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5341 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2613 113),Z5844,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨(R u128 Z3291 128),(R Z7240 u92 92),(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3538,(R (R Z7641 u24 24) u92 92),(R u1 Z90 1)⟩,⟨(R Z1118 u24 24),(R (R Z4595 u38 38) u102 102),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u103 Z2025 103),(R (R Z5478 u38 38) u102 102),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2794,Z6416,Z2794,Z2794⟩⟩,⟨⟨(R Z323 u39 39),Z3765,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1304,(R Z4800 u72 72),Z1304,Z1304⟩,⟨(R u109 Z2313 109),(R (R Z5618 u38 38) u102 102),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2952,(R (R Z6638 u44 44) u108 108),Z2952,Z2952⟩⟩,⟨⟨Z554,(R Z4023 u72 72),Z554,Z554⟩,⟨(R u93 Z1484 93),Z5204,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2511 113),(R Z5739 u96 96),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3049,(R (R Z6994 u44 44) u108 108),Z3049,Z3049⟩⟩,⟨⟨Z957,Z4414,Z957,Z957⟩,⟨Z1762,(R Z5368 u96 96),Z1762,Z1762⟩,⟨Z2651,Z5978,Z2651,Z2651⟩,⟨Z3318,Z7324,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3385,(R (R Z7380 u44 44) u108 108),(R u1 Z9 1)⟩,⟨Z998,Z4474,Z998,Z998⟩,⟨Z1825,Z5401,Z1825,Z1825⟩,⟨Z2675,Z6070,Z2675,Z2675⟩⟩,⟨⟨Z148,Z3618,(R (R (R Z7690 u44 44) u92 92) u108 108),Z148⟩,⟨Z1148,(R (R Z4620 u38 38) u102 102),Z1148,Z1148⟩,⟨(R u109 Z2116 109),(R (R Z5523 u38 38) u102 102),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2831,(R Z6476 u24 24),Z2831,Z2831⟩⟩,⟨⟨(R u1 Z414 1),Z3826,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1359 u92 92),(R Z4835 u72 72),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5667,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z2989,(R Z6794 u24 24),Z2989,Z2989⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u31 31),Z4241,(R (R (R Z747 u13 13) u16 16) u31 31),(R (R (R Z747 u13 13) u16 16) u31 31)⟩,⟨(R u29 Z1504 29),(R (R Z5268 u38 38) u102 102),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2532 49),Z5774,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R (R Z7111 u24 24) u44 44) u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3451,(R (R Z7547 u44 44) u108 108),(R u65 Z30 65)⟩,⟨Z1027,Z4510,Z1027,Z1027⟩,⟨Z1860,Z5433,Z1860,Z1860⟩,⟨(R u113 Z2720 113),Z6152,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3661,Z7743,(R u1 Z195 1)⟩,⟨Z1187,Z4709,Z1187,Z1187⟩,⟨(R Z2185 u108 108),(R (R Z5557 u38 38) u102 102),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2872,(R (R Z6542 u44 44) u108 108),Z2872,Z2872⟩⟩,⟨⟨(R u76 Z499 76),Z3878,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1402,(R (R Z4858 u72 72) u96 96),Z1402,Z1402⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5697,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3011,(R (R Z6841 u44 44) u108 108),Z3011,Z3011⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4295,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1595 93),Z5314,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2579 49),(R (R Z5806 u38 38) u102 102),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3209,(R (R Z7153 u44 44) u108 108),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3498,Z7606,(R u65 Z63 65)⟩,⟨(R u93 Z1076 93),(R Z4543 u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2010 103),(R Z5461 u96 96),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2775,Z6352,Z2775,Z2775⟩⟩,⟨⟨(R Z270 u38 38),Z3733,(R (R Z7800 u44 44) u108 108),(R Z270 u38 38)⟩,⟨(R (R Z1251 u72 72) u96 96),(R Z4781 u72 72),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨(R Z2236 u108 108),(R (R (R Z5599 u38 38) u96 96) u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u49 Z2908 49),(R (R Z6603 u44 44) u108 108),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z537 u12 12),(R Z3998 u72 72),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1422,(R Z4887 u72 72),Z1422,Z1422⟩,⟨(R u128 (R u80 Z2477 80) 128),(R (R (R Z5719 u38 38) u96 96) u102 102),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3034,(R (R Z6925 u44 44) u108 108),Z3034,Z3034⟩⟩,⟨⟨Z928,Z4346,Z928,Z928⟩,⟨Z1712,Z5347,Z1712,Z1712⟩,⟨(R u113 Z2617 113),Z5852,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨(R u128 Z3296 128),(R (R Z7265 u44 44) u108 108),(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3566,(R (R (R Z7660 u24 24) u44 44) u108 108),(R u1 Z100 1)⟩,⟨Z1124,(R (R Z4599 u38 38) u102 102),Z1124,Z1124⟩,⟨(R u103 Z2029 103),Z5490,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2808 u39 39),Z6426,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u103 Z341 103),Z3774,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1321,(R Z4810 u72 72),Z1321,Z1321⟩,⟨(R u109 Z2317 109),(R (R Z5622 u38 38) u102 102),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2959,Z6656,Z2959,Z2959⟩⟩,⟨⟨Z564,(R Z4032 u72 72),Z564,Z564⟩,⟨(R u93 Z1488 93),Z5217,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2515 113),(R Z5745 u96 96),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3054,Z7014,Z3054,Z3054⟩⟩,⟨⟨Z967,(R Z4427 u96 96),Z967,Z967⟩,⟨(R Z1788 u39 39),(R (R Z5373 u38 38) u102 102),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2659,(R Z5988 u92 92),Z2659,Z2659⟩,⟨Z3323,(R Z7335 u24 24),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3395,(R (R (R Z7505 u24 24) u44 44) u108 108),(R u1 Z18 1)⟩,⟨Z1005,Z4490,Z1005,Z1005⟩,⟨Z1834,Z5411,Z1834,Z1834⟩,⟨Z2679,Z6080,Z2679,Z2679⟩⟩,⟨⟨(R Z165 u12 12),Z3633,(R Z7707 u92 92),(R Z165 u12 12)⟩,⟨(R (R Z1169 u24 24) u31 31),Z4666,(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,⟨Z2133,Z5531,Z2133,Z2133⟩,⟨Z2840,(R Z6496 u92 92),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z452 65),Z3854,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1369,(R (R (R Z4840 u38 38) u72 72) u102 102),Z1369,Z1369⟩,⟨(R u109 Z2361 109),Z5671,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z2993,Z6810,Z2993,Z2993⟩⟩,⟨⟨(R u80 Z756 80),Z4252,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z5279 u38 38) u102 102),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2552 113),Z5784,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7120 u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨Z35,Z3456,(R (R Z7567 u24 24) u92 92),Z35⟩,⟨(R Z1036 u92 92),(R Z4515 u96 96),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1867,Z5441,Z1867,Z1867⟩,⟨Z2745,Z6224,Z2745,Z2745⟩⟩,⟨⟨(R u65 Z221 65),Z3689,(R (R Z7751 u44 44) u108 108),(R u65 Z221 65)⟩,⟨Z1193,Z4722,Z1193,Z1193⟩,⟨Z2189,Z5578,Z2189,Z2189⟩,⟨Z2876,Z6552,Z2876,Z2876⟩⟩,⟨⟨(R Z510 u78 78),Z3882,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1406,(R Z4866 u72 72),Z1406,Z1406⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5701,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3019,Z6857,Z3019,Z3019⟩⟩,⟨⟨Z898,Z4300,Z898,Z898⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z5322,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨(R u49 Z2589 49),(R (R Z5810 u38 38) u102 102),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨(R (R Z3234 u31 31) u64 64),(R (R Z7208 u44 44) u108 108),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3506,(R (R Z7633 u24 24) u92 92),(R u65 Z67 65)⟩,⟨(R u93 Z1088 93),(R Z4551 u96 96),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u103 Z2015 103),Z5468,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2783 u102 102),(R (R Z6376 u44 44) u108 108),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z3756,Z7813,(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨(R u29 Z1255 29),(R Z4787 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2240 u108 108),(R Z5605 u96 96),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u113 Z2928 113),Z6612,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z543 76),(R Z4009 u72 72),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1431,(R Z4897 u72 72),Z1431,Z1431⟩,⟨(R u49 Z2496 49),(R (R (R Z5723 u38 38) u96 96) u102 102),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3041,(R Z6974 u24 24),Z3041,Z3041⟩⟩,⟨⟨Z932,Z4362,Z932,Z932⟩,⟨(R Z1737 u38 38),(R (R Z5354 u38 38) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2638,Z5868,Z2638,Z2638⟩,⟨(R u128 Z3304 128),(R (R Z7272 u44 44) u108 108),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3581,(R Z7664 u24 24),(R u1 Z104 1)⟩,⟨Z1133,(R (R Z4604 u38 38) u102 102),Z1133,Z1133⟩,⟨Z2049,Z5494,Z2049,Z2049⟩,⟨(R Z2813 u39 39),Z6440,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u103 Z345 103),Z3797,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1328,(R (R (R Z4817 u38 38) u72 72) u102 102),Z1328,Z1328⟩,⟨(R u109 Z2321 109),Z5644,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2965,Z6680,Z2965,Z2965⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4043 u72 72),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1492 93),Z5237,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2519 113),(R Z5750 u96 96),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R (R Z3073 u44 44) u64 64),Z7059,(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨Z979,Z4442,Z979,Z979⟩,⟨(R u103 Z1797 103),Z5379,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2663,Z6000,Z2663,Z2663⟩,⟨Z3327,(R (R (R Z7346 u44 44) u92 92) u108 108),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3413,(R Z7514 u92 92),(R u65 Z22 65)⟩,⟨(R Z1014 u24 24),Z4494,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1845,Z5415,Z1845,Z1845⟩,⟨(R u49 Z2687 49),(R Z6122 u24 24),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u76 Z176 76),Z3641,(R (R (R Z7714 u44 44) u92 92) u108 108),(R u76 Z176 76)⟩,⟨Z1175,Z4686,Z1175,Z1175⟩,⟨(R Z2159 u44 44),(R (R Z5542 u38 38) u102 102),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2852,(R (R (R Z6508 u44 44) u92 92) u108 108),Z2852,Z2852⟩⟩,⟨⟨(R u14 Z466 14),Z3861,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1376,(R Z4846 u72 72),Z1376,Z1376⟩,⟨(R u45 Z2385 45),(R (R Z5676 u38 38) u102 102),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z2997,(R (R (R Z6822 u24 24) u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),Z4266,(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96)⟩,⟨(R u93 Z1533 93),(R (R Z5283 u38 38) u102 102),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2556 113),(R (R Z5798 u38 38) u102 102),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3176,(R (R Z7138 u44 44) u108 108),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3463,(R Z7575 u24 24),(R u1 Z39 1)⟩,⟨(R Z1040 u92 92),(R (R (R Z4520 u38 38) u96 96) u102 102),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R (R Z1894 u38 38) u39 39),(R (R Z5445 u38 38) u102 102),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨Z2756,Z6256,Z2756,Z2756⟩⟩,⟨⟨(R u65 Z233 65),Z3708,(R (R Z7776 u44 44) u108 108),(R u65 Z233 65)⟩,⟨Z1198,Z4731,Z1198,Z1198⟩,⟨(R Z2210 u44 44),Z5585,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u128 Z2881 128),(R (R Z6574 u44 44) u108 108),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨Z529,Z3886,Z529,Z529⟩,⟨(R Z1410 u92 92),(R (R (R Z4871 u38 38) u72 72) u102 102),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z5708 u38 38) u96 96) u102 102),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3024,(R (R Z6864 u44 44) u108 108),Z3024,Z3024⟩⟩,⟨⟨Z908,Z4307,Z908,Z908⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5331 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2603 113),(R (R Z5814 u38 38) u102 102),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨(R u128 Z3243 128),(R (R (R Z7231 u24 24) u44 44) u108 108),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3525,(R (R Z7637 u24 24) u92 92),(R u65 Z71 65)⟩,⟨Z1105,Z4568,Z1105,Z1105⟩,⟨(R u103 Z2021 103),(R (R Z5474 u38 38) u102 102),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2787,(R Z6404 u24 24),Z2787,Z2787⟩⟩,⟨⟨Z305,Z3761,(R (R Z7821 u44 44) u108 108),Z305⟩,⟨(R u93 Z1287 93),(R Z4794 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2300 45),Z5613,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2942,(R (R Z6630 u44 44) u108 108),Z2942,Z2942⟩⟩,⟨⟨(R u76 Z547 76),(R (R (R Z4015 u38 38) u72 72) u102 102),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1470 29),(R Z4903 u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2507 113),(R Z5735 u96 96),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3045,(R Z6978 u24 24),Z3045,Z3045⟩⟩,⟨⟨Z941,(R (R Z4386 u38 38) u102 102),Z941,Z941⟩,⟨Z1758,Z5361,Z1758,Z1758⟩,⟨Z2647,Z5960,Z2647,Z2647⟩,⟨(R u128 (R Z3314 u96 96) 128),Z7311,(R u128 (R Z3314 u96 96) 128),(R u128 (R Z3314 u96 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3591,(R (R (R Z7669 u24 24) u44 44) u108 108),(R u65 Z118 65)⟩,⟨Z1139,(R (R Z4610 u38 38) u102 102),Z1139,Z1139⟩,⟨(R u103 Z2062 103),Z5502,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2820,(R (R Z6452 u24 24) u92 92),Z2820,Z2820⟩⟩,⟨⟨Z357,Z3811,Z357,Z357⟩,⟨Z1350,(R Z4824 u72 72),Z1350,Z1350⟩,⟨(R u109 Z2325 109),(R Z5653 u96 96),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2979,(R Z6720 u92 92),Z2979,Z2979⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4206,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1496 93),Z5245,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2524 49),(R (R Z5757 u38 38) u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R (R Z3078 u44 44) u64 64),(R (R Z7088 u44 44) u108 108),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨Z985,Z4452,Z985,Z985⟩,⟨(R u103 Z1809 103),(R (R Z5385 u38 38) u102 102),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2667,Z6006,Z2667,Z2667⟩,⟨Z3335,Z7364,Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3357,(R (R Z7377 u44 44) u108 108),(R u1 Z6 1)⟩,⟨Z992,Z4467,Z992,Z992⟩,⟨Z1821,Z5398,Z1821,Z1821⟩,⟨Z2672,Z6030,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z130 65),Z3615,(R Z7678 u24 24),(R u65 Z130 65)⟩,⟨Z1145,(R (R Z4616 u38 38) u102 102),Z1145,Z1145⟩,⟨(R u45 Z2084 45),Z5516,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2828,(R (R (R Z6468 u24 24) u44 44) u108 108),Z2828,Z2828⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3823,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R Z1356 u92 92),(R (R (R Z4829 u38 38) u72 72) u102 102),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2332 45),(R Z5660 u96 96),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2986,Z6746,Z2986,Z2986⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4230,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1501 29),(R (R (R Z5259 u38 38) u96 96) u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2529 49),Z5770,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R (R Z3102 u92 92) u108 108),(R Z7108 u24 24),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3427,Z7540,(R u65 Z27 65)⟩,⟨Z1021,Z4506,Z1021,Z1021⟩,⟨Z1854,Z5429,Z1854,Z1854⟩,⟨(R u113 Z2713 113),(R (R Z6144 u44 44) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u76 Z187 76),Z3651,(R Z7723 u92 92),(R u76 Z187 76)⟩,⟨Z1183,Z4700,Z1183,Z1183⟩,⟨Z2182,(R (R Z5554 u38 38) u102 102),Z2182,Z2182⟩,⟨Z2867,Z6536,Z2867,Z2867⟩⟩,⟨⟨(R u76 Z488 76),Z3874,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R Z1385 u31 31),(R (R Z4854 u72 72) u96 96),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u109 Z2409 109),Z5691,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3005,(R Z6831 u92 92),Z3005,Z3005⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4278 u38 38) u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1592 93),Z5305,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2576 49),(R (R Z5803 u38 38) u102 102),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R u128 Z3195 128),Z7146,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3491,(R (R Z7590 u44 44) u108 108),(R u1 Z44 1)⟩,⟨(R u29 Z1057 29),(R Z4538 u96 96),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 Z2007 103),(R Z5457 u96 96),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2769,Z6284,Z2769,Z2769⟩⟩,⟨⟨(R u14 Z258 14),Z3719,(R (R Z7797 u44 44) u108 108),(R u14 Z258 14)⟩,⟨Z1234,(R Z4774 u72 72),Z1234,Z1234⟩,⟨Z2231,Z5593,Z2231,Z2231⟩,⟨(R u128 Z2886 128),Z6588,(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨(R Z534 u12 12),(R Z3988 u72 72),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1417,(R Z4884 u72 72),Z1417,Z1417⟩,⟨(R u80 Z2470 80),(R Z5715 u96 96),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3031,(R Z6890 u92 92),Z3031,Z3031⟩⟩,⟨⟨Z924,(R Z4326 u96 96),Z924,Z924⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5342,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2614 113),Z5845,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨(R u128 Z3292 128),(R (R (R Z7241 u44 44) u92 92) u108 108),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3540,(R (R (R Z7645 u24 24) u44 44) u108 108),(R u1 Z91 1)⟩,⟨(R Z1119 u24 24),(R (R Z4596 u38 38) u102 102),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u103 Z2026 103),(R (R Z5479 u38 38) u102 102),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2796,Z6420,Z2796,Z2796⟩⟩,⟨⟨(R Z324 u39 39),Z3767,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1307,(R (R (R Z4804 u38 38) u72 72) u102 102),Z1307,Z1307⟩,⟨(R u109 Z2314 109),(R (R Z5619 u38 38) u102 102),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2953,(R (R Z6640 u44 44) u108 108),Z2953,Z2953⟩⟩,⟨⟨Z555,(R Z4027 u72 72),Z555,Z555⟩,⟨(R u93 Z1485 93),Z5205,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2512 113),(R Z5740 u96 96),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3050,(R (R Z7002 u44 44) u108 108),Z3050,Z3050⟩⟩,⟨⟨Z959,Z4415,Z959,Z959⟩,⟨(R Z1763 u102 102),(R Z5369 u96 96),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2652,Z5980,Z2652,Z2652⟩,⟨Z3319,(R (R Z7325 u44 44) u108 108),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3390,(R Z7489 u24 24),(R u1 Z10 1)⟩,⟨Z999,Z4476,Z999,Z999⟩,⟨Z1828,Z5403,Z1828,Z1828⟩,⟨Z2676,Z6072,Z2676,Z2676⟩⟩,⟨⟨Z160,Z3619,(R (R (R Z7698 u44 44) u92 92) u108 108),Z160⟩,⟨Z1160,Z4656,Z1160,Z1160⟩,⟨(R u109 Z2121 109),Z5526,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2832 103),(R Z6480 u24 24),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u65 Z441 65),Z3829,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1360,(R Z4836 u72 72),Z1360,Z1360⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5668,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z2990,(R (R Z6799 u44 44) u108 108),Z2990,Z2990⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u31 31),Z4242,(R (R (R Z748 u13 13) u16 16) u31 31),(R (R (R Z748 u13 13) u16 16) u31 31)⟩,⟨(R u29 Z1505 29),Z5273,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2549 113),Z5780,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7112 u24 24),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3452,(R (R Z7548 u44 44) u108 108),(R u65 Z31 65)⟩,⟨Z1028,Z4511,Z1028,Z1028⟩,⟨Z1863,(R (R Z5434 u38 38) u102 102),Z1863,Z1863⟩,⟨Z2731,Z6180,Z2731,Z2731⟩⟩,⟨⟨(R u1 Z200 1),Z3665,(R (R Z7748 u44 44) u108 108),(R u1 Z200 1)⟩,⟨Z1190,Z4710,Z1190,Z1190⟩,⟨(R Z2186 u108 108),(R (R Z5558 u38 38) u102 102),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2873,(R (R Z6543 u44 44) u108 108),Z2873,Z2873⟩⟩,⟨⟨(R u76 Z500 76),Z3879,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1403,(R (R (R Z4859 u38 38) u72 72) u102 102),Z1403,Z1403⟩,⟨(R u109 Z2420 109),Z5698,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3012,Z6843,Z3012,Z3012⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4297,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1604 u96 96),Z5315,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u49 Z2586 49),(R (R Z5807 u38 38) u102 102),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3211,(R (R Z7154 u44 44) u108 108),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3500,(R (R Z7612 u44 44) u108 108),(R u65 Z64 65)⟩,⟨(R u93 Z1077 93),(R Z4546 u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2011 103),(R Z5462 u96 96),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2778,(R Z6358 u92 92),Z2778,Z2778⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3735,(R (R Z7801 u44 44) u108 108),(R (R Z294 u72 72) u78 78)⟩,⟨(R (R Z1252 u72 72) u96 96),(R Z4782 u72 72),(R (R Z1252 u72 72) u96 96),(R (R Z1252 u72 72) u96 96)⟩,⟨(R Z2237 u108 108),(R Z5601 u96 96),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u49 Z2913 49),(R (R Z6604 u44 44) u108 108),(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨(R u76 Z539 76),(R Z4002 u72 72),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1424,(R Z4888 u72 72),Z1424,Z1424⟩,⟨(R u128 (R u80 Z2481 80) 128),(R (R (R Z5720 u38 38) u96 96) u102 102),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨Z3035,(R (R Z6952 u44 44) u108 108),Z3035,Z3035⟩⟩,⟨⟨Z929,Z4350,Z929,Z929⟩,⟨(R Z1733 u38 38),Z5349,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2626,Z5855,Z2626,Z2626⟩,⟨(R u128 Z3298 128),Z7266,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3570,(R Z7661 u24 24),(R u1 Z101 1)⟩,⟨Z1127,(R (R Z4600 u38 38) u102 102),Z1127,Z1127⟩,⟨Z2030,Z5491,Z2030,Z2030⟩,⟨(R Z2810 u39 39),Z6428,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u103 Z342 103),Z3793,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1322,(R Z4811 u72 72),Z1322,Z1322⟩,⟨(R u109 Z2318 109),(R (R Z5623 u38 38) u102 102),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2961,Z6660,Z2961,Z2961⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4034 u72 72),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1489 93),Z5219,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2516 113),(R Z5746 u96 96),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3056,(R (R Z7016 u44 44) u108 108),Z3056,Z3056⟩⟩,⟨⟨Z968,Z4430,Z968,Z968⟩,⟨Z1789,Z5375,Z1789,Z1789⟩,⟨Z2660,Z5992,Z2660,Z2660⟩,⟨Z3324,(R (R (R Z7336 u24 24) u44 44) u108 108),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3397,(R Z7506 u24 24),(R u65 Z19 65)⟩,⟨Z1009,Z4491,Z1009,Z1009⟩,⟨Z1837,Z5412,Z1837,Z1837⟩,⟨Z2680,Z6084,Z2680,Z2680⟩⟩,⟨⟨(R Z166 u12 12),Z3635,(R Z7708 u92 92),(R Z166 u12 12)⟩,⟨(R (R Z1170 u24 24) u31 31),Z4679,(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,⟨Z2136,(R (R (R Z5533 u38 38) u96 96) u102 102),Z2136,Z2136⟩,⟨Z2841,(R Z6500 u92 92),Z2841,Z2841⟩⟩,⟨⟨Z455,Z3857,Z455,Z455⟩,⟨Z1370,(R Z4842 u72 72),Z1370,Z1370⟩,⟨(R (R Z2381 u78 78) u102 102),(R (R Z5673 u38 38) u102 102),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨Z2994,(R (R Z6811 u44 44) u108 108),Z2994,Z2994⟩⟩,⟨⟨(R u80 Z758 80),Z4254,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1509 29),(R (R Z5280 u38 38) u102 102),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2553 113),Z5788,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7121 u44 44) u92 92) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3458,(R Z7570 u24 24),(R u1 Z36 1)⟩,⟨(R Z1037 u92 92),(R (R (R Z4517 u38 38) u96 96) u102 102),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R Z1868 u108 108),Z5442,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2747,Z6228,Z2747,Z2747⟩⟩,⟨⟨(R u65 Z226 65),Z3690,(R (R Z7752 u44 44) u108 108),(R u65 Z226 65)⟩,⟨Z1195,Z4726,Z1195,Z1195⟩,⟨Z2205,Z5579,Z2205,Z2205⟩,⟨(R u128 Z2877 128),Z6556,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z512,Z3883,Z512,Z512⟩,⟨(R Z1407 u92 92),(R Z4867 u72 72),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2424 109),Z5702,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3020,Z6858,Z3020,Z3020⟩⟩,⟨⟨Z904,Z4302,Z904,Z904⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),Z5324,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u49 Z2590 49),(R (R Z5811 u38 38) u102 102),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨(R (R Z3235 u31 31) u64 64),(R (R Z7220 u44 44) u108 108),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3512,(R (R Z7634 u24 24) u92 92),(R u65 Z68 65)⟩,⟨Z1091,(R (R Z4553 u38 38) u102 102),Z1091,Z1091⟩,⟨(R u103 Z2016 103),Z5469,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2784 u102 102),Z6378,(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),Z3758,(R (R Z7818 u44 44) u108 108),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨Z1278,(R (R Z4788 u72 72) u96 96),Z1278,Z1278⟩,⟨Z2241,(R Z5606 u96 96),Z2241,Z2241⟩,⟨(R u113 Z2933 113),Z6616,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z544 76),(R Z4010 u72 72),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R Z1434 u12 12),(R Z4899 u72 72),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u49 Z2498 49),(R (R (R Z5724 u38 38) u96 96) u102 102),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3042,(R (R (R Z6975 u24 24) u44 44) u108 108),Z3042,Z3042⟩⟩,⟨⟨Z933,Z4366,Z933,Z933⟩,⟨Z1752,Z5358,Z1752,Z1752⟩,⟨Z2639,Z5954,Z2639,Z2639⟩,⟨(R u128 Z3307 128),(R (R Z7273 u44 44) u108 108),(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3582,(R Z7665 u24 24),(R u65 Z115 65)⟩,⟨Z1134,(R (R Z4606 u38 38) u102 102),Z1134,Z1134⟩,⟨Z2050,Z5499,Z2050,Z2050⟩,⟨(R u103 Z2816 103),Z6444,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u103 Z346 103),Z3799,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1330,(R Z4819 u72 72),Z1330,Z1330⟩,⟨(R u109 Z2322 109),Z5645,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2975,Z6696,Z2975,Z2975⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z4046 u72 72),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u93 Z1493 93),(R (R Z5238 u38 38) u102 102),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2521 113),(R Z5752 u96 96),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3074 u64 64),Z7060,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z980,Z4446,Z980,Z980⟩,⟨(R u103 Z1798 103),Z5381,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2664,(R (R Z6002 u44 44) u108 108),Z2664,Z2664⟩,⟨Z3328,(R (R Z7355 u44 44) u108 108),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3417,(R (R (R Z7515 u44 44) u92 92) u108 108),(R u65 Z23 65)⟩,⟨(R Z1015 u24 24),Z4499,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1847,Z5416,Z1847,Z1847⟩,⟨(R u49 Z2688 49),(R Z6124 u24 24),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z177,Z3642,(R (R (R Z7715 u44 44) u92 92) u108 108),Z177⟩,⟨Z1179,Z4687,Z1179,Z1179⟩,⟨Z2170,Z5546,Z2170,Z2170⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z6510 u92 92),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u14 Z476 14),Z3864,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1380,(R Z4847 u72 72),Z1380,Z1380⟩,⟨(R u45 Z2386 45),(R (R Z5677 u38 38) u102 102),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z2998,(R Z6823 u24 24),Z2998,Z2998⟩⟩,⟨⟨Z830,(R Z4270 u96 96),Z830,Z830⟩,⟨(R u93 Z1535 93),(R (R Z5284 u38 38) u102 102),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2557 113),(R (R Z5799 u38 38) u102 102),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R Z3180 u64 64),Z7139,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3465,(R Z7576 u24 24),(R u1 Z40 1)⟩,⟨(R Z1041 u92 92),(R Z4527 u96 96),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5447,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2757 u38 38),Z6260,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z244,Z3710,(R (R Z7777 u44 44) u108 108),Z244⟩,⟨Z1199,Z4732,Z1199,Z1199⟩,⟨(R Z2211 u44 44),Z5586,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2882,(R (R Z6575 u44 44) u108 108),Z2882,Z2882⟩⟩,⟨⟨Z530,(R (R Z3938 u38 38) u102 102),Z530,Z530⟩,⟨(R Z1411 u92 92),(R (R (R Z4872 u38 38) u72 72) u102 102),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5710 u96 96),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3026,(R (R Z6866 u44 44) u108 108),Z3026,Z3026⟩⟩,⟨⟨Z920,Z4310,Z920,Z920⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5335,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2604 113),(R (R Z5815 u38 38) u102 102),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨(R u128 Z3244 128),(R Z7232 u24 24),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨Z87,Z3528,(R (R Z7638 u24 24) u92 92),Z87⟩,⟨Z1114,Z4573,Z1114,Z1114⟩,⟨(R u103 Z2022 103),(R (R Z5475 u38 38) u102 102),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2789,(R Z6406 u92 92),Z2789,Z2789⟩⟩,⟨⟨Z308,Z3762,(R (R Z7823 u44 44) u108 108),Z308⟩,⟨(R u93 Z1292 93),(R Z4796 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2302 45),Z5614,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2946,(R (R Z6632 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨(R u76 Z548 76),(R (R (R Z4016 u38 38) u72 72) u102 102),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1472 29),Z5196,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2508 113),(R Z5736 u96 96),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3046,(R Z6979 u24 24),Z3046,Z3046⟩⟩,⟨⟨Z953,(R (R Z4388 u38 38) u102 102),Z953,Z953⟩,⟨(R Z1759 u102 102),Z5362,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2648,Z5968,Z2648,Z2648⟩,⟨(R u128 (R Z3315 u96 96) 128),(R (R Z7313 u44 44) u108 108),(R u128 (R Z3315 u96 96) 128),(R u128 (R Z3315 u96 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3595,(R (R (R Z7670 u24 24) u44 44) u108 108),(R u65 Z126 65)⟩,⟨Z1140,(R (R Z4611 u38 38) u102 102),Z1140,Z1140⟩,⟨(R u103 Z2064 103),Z5504,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u103 Z2821 103),(R Z6456 u24 24),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z360,Z3813,Z360,Z360⟩,⟨Z1351,(R Z4825 u72 72),Z1351,Z1351⟩,⟨(R u109 Z2326 109),(R (R (R Z5654 u38 38) u96 96) u102 102),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2982,(R (R Z6724 u44 44) u108 108),Z2982,Z2982⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z4210 u96 96),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1497 93),(R Z5247 u96 96),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2525 49),(R (R Z5758 u38 38) u102 102),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u128 Z3079 128),(R Z7095 u24 24),(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨Z986,Z4458,Z986,Z986⟩,⟨(R u103 Z1810 103),(R (R Z5386 u38 38) u102 102),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2668,Z6008,Z2668,Z2668⟩,⟨Z3337,Z7365,Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3359,(R (R Z7378 u44 44) u108 108),(R u1 Z7 1)⟩,⟨Z993,(R Z4470 u96 96),Z993,Z993⟩,⟨Z1822,Z5399,Z1822,Z1822⟩,⟨Z2673,(R Z6056 u24 24),Z2673,Z2673⟩⟩,⟨⟨Z141,Z3616,(R Z7679 u24 24),Z141⟩,⟨Z1146,(R (R Z4618 u38 38) u102 102),Z1146,Z1146⟩,⟨(R u109 Z2110 109),Z5519,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u103 Z2829 103),(R Z6470 u24 24),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3824,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R Z1357 u92 92),(R Z4831 u72 72),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z5661 u96 96),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z2987,Z6766,Z2987,Z2987⟩⟩,⟨⟨Z724,Z4232,Z724,Z724⟩,⟨(R u29 Z1502 29),(R Z5262 u96 96),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2530 49),Z5772,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3105,(R Z7109 u24 24),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3428,Z7542,(R u65 Z28 65)⟩,⟨Z1022,Z4507,Z1022,Z1022⟩,⟨Z1856,Z5430,Z1856,Z1856⟩,⟨(R u113 Z2714 113),Z6146,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3654,(R (R Z7734 u44 44) u108 108),(R Z190 u72 72)⟩,⟨Z1184,Z4702,Z1184,Z1184⟩,⟨(R Z2183 u108 108),(R (R Z5555 u38 38) u102 102),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u128 Z2868 128),Z6538,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u76 Z489 76),Z3875,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1400,(R (R Z4856 u72 72) u96 96),Z1400,Z1400⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5692,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3006,(R (R (R Z6832 u44 44) u92 92) u108 108),Z3006,Z3006⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4280 u38 38) u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1593 93),Z5310,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2577 49),(R (R Z5804 u38 38) u102 102),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R u128 Z3196 128),Z7150,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3495,(R (R Z7598 u44 44) u108 108),(R u1 Z45 1)⟩,⟨Z1065,(R Z4539 u96 96),Z1065,Z1065⟩,⟨(R u103 Z2008 103),(R Z5459 u96 96),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2771,Z6288,Z2771,Z2771⟩⟩,⟨⟨(R u14 Z261 14),Z3722,(R (R Z7798 u44 44) u108 108),(R u14 Z261 14)⟩,⟨Z1240,(R (R (R Z4775 u38 38) u72 72) u102 102),Z1240,Z1240⟩,⟨Z2232,Z5594,Z2232,Z2232⟩,⟨Z2889,Z6596,Z2889,Z2889⟩⟩,⟨⟨(R Z535 u12 12),(R Z3990 u72 72),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1418,(R Z4885 u72 72),Z1418,Z1418⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z5716 u96 96),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3032,Z6899,Z3032,Z3032⟩⟩,⟨⟨Z926,(R (R Z4333 u38 38) u102 102),Z926,Z926⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5343 u38 38) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2615 113),Z5846,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨(R u128 Z3293 128),(R (R Z7250 u44 44) u108 108),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3559,(R (R (R Z7653 u24 24) u44 44) u108 108),(R u1 Z92 1)⟩,⟨(R Z1121 u24 24),(R (R Z4597 u38 38) u102 102),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u103 Z2027 103),(R (R Z5480 u38 38) u102 102),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2802,(R (R Z6422 u44 44) u108 108),Z2802,Z2802⟩⟩,⟨⟨(R Z325 u39 39),Z3769,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1315,(R Z4806 u72 72),Z1315,Z1315⟩,⟨(R u109 Z2315 109),(R (R Z5620 u38 38) u102 102),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2957,(R (R Z6644 u44 44) u108 108),Z2957,Z2957⟩⟩,⟨⟨Z556,(R Z4028 u72 72),Z556,Z556⟩,⟨(R u93 Z1486 93),Z5207,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2513 113),(R Z5742 u96 96),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3051,(R (R Z7009 u44 44) u108 108),Z3051,Z3051⟩⟩,⟨⟨Z960,Z4422,Z960,Z960⟩,⟨Z1765,(R Z5371 u96 96),Z1765,Z1765⟩,⟨Z2653,(R Z5984 u24 24),Z2653,Z2653⟩,⟨Z3320,(R (R Z7332 u24 24) u92 92),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3392,(R (R Z7494 u44 44) u108 108),(R u1 Z11 1)⟩,⟨Z1003,(R (R Z4478 u38 38) u102 102),Z1003,Z1003⟩,⟨Z1830,Z5408,Z1830,Z1830⟩,⟨Z2677,(R (R Z6074 u44 44) u108 108),Z2677,Z2677⟩⟩,⟨⟨(R Z162 u12 12),Z3620,(R (R (R Z7705 u44 44) u92 92) u108 108),(R Z162 u12 12)⟩,⟨Z1161,Z4659,Z1161,Z1161⟩,⟨(R u109 Z2122 109),Z5528,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2833 103),(R Z6484 u24 24),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u65 Z446 65),Z3830,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1363,(R Z4837 u72 72),Z1363,Z1363⟩,⟨(R u109 Z2356 109),Z5669,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z2991,(R Z6806 u24 24),Z2991,Z2991⟩⟩,⟨⟨(R (R Z750 u13 13) u31 31),Z4246,(R (R Z750 u13 13) u31 31),(R (R Z750 u13 13) u31 31)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5275,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2550 113),Z5781,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7118 u92 92),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3454,(R (R Z7549 u44 44) u108 108),(R u65 Z32 65)⟩,⟨Z1031,Z4512,Z1031,Z1031⟩,⟨(R Z1865 u108 108),Z5436,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2734,(R Z6192 u92 92),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z206 1),Z3668,(R (R Z7749 u44 44) u108 108),(R u1 Z206 1)⟩,⟨Z1191,Z4712,Z1191,Z1191⟩,⟨Z2187,Z5567,Z2187,Z2187⟩,⟨(R u128 Z2874 128),(R (R Z6544 u44 44) u108 108),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u76 Z501 76),Z3880,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1404,(R Z4863 u72 72),Z1404,Z1404⟩,⟨(R u109 Z2421 109),Z5699,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3016,(R (R Z6849 u44 44) u108 108),Z3016,Z3016⟩⟩,⟨⟨Z883,Z4298,Z883,Z883⟩,⟨(R (R (R Z1627 u16 16) u24 24) u31 31),(R Z5316 u96 96),(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R (R Z1627 u16 16) u24 24) u31 31)⟩,⟨(R u49 Z2587 49),(R (R Z5808 u38 38) u102 102),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨(R Z3232 u64 64),(R (R Z7155 u44 44) u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3503,(R (R Z7613 u44 44) u108 108),(R u65 Z65 65)⟩,⟨(R u93 Z1082 93),(R Z4547 u96 96),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2012 103),(R (R Z5464 u38 38) u102 102),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R Z2781 u102 102),(R Z6360 u92 92),(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z3739,Z7803,(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R (R Z1253 u72 72) u96 96),(R Z4784 u72 72),(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,⟨(R Z2238 u108 108),(R Z5603 u96 96),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u113 Z2921 113),Z6606,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z541 76),(R Z4003 u72 72),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1426,(R Z4895 u72 72),Z1426,Z1426⟩,⟨(R u49 Z2490 49),(R (R (R Z5721 u38 38) u96 96) u102 102),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3037,(R Z6959 u24 24),Z3037,Z3037⟩⟩,⟨⟨Z930,Z4354,Z930,Z930⟩,⟨(R Z1735 u38 38),Z5350,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2628,Z5865,Z2628,Z2628⟩,⟨(R u128 Z3301 128),Z7268,(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3572,(R Z7662 u24 24),(R u1 Z102 1)⟩,⟨Z1128,(R (R Z4602 u38 38) u102 102),Z1128,Z1128⟩,⟨Z2047,Z5492,Z2047,Z2047⟩,⟨(R Z2811 u39 39),Z6432,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨Z343,Z3794,Z343,Z343⟩,⟨Z1323,(R (R Z4815 u72 72) u96 96),Z1323,Z1323⟩,⟨(R u109 Z2319 109),(R (R Z5624 u38 38) u102 102),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2962,Z6664,Z2962,Z2962⟩⟩,⟨⟨(R u76 Z593 76),(R Z4038 u72 72),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1490 93),(R (R Z5226 u38 38) u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2517 113),(R Z5747 u96 96),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3061,(R (R Z7017 u44 44) u108 108),Z3061,Z3061⟩⟩,⟨⟨Z969,(R (R Z4434 u38 38) u102 102),Z969,Z969⟩,⟨(R Z1791 u39 39),Z5377,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2661,Z5996,Z2661,Z2661⟩,⟨Z3325,(R Z7341 u24 24),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3399,(R Z7507 u24 24),(R u65 Z20 65)⟩,⟨(R Z1010 u24 24),Z4492,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R Z1839 u44 44),Z5413,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2681,Z6092,Z2681,Z2681⟩⟩,⟨⟨(R Z167 u12 12),Z3637,(R Z7709 u92 92),(R Z167 u12 12)⟩,⟨(R (R Z1172 u24 24) u31 31),Z4680,(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,⟨Z2156,(R Z5536 u96 96),Z2156,Z2156⟩,⟨Z2843,(R Z6504 u92 92),Z2843,Z2843⟩⟩,⟨⟨Z459,Z3858,Z459,Z459⟩,⟨Z1374,(R Z4844 u72 72),Z1374,Z1374⟩,⟨Z2382,(R (R Z5674 u38 38) u102 102),Z2382,Z2382⟩,⟨Z2995,(R (R Z6818 u24 24) u92 92),Z2995,Z2995⟩⟩,⟨⟨Z776,Z4256,Z776,Z776⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z5281 u38 38) u102 102),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2554 113),(R (R Z5796 u38 38) u102 102),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3158,(R Z7125 u92 92),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3460,(R (R (R Z7571 u24 24) u44 44) u108 108),(R u1 Z37 1)⟩,⟨Z1038,(R (R (R Z4518 u38 38) u96 96) u102 102),Z1038,Z1038⟩,⟨(R Z1869 u108 108),(R Z5443 u96 96),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2749,Z6244,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z227 65),Z3691,(R (R Z7769 u44 44) u108 108),(R u65 Z227 65)⟩,⟨Z1196,Z4727,Z1196,Z1196⟩,⟨Z2208,Z5580,Z2208,Z2208⟩,⟨Z2879,Z6560,Z2879,Z2879⟩⟩,⟨⟨Z525,Z3884,Z525,Z525⟩,⟨(R Z1408 u92 92),(R (R (R Z4869 u38 38) u72 72) u102 102),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2435,Z5704,Z2435,Z2435⟩,⟨Z3022,Z6861,Z3022,Z3022⟩⟩,⟨⟨Z906,Z4304,Z906,Z906⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z5328,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u49 Z2591 49),(R (R Z5812 u38 38) u102 102),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨(R Z3237 u31 31),(R (R Z7227 u24 24) u92 92),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3517,(R (R Z7635 u24 24) u92 92),(R u65 Z69 65)⟩,⟨Z1095,(R (R Z4555 u38 38) u102 102),Z1095,Z1095⟩,⟨(R u103 Z2019 103),Z5471,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2785 u102 102),Z6380,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z300,Z3759,(R (R Z7819 u44 44) u108 108),Z300⟩,⟨(R u93 Z1281 93),(R Z4789 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2297 45),(R (R Z5608 u38 38) u102 102),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u113 Z2934 113),Z6620,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z545 76),(R (R (R Z4013 u38 38) u72 72) u102 102),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R Z1437 u12 12),(R Z4901 u72 72),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u49 Z2505 49),(R Z5733 u96 96),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3043,(R Z6976 u24 24),Z3043,Z3043⟩⟩,⟨⟨Z934,Z4370,Z934,Z934⟩,⟨Z1753,Z5359,Z1753,Z1753⟩,⟨Z2645,Z5956,Z2645,Z2645⟩,⟨(R u128 (R Z3312 u96 96) 128),(R (R Z7274 u44 44) u108 108),(R u128 (R Z3312 u96 96) 128),(R u128 (R Z3312 u96 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3585,(R (R (R Z7667 u24 24) u44 44) u108 108),(R u65 Z116 65)⟩,⟨Z1135,(R (R Z4607 u38 38) u102 102),Z1135,Z1135⟩,⟨(R (R Z2053 u38 38) u39 39),Z5500,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨Z2817,(R (R Z6450 u24 24) u92 92),Z2817,Z2817⟩⟩,⟨⟨(R Z347 u72 72),Z3800,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1341,(R Z4821 u72 72),Z1341,Z1341⟩,⟨(R u109 Z2323 109),Z5646,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2976,Z6704,Z2976,Z2976⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4194,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1494 93),Z5240,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2522,(R (R Z5754 u38 38) u102 102),Z2522,Z2522⟩,⟨(R (R Z3075 u44 44) u64 64),(R (R Z7061 u44 44) u108 108),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨Z983,Z4447,Z983,Z983⟩,⟨Z1799,(R (R Z5383 u38 38) u102 102),Z1799,Z1799⟩,⟨Z2665,(R (R Z6003 u44 44) u108 108),Z2665,Z2665⟩,⟨Z3331,Z7362,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3418,(R (R Z7524 u44 44) u108 108),(R u65 Z24 65)⟩,⟨Z1016,Z4500,Z1016,Z1016⟩,⟨Z1848,Z5418,Z1848,Z1848⟩,⟨(R u49 Z2693 49),Z6130,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u76 Z181 76),Z3644,(R (R (R Z7716 u44 44) u92 92) u108 108),(R u76 Z181 76)⟩,⟨Z1180,Z4688,Z1180,Z1180⟩,⟨Z2171,Z5549,Z2171,Z2171⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6512 u92 92),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u14 Z477 14),Z3866,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R Z1381 u31 31),(R Z4848 u72 72),(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u45 Z2394 45),(R (R Z5678 u38 38) u102 102),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z2999,(R Z6824 u24 24),Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4274,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5295,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u113 Z2558 113),(R (R Z5800 u38 38) u102 102),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R Z3181 u64 64),Z7140,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3467,(R Z7580 u92 92),(R u1 Z41 1)⟩,⟨Z1042,(R Z4530 u96 96),Z1042,Z1042⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5449,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2759 u38 38),Z6264,(R Z2759 u38 38),(R Z2759 u38 38)⟩⟩,⟨⟨Z247,Z3715,(R (R Z7778 u44 44) u108 108),Z247⟩,⟨Z1200,(R Z4768 u72 72),Z1200,Z1200⟩,⟨(R Z2212 u44 44),(R Z5587 u96 96),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u128 Z2883 128),(R (R Z6576 u44 44) u108 108),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨Z531,(R (R Z3939 u38 38) u102 102),Z531,Z531⟩,⟨Z1412,(R (R (R Z4873 u38 38) u72 72) u102 102),Z1412,Z1412⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z5712 u96 96),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3028,(R (R Z6867 u44 44) u108 108),Z3028,Z3028⟩⟩,⟨⟨Z921,Z4312,Z921,Z921⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5339,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2605 113),(R (R Z5816 u38 38) u102 102),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨(R u128 Z3246 128),(R Z7233 u24 24),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨Z88,Z3531,(R (R Z7639 u24 24) u92 92),Z88⟩,⟨(R Z1116 u24 24),Z4588,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u103 Z2023 103),(R (R Z5476 u38 38) u102 102),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2791,(R Z6408 u92 92),Z2791,Z2791⟩⟩,⟨⟨Z314,Z3763,(R (R Z7824 u44 44) u108 108),Z314⟩,⟨(R u93 Z1293 93),(R Z4797 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2309 45),Z5615,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2947,(R (R Z6634 u44 44) u108 108),Z2947,Z2947⟩⟩,⟨⟨Z550,(R Z4021 u72 72),Z550,Z550⟩,⟨(R u29 Z1477 29),(R Z5197 u96 96),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2509 113),(R Z5737 u96 96),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3047,(R Z6984 u92 92),Z3047,Z3047⟩⟩,⟨⟨Z954,Z4402,Z954,Z954⟩,⟨(R Z1760 u102 102),(R (R (R Z5364 u38 38) u96 96) u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2649,Z5974,Z2649,Z2649⟩,⟨(R u128 (R Z3316 u96 96) 128),(R Z7320 u24 24),(R u128 (R Z3316 u96 96) 128),(R u128 (R Z3316 u96 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3596,(R (R (R Z7671 u24 24) u44 44) u108 108),(R u65 Z127 65)⟩,⟨Z1142,(R (R Z4612 u38 38) u102 102),Z1142,Z1142⟩,⟨Z2073,Z5507,Z2073,Z2073⟩,⟨Z2822,(R Z6460 u24 24),Z2822,Z2822⟩⟩,⟨⟨Z366,Z3816,Z366,Z366⟩,⟨Z1353,(R Z4826 u72 72),Z1353,Z1353⟩,⟨(R u109 Z2328 109),(R Z5656 u96 96),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z2983,Z6729,Z2983,Z2983⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R Z4218 u38 38) u102 102),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1498 93),(R (R Z5249 u38 38) u102 102),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2526 49),(R (R Z5759 u38 38) u102 102),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3080,Z7098,Z3080,Z3080⟩⟩,⟨⟨Z988,Z4462,Z988,Z988⟩,⟨Z1815,(R (R Z5387 u38 38) u102 102),Z1815,Z1815⟩,⟨Z2669,Z6012,Z2669,Z2669⟩,⟨Z3339,Z7366,Z3339,Z3339⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35341 ok35341)
