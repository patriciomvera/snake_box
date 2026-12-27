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
private def s20124 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14362894422) (lf 57349) (lf 57349)) (node (lf 11142112669538808283150) (lf 123156980039726) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 64327403610181) (lf 140746615881736) (lf 64327403610181) (lf 64327403610181)) (lf 1711436585663037500)) (node (node (lf 109961364447366) (lf 109961363914776) (lf 109961364447366) (lf 109961364447366)) (node (lf 35737953542185) (lf 123158724870216) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510321749) (lf 1044913185855569934) (lf 6510321749) (lf 6510321749)) (lf 3277113)) (node (node (lf 954862087250788484) (lf 123155772080156) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 516127) (lf 140754333843470) (lf 516127) (lf 516127)) (node (lf 16443580645) (lf 7674737348549831868472) (lf 16443580645) (lf 16443580645)) (lf 3187075)) (node (node (lf 6510092317) (lf 900818886352863272) (lf 6510092317) (lf 6510092317)) (node (lf 48933703852041) (lf 138004279394392) (lf 48933703852041) (lf 48933703852041)) (node (lf 1958121) (lf 1153055660595642472) (lf 1958121) (lf 1958121)) (lf 963859941058854942))) (node (node (node (lf 1597587) (lf 702645107438092312) (lf 1597587) (lf 1597587)) (node (lf 1482805) (lf 7822320306140008218676) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 8560036924712169029644) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 141304224555201)) (node (node (lf 112710479093893) (lf 6715326497336932417564) (lf 112710479093893) (lf 112710479093893)) (node (lf 499763) (lf 138552827412566) (lf 499763) (lf 499763)) (node (lf 14832803997) (lf 7305658340891777351716) (lf 14832803997) (lf 14832803997)) (lf 3293511)) (node (node (lf 118209782161559) (lf 94568603549726) (lf 118209782161559) (lf 118209782161559)) (node (lf 680003) (lf 1130511269750145062) (lf 680003) (lf 680003)) (node (lf 7449927719) (lf 9076897063737167347768) (lf 7449927719) (lf 7449927719)) (lf 702645109250031640)) (node (node (lf 88255274414894044227608610) (lf 1008918473160097832) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 936859236700815496) (lf 140754334679156) (lf 936859236700815496) (lf 936859236700815496)) (lf 16443662547) (lf 11543273516))) (node (node (node (lf 13221798021) (lf 86871619387416) (lf 13221798021) (lf 13221798021)) (node (lf 1499191) (lf 8265006136212335362102) (lf 1499191) (lf 1499191)) (node (lf 48934106603545) (lf 1107962482066653196) (lf 48934106603545) (lf 48934106603545)) (lf 3473693)) (node (node (lf 95668115988614) (lf 7895981168451274506268) (lf 95668115988614) (lf 95668115988614)) (node (lf 2056363) (lf 137997836812296) (lf 2056363) (lf 2056363)) (node (lf 12986944728738600517712) (lf 936838888352776228) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3424599)) (node (node (lf 237595) (lf 8264952079822667284510) (lf 237595) (lf 237595)) (node (lf 7822338331541218279556) (lf 1130537659237564472) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047028777) (lf 9076843027138708570180) (lf 7047028777) (lf 7047028777)) (lf 107212853018652)) (node (node (lf 1035923583015338118) (lf 7896026213243641315372) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724082829) (lf 6789140484234552836104) (lf 114912724082829) (lf 114912724082829)) (lf 1135041811574325428) (lf 1135006073083625524))) (node (node (node (lf 13355835527) (lf 7822203197156533583896) (lf 13355835527) (lf 13355835527)) (node (lf 135801968320663) (lf 109964048269376) (lf 135801968320663) (lf 135801968320663)) (node (lf 680011) (lf 6789149494732342476814) (lf 680011) (lf 680011)) (lf 3391789)) (node (node (lf 12147957907) (lf 8264961085922410414108) (lf 12147957907) (lf 12147957907)) (node (lf 12685058221) (lf 137998105247756) (lf 12685058221) (lf 12685058221)) (node (lf 1990891) (lf 7305793449980110340134) (lf 1990891) (lf 1990891)) (lf 3178857)) (node (node (lf 8191210140077751713934) (lf 116558836432926) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 48933166964805) (lf 1130531063107223622) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676909) (lf 140751447720016) (lf 15906676909) (lf 15906676909)) (lf 774708756708950046)) (node (node (lf 15772016811) (lf 98967723868206) (lf 15772016811) (lf 15772016811)) (node (lf 1712209) (lf 7305793433487435923464) (lf 1712209) (lf 1712209)) (lf 7986913369) (lf 918844280247222307)))) (node (node (node (node (lf 1138821) (lf 16912769148) (lf 1138821) (lf 1138821)) (node (lf 8781505959233624260750) (lf 9298113871936450363438) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12544308436063486623812) (lf 1153055654153191432) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 141304224719085)) (node (node (lf 13624254603) (lf 7822338305145354944536) (lf 13624254603) (lf 13624254603)) (node (lf 4362543145) (lf 9298122893429356281928) (lf 4362543145) (lf 4362543145)) (node (lf 6241820749) (lf 1153049057485979662) (lf 6241820749) (lf 6241820749)) (lf 3473723)) (node (node (lf 47832447000599) (lf 9298167905236374257692) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819292319) (lf 137998776336406) (lf 12819292319) (lf 12819292319)) (node (lf 15906676933) (lf 936849883469054008) (lf 15906676933) (lf 15906676933)) (lf 3416479)) (node (node (lf 794689) (lf 12214255656) (lf 794689) (lf 794689)) (node (lf 99135754527523827993837576) (lf 138005219033176) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 15906709713) (lf 1134993975838007326))) (node (node (node (lf 2483134469) (lf 7084252369413516525592) (lf 2483134469) (lf 2483134469)) (node (lf 93091568025198314593337380) (lf 116560312827956) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804653068487) (lf 828739303156154380) (lf 135804653068487) (lf 135804653068487)) (lf 3449251)) (node (node (lf 918828891447050372) (lf 7822131141761518780444) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 417835) (lf 1130481580922486792) (lf 417835) (lf 417835)) (node (lf 1826911) (lf 9002758795676143108132) (lf 1826911) (lf 1826911)) (lf 3490121)) (node (node (lf 118208171532423) (lf 7527055295275178770462) (lf 118208171532423) (lf 118208171532423)) (node (lf 1728707) (lf 1130531060959739942) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 8560181070686570725444) (lf 16577798375) (lf 16577798375)) (lf 783715955561054232)) (node (node (lf 1026919682631049378) (lf 963886874261880872) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1044949476249731208) (lf 6124949611188743929864) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 8389566579) (lf 819750800632234030))) (node (node (node (lf 2617319431) (lf 9297870665461944008728) (lf 2617319431) (lf 2617319431)) (node (lf 93694038668630720082395158) (lf 8265042165009354391606) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287332425) (lf 9076842996352382992396) (lf 53332287332425) (lf 53332287332425)) (lf 3473695)) (node (node (lf 122889) (lf 7084333436405832597532) (lf 122889) (lf 122889)) (node (lf 4362575917) (lf 1130534357481406472) (lf 4362575917) (lf 4362575917)) (node (lf 1153045214564942032) (lf 9076734923155465437220) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3440987)) (node (node (lf 1269907) (lf 8264961087021922041886) (lf 1269907) (lf 1269907)) (node (lf 1630279) (lf 1130517868833275972) (lf 1630279) (lf 1630279)) (node (lf 7449976939) (lf 8560226107782356140102) (lf 7449976939) (lf 7449976939)) (lf 864776894858919964)) (node (node (lf 57727112241189) (lf 9298023798844391161900) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306155323589) (lf 8560027915313891016712) (lf 130306155323589) (lf 130306155323589)) (lf 974903) (lf 954863182198366262))) (node (node (node (lf 1122313) (lf 7379508360984463310872) (lf 1122313) (lf 1122313)) (node (lf 9076626847213796245654) (lf 8265060184905422045248) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810643) (lf 1153022669206519822) (lf 1810643) (lf 1810643)) (lf 3359023)) (node (node (lf 10537345157) (lf 7822284264148849655836) (lf 10537345157) (lf 10537345157)) (node (lf 16980091053) (lf 1130537656284774412) (lf 16980091053) (lf 16980091053)) (node (lf 1990819) (lf 8560226090190170095654) (lf 1990819) (lf 1990819)) (lf 3178861)) (node (node (lf 6509813789) (lf 7896161313535881281566) (lf 6509813789) (lf 6509813789)) (node (lf 57729796874311) (lf 1130538759688732742) (lf 57729796874311) (lf 57729796874311)) (node (lf 139104127590573) (lf 1153049061915164752) (lf 139104127590573) (lf 139104127590573)) (lf 810734798842003486)) (node (node (lf 59926403915789) (lf 8264961095818015064110) (lf 59926403915789) (lf 59926403915789)) (node (lf 1513262256791060552) (lf 1153029265873731592) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 7986683961) (lf 13423370312)))) (node (node (node (node (lf 1138823) (lf 963886874261880899) (lf 1138823) (lf 1138823)) (node (lf 1581229) (lf 7896026217641687826484) (lf 1581229) (lf 1581229)) (node (lf 14832804037) (lf 6125057699778824273932) (lf 14832804037) (lf 14832804037)) (lf 9445872513900345000124)) (node (node (lf 1155085) (lf 138548666662936) (lf 1155085) (lf 1155085)) (node (lf 106115288719541) (lf 138552156323916) (lf 106115288719541) (lf 106115288719541)) (node (lf 6241755165) (lf 7674584207470803320854) (lf 6241755165) (lf 6241755165)) (lf 3506497)) (node (node (lf 87421443301523) (lf 864777994169024542) (lf 87421443301523) (lf 87421443301523)) (node (lf 12953575609) (lf 747687700647411739) (lf 12953575609) (lf 12953575609)) (node (lf 15369543845) (lf 9076734934150581715000) (lf 15369543845) (lf 15369543845)) (lf 3539325)) (node (node (lf 417827) (lf 1008911876090232872) (lf 417827) (lf 417827)) (node (lf 110514274869385) (lf 1130537662458789992) (lf 110514274869385) (lf 110514274869385)) (lf 17248886993) (lf 112163272884264))) (node (node (node (lf 1122437) (lf 7895909108658213191704) (lf 1122437) (lf 1122437)) (node (lf 16443154611) (lf 7896161325630509187124) (lf 16443154611) (lf 16443154611)) (node (lf 999917328870719638) (lf 891789697939456012) (lf 999917328870719638) (lf 999917328870719638)) (lf 3211529)) (node (node (lf 1171471) (lf 10469310492) (lf 1171471) (lf 1171471)) (node (lf 1548459) (lf 1130494775062216712) (lf 1548459) (lf 1548459)) (node (lf 6376054815) (lf 9002839860469435924516) (lf 6376054815) (lf 6376054815)) (lf 3244369)) (node (node (lf 1253401) (lf 9297942726354516951070) (lf 1253401) (lf 1253401)) (node (lf 97926681079912863791333380) (lf 140754334040102) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911047) (lf 8560226106682844512324) (lf 16040911047) (lf 16040911047)) (lf 900803493190197272)) (node (node (lf 30239724216359) (lf 7527055302971760164908) (lf 30239724216359) (lf 30239724216359)) (node (lf 1679437) (lf 7674476113383164837896) (lf 1679437) (lf 1679437)) (lf 7852433461) (lf 864790088998453300))) (node (node (node (lf 2617434119) (lf 6715389545532692463640) (lf 2617434119) (lf 2617434119)) (node (lf 93696104730989123407757334) (lf 7896125297933001785398) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510288969) (lf 1153056753933271052) (lf 6510288969) (lf 6510288969)) (lf 3195173)) (node (node (lf 5435924489) (lf 9297942725255005323292) (lf 5435924489) (lf 5435924489)) (node (lf 4094074909) (lf 1130481581190922252) (lf 4094074909) (lf 4094074909)) (node (lf 1892581) (lf 1107975676206186532) (lf 1892581) (lf 1892581)) (lf 3408225)) (node (node (lf 990895282651873420) (lf 7822284265248361283614) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 118210990497927) (lf 1130531062973005892) (lf 118210990497927) (lf 118210990497927)) (node (lf 1941613) (lf 1098987168514900038) (lf 1941613) (lf 1941613)) (lf 10940022812)) (node (node (lf 31338833158153) (lf 8265060173910305767468) (lf 31338833158153) (lf 31338833158153)) (node (lf 121509793800333) (lf 747672310840082440) (lf 121509793800333) (lf 121509793800333)) (lf 135805189939383) (lf 12885450816))) (node (node (node (lf 40134926082057) (lf 7379517368183718068248) (lf 40134926082057) (lf 40134926082057)) (node (lf 35737953558581) (lf 138551351017536) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827027) (lf 9076680867865308987406) (lf 1827027) (lf 1827027)) (lf 3277107)) (node (node (lf 14295441541) (lf 8265042150715703230492) (lf 14295441541) (lf 14295441541)) (node (lf 4362592303) (lf 1130504671069667342) (lf 4362592303) (lf 4362592303)) (node (lf 7047258149) (lf 8707908129171172032550) (lf 7047258149) (lf 7047258149)) (lf 3482023)) (node (node (lf 532511) (lf 9298167906335885885470) (lf 532511) (lf 532511)) (node (lf 57729259986953) (lf 1044949473161969744) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943791) (lf 1099005860212703320) (lf 16040943791) (lf 16040943791)) (lf 878307491057238046)) (node (node (lf 130303739125901) (lf 9298023799943902789678) (lf 130303739125901) (lf 130303739125901)) (node (lf 15101206729) (lf 1153030365385375752) (lf 15101206729) (lf 15101206729)) (lf 7047159865) (lf 1135017070347386952)))) (node (node (node (node (lf 1204363) (lf 1135023667417153620) (lf 1204363) (lf 1204363)) (node (lf 12282405043) (lf 105565196386356) (lf 12282405043) (lf 12282405043)) (node (lf 48934106488855) (lf 9076536751577721241612) (lf 48934106488855) (lf 48934106488855)) (lf 210014103650366)) (node (node (lf 42334217805837) (lf 9298167903037351002136) (lf 42334217805837) (lf 42334217805837)) (node (lf 105565532897460) (lf 117661971955796) (lf 105565532897460) (lf 105565532897460)) (node (lf 16980386013) (lf 891795195497594902) (lf 16980386013) (lf 16980386013)) (lf 3227973)) (node (node (lf 100615985504407) (lf 1008893184392364062) (lf 100615985504407) (lf 100615985504407)) (node (lf 1153027620231151800) (lf 1130531060825522212) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047274567) (lf 1107986671322464312) (lf 7047274567) (lf 7047274567)) (lf 3441023)) (node (node (lf 1466531) (lf 1008916274136809512) (lf 1466531) (lf 1466531)) (node (lf 114912455598217) (lf 140754334613612) (lf 114912455598217) (lf 114912455598217)) (lf 1153052362330144976) (lf 117660831105064))) (node (node (node (lf 11074117765) (lf 6641539518842936737816) (lf 11074117765) (lf 11074117765)) (node (lf 16443187381) (lf 9298167918430513791028) (lf 16443187381) (lf 16443187381)) (node (lf 9076798001593970114710) (lf 9076734909961325903884) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3277079)) (node (node (lf 783713206178758790) (lf 1134992876326158364) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 2056383) (lf 1130512367248523272) (lf 2056383) (lf 2056383)) (node (lf 14967038111) (lf 7674737337554715590692) (lf 14967038111) (lf 14967038111)) (lf 3473749)) (node (node (lf 10268893321) (lf 7527082316872943042590) (lf 10268893321) (lf 10268893321)) (node (lf 112713432342661) (lf 138001058037816) (lf 112713432342661) (lf 112713432342661)) (node (lf 15503777959) (lf 1107993268392230980) (lf 15503777959) (lf 15503777959)) (lf 963853888912908312)) (node (node (lf 88859811120685952352403462) (lf 8264952087519248678956) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 59928820162573) (lf 1152998479547695112) (lf 59928820162573) (lf 59928820162573)) (lf 1135041812513980596) (lf 954870335466537012))) (node (node (node (lf 11208302727) (lf 8264916047727113371672) (lf 11208302727) (lf 11208302727)) (node (lf 135802102669479) (lf 123157516910646) (lf 135802102669479) (lf 135802102669479)) (node (lf 761939) (lf 7674584203072756809742) (lf 761939) (lf 761939)) (lf 3260711)) (node (node (lf 1237139) (lf 7084369465202851627036) (lf 1237139) (lf 1237139)) (node (lf 8389107741) (lf 1130511268005314572) (lf 8389107741) (lf 8389107741)) (node (lf 1876131) (lf 7674674288259443916838) (lf 1876131) (lf 1876131)) (lf 3162467)) (node (node (lf 855771350710796430) (lf 112160789856286) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8486466154191170060422) (lf 1130538759554515012) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16980484331) (lf 1153049061244076102) (lf 16980484331) (lf 16980484331)) (lf 963856087936163868)) (node (node (lf 10920724715757726105608) (lf 7896161321232462676012) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 8707800064226900869260) (lf 7231952413996934955016) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1112522164304265398) (lf 954870336271843392))) (node (node (node (lf 83572078723204) (lf 9297978751853001097240) (lf 83572078723204) (lf 83572078723204)) (node (lf 4362543159) (lf 9298167925027583557696) (lf 4362543159) (lf 4362543159)) (node (lf 2056403) (lf 936826793724870670) (lf 2056403) (lf 2056403)) (lf 3506485)) (node (node (lf 14295670941) (lf 8265060165114212745244) (lf 14295670941) (lf 14295670941)) (node (lf 4228309023) (lf 1130531059349127182) (lf 4228309023) (lf 4228309023)) (node (lf 7852564549) (lf 1153056755678101542) (lf 7852564549) (lf 7852564549)) (lf 3424633)) (node (node (lf 4362313753) (lf 900815587817930792) (lf 4362313753) (lf 4362313753)) (node (lf 57730333745221) (lf 1130537660848177232) (lf 57730333745221) (lf 57730333745221)) (node (lf 17248936173) (lf 1108019656671527000) (lf 17248936173) (lf 17248936173)) (lf 10603749406)) (node (node (lf 130303739076749) (lf 7822338317239982850094) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430150867) (lf 1153035862943596552) (lf 14430150867) (lf 14430150867)) (lf 2056435) (lf 954875284275494988))))) (node (node (node (node (node (lf 155655) (lf 15033720928) (lf 155655) (lf 155655)) (node (lf 11745419407) (lf 138550143057966) (lf 11745419407) (lf 11745419407)) (node (lf 102762974726248130400632900) (lf 8707908112678497615880) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1711436585662906428)) (node (node (lf 109961364447364) (lf 8265042148516679974936) (lf 109961364447364) (lf 109961364447364)) (node (lf 4362543157) (lf 8265096218100487585864) (lf 4362543157) (lf 4362543157)) (node (lf 6510321741) (lf 1098956382189322254) (lf 6510321741) (lf 6510321741)) (lf 3359035)) (node (node (lf 954862087519223940) (lf 138548935098396) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 12953575607) (lf 1130511268676403222) (lf 12953575607) (lf 12953575607)) (node (lf 15638241477) (lf 891813887195267128) (lf 15638241477) (lf 15638241477)) (lf 3219847)) (node (node (lf 532505) (lf 1008905279020367912) (lf 532505) (lf 532505)) (node (lf 57729796874249) (lf 138004547862616) (lf 57729796874249) (lf 57729796874249)) (node (lf 2105583) (lf 1153056760912593012) (lf 2105583) (lf 2105583)) (lf 963857187447791646))) (node (node (node (lf 7158066364012550996100) (lf 6346382606463792283672) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339638579237) (lf 8265042163909842763828) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038389123694614) (lf 9076545758776975998988) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 17248821441)) (node (node (lf 112711552966797) (lf 7084261378811794538524) (lf 112711552966797) (lf 112711552966797)) (node (lf 516147) (lf 138553498501216) (lf 516147) (lf 516147)) (node (lf 16980353229) (lf 7674593222366639472676) (lf 16980353229) (lf 16980353229)) (lf 3342663)) (node (node (lf 100615985488019) (lf 7895981169550786134046) (lf 100615985488019) (lf 100615985488019)) (node (lf 1614019) (lf 1130512369261789222) (lf 1614019) (lf 1614019)) (node (lf 7986798631) (lf 1153055657374416952) (lf 7986798631) (lf 7986798631)) (lf 734173610880778264)) (node (node (lf 88255274378863047984037892) (lf 1135019264605519912) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8560226109437932765320) (lf 140753998102555) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16443662515) (lf 13087637548))) (node (node (node (lf 1105927) (lf 7822131139562495524888) (lf 1105927) (lf 1105927)) (node (lf 31339772698647) (lf 9298023804341949300790) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510288983) (lf 140746884317196) (lf 6510288983) (lf 6510288983)) (lf 3490077)) (node (node (lf 1006739465) (lf 8264916049926136627228) (lf 1006739465) (lf 1006739465)) (node (lf 2056347) (lf 1044920334828765192) (lf 2056347) (lf 2056347)) (node (lf 1153045214564942032) (lf 8560226089090658467876) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3490135)) (node (node (lf 253979) (lf 9297969747952281223198) (lf 253979) (lf 253979)) (node (lf 8412634141899923931268) (lf 1130538758749208632) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282128667113555558440) (lf 1153049061109858372) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 783712101566103580)) (node (node (lf 1035927981061849222) (lf 8264961094718503436332) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130305886871749) (lf 7305649318299359805448) (lf 130305886871749) (lf 130305886871749)) (lf 2023543) (lf 1135014320561684532))) (node (node (node (lf 11208417415) (lf 8264925054926368129048) (lf 11208417415) (lf 11208417415)) (node (lf 7010591510958326464662) (lf 8265042170506912530496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 679963) (lf 1153012773601722382) (lf 679963) (lf 679963)) (lf 3440941)) (node (node (lf 14295441555) (lf 9297978754052024352796) (lf 14295441555) (lf 14295441555)) (node (lf 12685058205) (lf 1130531059214909452) (lf 12685058205) (lf 12685058205)) (node (lf 1925315) (lf 8560172046994641551398) (lf 1925315) (lf 1925315)) (lf 3211625)) (node (node (lf 2080612377) (lf 117658348077086) (lf 2080612377) (lf 2080612377)) (node (lf 57729259987013) (lf 1130533262130511942) (lf 57729259987013) (lf 57729259987013)) (node (lf 16980484301) (lf 8707908152260916215888) (lf 16980484301) (lf 16980484301)) (lf 878296495940796446)) (node (node (lf 8633859947400709554314) (lf 8264952088618760306734) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 53331750395977) (lf 7674728314962298044424) (lf 53331750395977) (lf 53331750395977)) (lf 7986913337) (lf 918844280247222339)))) (node (node (node (node (lf 1204357) (lf 16912449603) (lf 1204357) (lf 1204357)) (node (lf 12953444525) (lf 9298167915131978907694) (lf 12953444525) (lf 12953444525)) (node (lf 12544308438262509879364) (lf 6124958620587021942796) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 141304224719037)) (node (node (lf 11476787339) (lf 116558433779736) (lf 11476787339) (lf 11476787339)) (node (lf 4362543129) (lf 9298167929425630068808) (lf 4362543129) (lf 4362543129)) (node (lf 8389369941) (lf 1153055654555844622) (lf 8389369941) (lf 8389369941)) (lf 3350935)) (node (node (lf 47832447049751) (lf 783713199668396062) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819226783) (lf 1130531059885998102) (lf 12819226783) (lf 12819226783)) (node (lf 15906676901) (lf 8560226100085774745656) (lf 15906676901) (lf 15906676901)) (lf 3441021)) (node (node (lf 10625756967207314882584) (lf 963870381587218472) (lf 10625756967207314882584) (lf 10625756967207314882584)) (node (lf 99135754527527676485861384) (lf 17181925464) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1941737) (lf 1135014319085289502))) (node (node (node (lf 4630618117) (lf 7526974227183351070744) (lf 4630618117) (lf 4630618117)) (node (lf 11363716799950966136882) (lf 117659824472116) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 122609976533143) (lf 9002839847275296391180) (lf 122609976533143) (lf 122609976533143)) (lf 3514795)) (node (node (lf 918828892453707914) (lf 8264852999531353325596) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 11584834534455200006170) (lf 1130485978969063432) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510338135) (lf 7305739405685070168100) (lf 6510338135) (lf 6510338135)) (lf 3391821)) (node (node (lf 118209782210711) (lf 95668115193886) (lf 118209782210711) (lf 118209782210711)) (node (lf 1613893) (lf 1130533259983028262) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 9076689904751377694788) (lf 15638257863) (lf 15638257863)) (lf 864780748853870616)) (node (node (lf 1026915284114751620) (lf 1008922871206674472) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15772262603) (lf 6789032397843495747592) (lf 15772262603) (lf 15772262603)) (lf 7852679253) (lf 11678277678))) (node (node (node (lf 4764803079) (lf 900803493189976088) (lf 4764803079) (lf 4764803079)) (node (lf 93696104730989123407855654) (lf 9298059833138968330294) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510288981) (lf 1153049057351761932) (lf 6510288981) (lf 6510288981)) (lf 3490079)) (node (node (lf 5435940873) (lf 7527055294175667142684) (lf 5435940873) (lf 5435940873)) (node (lf 4362575901) (lf 1130537656016338952) (lf 4362575901) (lf 4362575901)) (node (lf 140752589668560) (lf 1153035864822644772) (lf 140752589668560) (lf 140752589668560)) (lf 3490139)) (node (node (lf 1269899) (lf 9297978755151535980574) (lf 1269899) (lf 1269899)) (node (lf 12027736542807803314182) (lf 107762542116932) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906726091) (lf 8707800060372300988486) (lf 15906726091) (lf 15906726091)) (lf 878307490923020316)) (node (node (lf 31338833174537) (lf 8265042159511796252716) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912724033677) (lf 9002749773083725561864) (lf 114912724033677) (lf 114912724033677)) (lf 7986667575) (lf 963877534855512118))) (node (node (node (lf 2751668233) (lf 98966247473176) (lf 2751668233) (lf 2751668233)) (node (lf 9076653869361651826838) (lf 116561118134336) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810635) (lf 7305793436785970806798) (lf 1810635) (lf 1810635)) (lf 3408175)) (node (node (lf 12147990681) (lf 8265006121918684200988) (lf 12147990681) (lf 12147990681)) (node (lf 16980091037) (lf 1130538755796418572) (lf 16980091037) (lf 16980091037)) (node (lf 8929278100447367282850) (lf 1153035864956862502) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244397)) (node (node (lf 253977) (lf 8265096195010743402526) (lf 253977) (lf 253977)) (node (lf 44535120453641) (lf 140754334302278) (lf 44535120453641) (lf 44535120453641)) (node (lf 9298226494919463764140) (lf 1153051260938453072) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 819741998096760862)) (node (node (lf 11068316684945203691532) (lf 9297978763947629002798) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 123709085556937) (lf 7674737322161552801800) (lf 123709085556937) (lf 123709085556937)) (lf 7852597337) (lf 954873077803057219)))) (node (node (node (node (lf 1204359) (lf 963886881576763476) (lf 1204359) (lf 1204359)) (node (lf 1466419) (lf 8264961099116549947444) (lf 1466419) (lf 1466419)) (node (lf 16443416773) (lf 738667310608580620) (lf 16443416773) (lf 16443416773)) (lf 9445872513899808129212)) (node (node (lf 3020136461) (lf 7896161310237346398232) (lf 3020136461) (lf 3020136461)) (node (lf 101717107974297) (lf 7896161338824648720460) (lf 101717107974297) (lf 101717107974297)) (node (lf 8389369885) (lf 9076536757075279380502) (lf 8389369885) (lf 8389369885)) (lf 3522881)) (node (node (lf 100615582834835) (lf 918821190502776862) (lf 100615582834835) (lf 100615582834835)) (node (lf 17248559295) (lf 1130494776941264932) (lf 17248559295) (lf 17248559295)) (node (lf 9003074085041038983332) (lf 1153035866164822072) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3359103)) (node (node (lf 1351843) (lf 918844280247222312) (lf 1351843) (lf 1351843)) (node (lf 114912455614601) (lf 1130538761970434152) (lf 114912455614601) (lf 114912455614601)) (lf 2105577) (lf 1335336))) (node (node (node (lf 11074084997) (lf 8264843990133075312664) (lf 11074084997) (lf 11074084997)) (node (lf 103916265447589) (lf 8265096207105371308084) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108007568553951382) (lf 936825694213242892) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3293449)) (node (node (lf 3154370575) (lf 954848888546983964) (lf 3154370575) (lf 3154370575)) (node (lf 2056381) (lf 1130504670667014152) (lf 2056381) (lf 2056381)) (node (lf 778271) (lf 1153022670682914852) (lf 778271) (lf 778271)) (lf 3375445)) (node (node (lf 48929945346057) (lf 6715425577628246376478) (lf 48929945346057) (lf 48929945346057)) (node (lf 97926681115941660810297348) (lf 1130511270958104632) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911015) (lf 8707800059272789360708) (lf 16040911015) (lf 16040911015)) (lf 900827138058944536)) (node (node (lf 88858040197222780681601030) (lf 95669054717996) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388921925) (lf 8559919828922833928200) (lf 44535388921925) (lf 44535388921925)) (lf 68727329169461) (lf 12080144436))) (node (node (node (lf 4765048839) (lf 7379472332187444281368) (lf 4765048839) (lf 4765048839)) (node (lf 93696104730988573316399126) (lf 8265060179407863906358) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510288921) (lf 9076473702282449567758) (lf 6510288921) (lf 6510288921)) (lf 3309861)) (node (node (lf 663565) (lf 7084360458003596869660) (lf 663565) (lf 663565)) (node (lf 8389107765) (lf 747674506507804684) (lf 8389107765) (lf 8389107765)) (node (lf 1925349) (lf 9003056033251550101540) (lf 1925349) (lf 1925349)) (lf 3440993)) (node (node (lf 1302559) (lf 8265006123018195828766) (lf 1302559) (lf 1302559)) (node (lf 1035945575462789314) (lf 1130533261996294212) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 68726792233005) (lf 1107994367903858758) (lf 68726792233005) (lf 68726792233005)) (lf 10469531676)) (node (node (lf 57728185999397) (lf 116559775957036) (lf 57728185999397) (lf 57728185999397)) (node (lf 130305886822541) (lf 8560036922513145774088) (lf 130305886822541) (lf 130305886822541)) (lf 135805928259798) (lf 13087801408))) (node (node (node (lf 79791760605869319544422404) (lf 100065759117336) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 31339772813353) (lf 7896161332227578953792) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827019) (lf 7674737325460087685134) (lf 1827019) (lf 1827019)) (lf 3375413)) (node (node (lf 14295670937) (lf 112160655638556) (lf 14295670937) (lf 14295670937)) (node (lf 4362592287) (lf 1130511268139532302) (lf 4362592287) (lf 4362592287)) (node (lf 7852630117) (lf 9003056034351061729318) (lf 7852630117) (lf 7852630117)) (lf 3252619)) (node (node (lf 794655) (lf 900814488306286632) (lf 794655) (lf 794655)) (node (lf 48933703852101) (lf 1130531063778312272) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911023) (lf 1108013059601662040) (lf 16040911023) (lf 16040911023)) (lf 900806791725080606)) (node (node (lf 11611185293) (lf 109962840309806) (lf 11611185293) (lf 11611185293)) (node (lf 123159329734856) (lf 936823495189987336) (lf 123159329734856) (lf 123159329734856)) (lf 1693418338862694456) (lf 13690830915)))) (node (node (node (node (lf 1335435) (lf 1135024762163740739) (lf 1335435) (lf 1335435)) (node (lf 12282388627) (lf 7822284277342989189172) (lf 12282388627) (lf 12282388627)) (node (lf 65426915254295) (lf 1153011673955860492) (lf 65426915254295) (lf 65426915254295)) (lf 1720439936224313406)) (node (node (lf 95118293049483) (lf 711654505716105244) (lf 95118293049483) (lf 95118293049483)) (node (lf 101717040857240) (lf 123159530176596) (lf 101717040857240) (lf 101717040857240)) (node (lf 15101304989) (lf 8560181045397803286550) (lf 15101304989) (lf 15101304989)) (lf 3293509)) (node (node (lf 118208171548823) (lf 1134993975837786142) (lf 118208171548823) (lf 118208171548823)) (node (lf 565315) (lf 1098968476816801819) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 8707908139066776682552) (lf 7047274535) (lf 7047274535)) (lf 3473791)) (node (node (lf 1351717) (lf 1135017065582231592) (lf 1351717) (lf 1351717)) (node (lf 128106595131529) (lf 1130537662861443182) (lf 128106595131529) (lf 128106595131529)) (lf 7986913395) (lf 138551552344104))) (node (node (node (lf 13221601413) (lf 7084261376612771282968) (lf 13221601413) (lf 13221601413)) (node (lf 16443220149) (lf 7527136373262611120182) (lf 16443220149) (lf 16443220149)) (node (lf 53332287348821) (lf 1153035863212032012) (lf 53332287348821) (lf 53332287348821)) (lf 3375389)) (node (node (lf 86871016292486) (lf 6420241642551826022428) (lf 86871016292486) (lf 86871016292486)) (node (lf 1466539) (lf 936833943771676680) (lf 1466539) (lf 1466539)) (node (lf 1843297) (lf 891802892078989348) (lf 1843297) (lf 1843297)) (lf 3490133)) (node (node (lf 12416393367) (lf 98966650126366) (lf 12416393367) (lf 12416393367)) (node (lf 125908377247941) (lf 1130531062167699512) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870068535266164902) (lf 140750642413636) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 734173611149213724)) (node (node (lf 100617059360903) (lf 9297969755648862617644) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928551661581) (lf 9076437670186895654920) (lf 59928551661581) (lf 59928551661581)) (lf 1135041812513849524) (lf 963869282075697204))) (node (node (node (lf 13355786375) (lf 6715398552731947221016) (lf 13355786375) (lf 13355786375)) (node (lf 135802102669463) (lf 138550679928886) (lf 135802102669463) (lf 135802102669463)) (node (lf 761883) (lf 9002749776382260445198) (lf 761883) (lf 761883)) (lf 3309863)) (node (node (lf 1466515) (lf 7527091322972686172188) (lf 1466515) (lf 1466515)) (node (lf 12953559221) (lf 1130512367516958732) (lf 12953559221) (lf 12953559221)) (node (lf 1990887) (lf 8560118003799113007142) (lf 1990887) (lf 1990887)) (lf 3195235)) (node (node (lf 999886538786652302) (lf 7822338308443889827870) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1035945575395639430) (lf 140754334285892) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726061) (lf 1044949469739286608) (lf 15906726061) (lf 15906726061)) (lf 963877533110681628)) (node (node (lf 3154485291) (lf 8265096202707324796972) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898132620) (lf 7305739390291907379208) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 135805122822326) (lf 963875879145463872))) (node (node (node (lf 900803497552822404) (lf 105563317338136) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 31339772715033) (lf 112163608428616) (lf 31339772715033) (lf 31339772715033)) (node (lf 2056395) (lf 8560226076996030562318) (lf 2056395) (lf 2056395)) (lf 3522869)) (node (node (lf 810733705035399300) (lf 9298077833243826683932) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 516151) (lf 1130533258372415502) (lf 516151) (lf 516151)) (node (lf 7852564517) (lf 7305793459875714990136) (lf 7852564517) (lf 7852564517)) (lf 3449251)) (node (node (lf 6509797401) (lf 11677319208) (lf 6509797401) (lf 6509797401)) (node (lf 48933166948361) (lf 1130538760359821392) (lf 48933166948361) (lf 48933166948361)) (node (lf 1958125) (lf 140753863868504) (lf 1958125) (lf 1958125)) (lf 13087522846)) (node (node (lf 1433647) (lf 8265060175009817395246) (lf 1433647) (lf 1433647)) (node (lf 16309215443) (lf 1044909887320686600) (lf 16309215443) (lf 16309215443)) (lf 2056427) (lf 14227767363))))) (node (node (node (node (node (lf 548871) (lf 15033172035) (lf 548871) (lf 548871)) (node (lf 16040452263) (lf 7896161322331974303790) (lf 16040452263) (lf 16040452263)) (node (lf 12544200349672429731908) (lf 9003056017858387312648) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 1711436585126035516)) (node (node (lf 9597722763) (lf 9298059816646293913624) (lf 9597722763) (lf 9597722763)) (node (lf 3825639465) (lf 9298113886230101524552) (lf 3825639465) (lf 3825639465)) (node (lf 8389402717) (lf 1107963581578280974) (lf 8389402717) (lf 8389402717)) (lf 3391803)) (node (node (lf 954862087519273092) (lf 8265096193911231774748) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 12953575583) (lf 1130512368188047382) (lf 12953575583) (lf 12953575583)) (node (lf 15638241445) (lf 8560181064089500958776) (lf 15638241445) (lf 15638241445)) (lf 3375485)) (node (node (lf 794649) (lf 900819985864507432) (lf 794649) (lf 794649)) (node (lf 57730333745161) (lf 138004682096728) (lf 57730333745161) (lf 57730333745161)) (lf 1958097) (lf 1008895937332641822))) (node (node (node (lf 2483101701) (lf 6420169582758764707864) (lf 2483101701) (lf 2483101701)) (node (lf 64325255864357) (lf 9298059832039456702516) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116164807) (lf 1153012773467504652) (lf 135804116164807) (lf 135804116164807)) (lf 141304157438144)) (node (node (lf 774704907278172292) (lf 7526983236581629083676) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 516139) (lf 9298167936022699835476) (lf 516139) (lf 516139)) (node (lf 14832738461) (lf 747687704002871332) (lf 14832738461) (lf 14832738461)) (lf 3408201)) (node (node (lf 118208171532435) (lf 8264916051025648255006) (lf 118208171532435) (lf 118208171532435)) (node (lf 1630403) (lf 1130517866820010022) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 7674737355146901635140) (lf 6912794663) (lf 6912794663)) (lf 711652308504789016)) (node (node (lf 88255274414891845003001860) (lf 15033172008) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1044945627757707400) (lf 140754334695542) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16577880275) (lf 963877534184423468))) (node (node (node (lf 1006706695) (lf 7895918115857467949080) (lf 1006706695) (lf 1006706695)) (node (lf 65424767508519) (lf 109963377180726) (lf 65424767508519) (lf 65424767508519)) (node (lf 5973401673) (lf 8707908114877520871436) (lf 5973401673) (lf 5973401673)) (lf 3408159)) (node (node (lf 122893) (lf 9297933718055750565916) (lf 122893) (lf 122893)) (node (lf 9224227824150015983770) (lf 1130531058946473992) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 123709958095056) (lf 8781587017975575740452) (lf 123709958095056) (lf 123709958095056)) (lf 3359067)) (node (node (lf 1286299) (lf 7527091324072197799966) (lf 1286299) (lf 1286299)) (node (lf 8412670170696942895236) (lf 140754334187576) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257865) (lf 1153055658179723332) (lf 15638257865) (lf 15638257865)) (lf 819740898585133084)) (node (node (lf 31338833174565) (lf 7822284272944942678060) (lf 31338833174565) (lf 31338833174565)) (node (lf 112713566560397) (lf 7674584199774221926408) (lf 112713566560397) (lf 112713566560397)) (lf 7986896983) (lf 864791188510081078))) (node (node (node (lf 13355901063) (lf 6715425574329711493144) (lf 13355901063) (lf 13355901063)) (node (lf 9076653869361651925158) (lf 112163071557696) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765570287955020955674) (lf 7305739393590442262542) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3457325)) (node (node (lf 12147990675) (lf 7527136358968959959068) (lf 12147990675) (lf 12147990675)) (node (lf 16980091061) (lf 1130533258238197772) (lf 16980091061) (lf 16980091061)) (node (lf 1925283) (lf 891803991590617126) (lf 1925283) (lf 1925283)) (lf 3309929)) (node (node (lf 253981) (lf 123155906297886) (lf 253981) (lf 253981)) (node (lf 40136939708425) (lf 1130534361642156102) (lf 40136939708425) (lf 40136939708425)) (node (lf 16980484269) (lf 9003056057440805912656) (lf 16980484269) (lf 16980484269)) (lf 783715955963707422)) (node (node (lf 1417261) (lf 100067235512366) (lf 1417261) (lf 1417261)) (node (lf 6510223437) (lf 882780299661443080) (lf 6510223437) (lf 6510223437)) (lf 7986815065) (lf 918844288233209928)))) (node (node (node (node (lf 1335429) (lf 16913031292) (lf 1335429) (lf 1335429)) (node (lf 1433773) (lf 7084369478396991160372) (lf 1433773) (lf 1433773)) (node (lf 12544308438262711230532) (lf 6789041407241773760524) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 9445872513900345131228)) (node (node (lf 13624270987) (lf 117657945423896) (lf 13624270987) (lf 13624270987)) (node (lf 3825541145) (lf 116561923440716) (lf 3825541145) (lf 3825541145)) (node (lf 6241820701) (lf 6789140491931134230550) (lf 6241820701) (lf 6241820701)) (lf 3375425)) (node (node (lf 84023517546408279848181778) (lf 810734797835272222) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 1581121) (lf 1130534358420930582) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 8707800052675719594040) (lf 16443547845) (lf 16443547845)) (lf 3473789)) (node (node (lf 303139) (lf 1008906378532012072) (lf 303139) (lf 303139)) (node (lf 114912455614661) (lf 1130533264412213352) (lf 114912455614661) (lf 114912455614661)) (lf 2105581) (lf 107213926793256))) (node (node (node (lf 4630814725) (lf 85772107743256) (lf 4630814725) (lf 4630814725)) (node (lf 11363716799950966136868) (lf 123157382692916) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 135804116066455) (lf 9076626823570268815372) (lf 135804116066455) (lf 135804116066455)) (lf 3547567)) (node (node (lf 7527046286980775231620) (lf 9297870667660967264284) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1564861) (lf 1130493675550572552) (lf 1564861) (lf 1564861)) (node (lf 794719) (lf 7674674287159932289060) (lf 794719) (lf 794719)) (lf 3440973)) (node (node (lf 7896026202252887867526) (lf 7895990176750040891422) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 46734412161093) (lf 1130537658029604902) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257831) (lf 1153030369411907652) (lf 15638257831) (lf 15638257831)) (lf 864774695835664408)) (node (node (lf 1026919682161262724) (lf 1008923970718318632) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13758980235) (lf 7231754255613330292744) (lf 13758980235) (lf 13758980235)) (lf 8389566549) (lf 13087653934))) (node (node (node (lf 2617368583) (lf 1008889885857480728) (lf 2617368583) (lf 2617368583)) (node (lf 93696104730989123407855638) (lf 112162400469046) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973385289) (lf 1153051256375050252) (lf 5973385289) (lf 5973385289)) (lf 3178785)) (node (node (lf 663567) (lf 95667980976156) (lf 663567) (lf 663567)) (node (lf 8389140541) (lf 1130538755527983112) (lf 8389140541) (lf 8389140541)) (node (lf 140752589652176) (lf 1044925280483475492) (lf 140752589652176) (lf 140752589652176)) (lf 3318163)) (node (node (lf 1286173) (lf 7527136360068471586846) (lf 1286173) (lf 1286173)) (node (lf 98531217821732469624815622) (lf 138001863344196) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726059) (lf 1153035867104346182) (lf 15906726059) (lf 15906726059)) (lf 900805692213452828)) (node (node (lf 57728185999399) (lf 112161729380396) (lf 57728185999399) (lf 57728185999399)) (node (lf 130306155323533) (lf 1153011673687425032) (lf 130306155323533) (lf 130306155323533)) (lf 7986667575) (lf 900825483422752832))) (node (node (node (lf 4899151881) (lf 8264952076524132401176) (lf 4899151881) (lf 4899151881)) (node (lf 9076653868811560468630) (lf 117660629778496) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056413) (lf 882783598196326414) (lf 2056413) (lf 2056413)) (lf 3457327)) (node (node (lf 14295474329) (lf 9298023790048298139676) (lf 14295474329) (lf 14295474329)) (node (lf 1564735) (lf 140754333827084) (lf 1564735) (lf 1564735)) (node (lf 7315726437) (lf 1044926379995103270) (lf 7315726437) (lf 7315726437)) (lf 3309933)) (node (node (lf 4362330137) (lf 9298113863140357341214) (lf 4362330137) (lf 4362330137)) (node (lf 57730333745223) (lf 114359611883600) (lf 57730333745223) (lf 57730333745223)) (node (lf 1957999) (lf 1153055658985029712) (lf 1957999) (lf 1957999)) (lf 864780749256523806)) (node (node (lf 11068532865973856059404) (lf 105564793733166) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14027432137) (lf 891787498916200456) (lf 14027432137) (lf 14027432137)) (lf 7852597305) (lf 963880277192015939)))) (node (node (node (node (lf 1335431) (lf 1008922871206674499) (lf 1335431) (lf 1335431)) (node (lf 3691421747) (lf 9297978767246163886132) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269653364932) (lf 8560027917512914272268) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 9335178535360133824700)) (node (node (lf 5167620109) (lf 9298113859841822457880) (lf 5167620109) (lf 5167620109)) (node (lf 106115288719513) (lf 8265096220299510841420) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101305045) (lf 7305793441184017317910) (lf 15101305045) (lf 15101305045)) (lf 3178821)) (node (node (lf 118207768879251) (lf 10603528222) (lf 118207768879251) (lf 118207768879251)) (node (lf 17248559293) (lf 1130504672546062372) (lf 17248559293) (lf 17248559293)) (node (lf 1892455) (lf 1044936275599753272) (lf 1892455) (lf 1892455)) (lf 3383707)) (node (node (lf 1368227) (lf 13422362664) (lf 1368227) (lf 1368227)) (node (lf 128106595147913) (lf 140754334580840) (lf 128106595147913) (lf 128106595147913)) (lf 1908945) (lf 1597480))) (node (node (node (lf 13221568645) (lf 9297861658262689251352) (lf 13221568645) (lf 13221568645)) (node (lf 12416622757) (lf 9298113875234985246772) (lf 12416622757) (lf 12416622757)) (node (lf 1108003719927611542) (lf 8560226075896518934540) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3326217)) (node (node (lf 96217938911371) (lf 963856087935942684) (lf 96217938911371) (lf 96217938911371)) (node (lf 1564851) (lf 882790748243132424) (lf 1564851) (lf 1564851)) (node (lf 15101321431) (lf 7674728330355460833316) (lf 15101321431) (lf 15101321431)) (lf 3391829)) (node (node (lf 3825410057) (lf 7084360459103108497438) (lf 3825410057) (lf 3825410057)) (node (lf 117111747322053) (lf 1130512370469748792) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577781959) (lf 1153035866970128452) (lf 16577781959) (lf 16577781959)) (lf 10201096216)) (node (node (lf 88859811084653856798556166) (lf 8264925065921484406828) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928820162629) (lf 8707493781512778776584) (lf 59928820162629) (lf 59928820162629)) (lf 139104664330421) (lf 13087703092))) (node (node (node (lf 9597689991) (lf 94568200896536) (lf 9597689991) (lf 9597689991)) (node (lf 101717107957911) (lf 116560447045686) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973286937) (lf 6789140487533087719438) (lf 5973286937) (lf 5973286937)) (lf 3162407)) (node (node (lf 663561) (lf 98966515908636) (lf 663561) (lf 663561)) (node (lf 4094009373) (lf 1130494775330652172) (lf 4094009373) (lf 4094009373)) (node (lf 1990885) (lf 9076897052742051069988) (lf 1990885) (lf 1990885)) (lf 3490145)) (node (node (lf 2080563215) (lf 9298023791147809767454) (lf 2080563215) (lf 2080563215)) (node (lf 963880284776317062) (lf 1130534361507938372) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 13429788191944845590604) (lf 140750776631366) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 13087506460)) (node (node (lf 57727112224777) (lf 123156845821996) (lf 57727112224777) (lf 57727112224777)) (node (lf 8707854109071898132676) (lf 8707610875103090622472) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 135805928259766) (lf 954868685058244672))) (node (node (node (lf 110511187370119) (lf 7822239225953552613400) (lf 110511187370119) (lf 110511187370119)) (node (lf 31339772813337) (lf 8265096213702441074752) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056415) (lf 891790797451083790) (lf 2056415) (lf 2056415)) (lf 3391797)) (node (node (lf 12147990661) (lf 7822338307344378200092) (lf 12147990661) (lf 12147990661)) (node (lf 532543) (lf 1130512367651176462) (lf 532543) (lf 532543)) (node (lf 7315693637) (lf 1153049059096592422) (lf 7315693637) (lf 7315693637)) (lf 3375481)) (node (node (lf 6510092319) (lf 11543085096) (lf 6510092319) (lf 6510092319)) (node (lf 57729796874309) (lf 1130533262801600592) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407344877742) (lf 140753058463832) (lf 131407344877742) (lf 131407344877742)) (lf 918821190502998046)) (node (node (lf 15906218149) (lf 8265042160611307880494) (lf 15906218149) (lf 15906218149)) (node (lf 1728595) (lf 8560226073697495678984) (lf 1728595) (lf 1728595)) (lf 1693417238545760312) (lf 13691805772)))) (node (node (node (node (lf 1597579) (lf 1135030259721961539) (lf 1597579) (lf 1597579)) (node (lf 16308953267) (lf 8265006135112823734324) (lf 16308953267) (lf 16308953267)) (node (lf 103367511432038939215151174) (lf 6789149493632830849036) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17249050849)) (node (node (lf 112710479093899) (lf 6420178592157042720796) (lf 112710479093899) (lf 112710479093899)) (node (lf 105565532881048) (lf 138552693194836) (lf 105565532881048) (lf 105565532881048)) (node (lf 14832804045) (lf 9076897045045469675542) (lf 14832804045) (lf 14832804045)) (lf 3162439)) (node (node (lf 100615582834823) (lf 6420241643651337650206) (lf 100615582834823) (lf 100615582834823)) (node (lf 581699) (lf 140754334023716) (lf 581699) (lf 581699)) (node (lf 7986864231) (lf 9003056044246666379320) (lf 7986864231) (lf 7986864231)) (lf 3506559)) (node (node (lf 29140078370853) (lf 13690830888) (lf 29140078370853) (lf 29140078370853)) (node (lf 128107132035209) (lf 1130538762373087342) (lf 128107132035209) (lf 128107132035209)) (lf 7986896947) (lf 783720904101576748))) (node (node (node (lf 1351813) (lf 7379409281792660979736) (lf 1351813) (lf 1351813)) (node (lf 16443154597) (lf 105565330604086) (lf 16443154597) (lf 16443154597)) (node (lf 48934106603593) (lf 1044912086343942156) (lf 48934106603593) (lf 48934106603593)) (lf 3391773)) (node (node (lf 95667109314694) (lf 6715389547731715719196) (lf 95667109314694) (lf 95667109314694)) (node (lf 2056371) (lf 1130517864806744072) (lf 2056371) (lf 2056371)) (node (lf 6510321753) (lf 8560181053094384680996) (lf 6510321753) (lf 6510321753)) (lf 3359063)) (node (node (lf 12416393353) (lf 7822230222052832739358) (lf 12416393353) (lf 12416393353)) (node (lf 117111747289221) (lf 1130533261190987832) (lf 117111747289221) (lf 117111747289221)) (node (lf 1908841) (lf 8707908145663846449220) (lf 1908841) (lf 1908841)) (lf 711654507528044572)) (node (node (lf 819750800901554310) (lf 7527091331768779194412) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 100344237589254090412032012) (lf 1152999579059339272) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1103514964915290292) (lf 963877534721294388))) (node (node (node (lf 10134610055) (lf 7084333434206809341976) (lf 10134610055) (lf 10134610055)) (node (lf 100617327796375) (lf 8265096208204882935862) (lf 100617327796375) (lf 100617327796375)) (node (lf 778323) (lf 9076536752677232869390) (lf 778323) (lf 778323)) (lf 3375401)) (node (node (lf 12013723795) (lf 100066027552796) (lf 12013723795) (lf 12013723795)) (node (lf 12953559197) (lf 1130517865075179532) (lf 12953559197) (lf 12953559197)) (node (lf 1892547) (lf 8707691956389057855526) (lf 1892547) (lf 1892547)) (lf 3228003)) (node (node (lf 999903581552459926) (lf 7896125284738862252062) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1646665) (lf 1130517868967493702) (lf 1646665) (lf 1646665)) (node (lf 139104127639725) (lf 1098992666073038928) (lf 139104127639725) (lf 139104127639725)) (lf 1008895937198424092)) (node (node (lf 11745468587) (lf 8265105209906579554348) (lf 11745468587) (lf 11745468587)) (node (lf 8707854107422429315212) (lf 8560117987306438590472) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1112522164304265398) (lf 963877535526600768))) (node (node (node (lf 109960357789828) (lf 8265006119719660945432) (lf 109960357789828) (lf 109960357789828)) (node (lf 3825655849) (lf 8265060189303468556360) (lf 3825655849) (lf 3825655849)) (node (lf 1663131) (lf 9076734911060837531662) (lf 1663131) (lf 1663131)) (lf 3408183)) (node (node (lf 954848893111255172) (lf 116558702215196) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 4228243487) (lf 1130534357884059662) (lf 4228243487) (lf 4228243487)) (node (lf 6778560549) (lf 882806687940509752) (lf 6778560549) (lf 6778560549)) (lf 3506553)) (node (node (lf 532509) (lf 1008901980485435432) (lf 532509) (lf 532509)) (node (lf 57729259970569) (lf 140754334384208) (lf 57729259970569) (lf 57729259970569)) (node (lf 17248936169) (lf 140753998102616) (lf 17248936169) (lf 17248936169)) (lf 954849988058832926)) (node (node (lf 61026049810471) (lf 116559910174766) (lf 61026049810471) (lf 61026049810471)) (node (lf 8929188018558074372242) (lf 1098953083654438920) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 2072701) (lf 14228676692))))) (node (node (node (node (node (lf 1106053) (lf 15033983072) (lf 1106053) (lf 1106053)) (node (lf 96218744414351) (lf 8265096203806836424750) (lf 96218744414351) (lf 96218744414351)) (node (lf 12544308438262711230546) (lf 1153049057083326472) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 14020088509751603462204)) (node (node (lf 11476770955) (lf 112160387203096) (lf 11476770955) (lf 11476770955)) (node (lf 3825639449) (lf 8265105225299742343240) (lf 3825639449) (lf 3825639449)) (node (lf 6510321693) (lf 140747018534926) (lf 6510321693) (lf 6510321693)) (lf 3440955)) (node (node (lf 1237015) (lf 9298113862040845713436) (lf 1237015) (lf 1237015)) (node (lf 12819292335) (lf 1130517865746268182) (lf 12819292335) (lf 12819292335)) (node (lf 16443613413) (lf 9002902921859335503928) (lf 16443613413) (lf 16443613413)) (lf 3391869)) (node (node (lf 6510092313) (lf 918834384642424872) (lf 6510092313) (lf 6510092313)) (node (lf 99135164195684672269221896) (lf 138005084799064) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 17248919785) (lf 1134996726899245086))) (node (node (node (lf 4630585349) (lf 6715317487938654404632) (lf 4630585349) (lf 4630585349)) (node (lf 11363464596172608782372) (lf 112162266251316) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 118211661586583) (lf 7305739392490930634764) (lf 118211661586583) (lf 118211661586583)) (lf 3187075)) (node (node (lf 918820095354028164) (lf 86871887822876) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 516123) (lf 1130480481410842632) (lf 516123) (lf 516123)) (node (lf 16980353181) (lf 8560036937906308562980) (lf 16980353181) (lf 16980353181)) (lf 3457353)) (node (node (lf 100615985488007) (lf 6715398556030482104350) (lf 100615985488007) (lf 100615985488007)) (node (lf 1663171) (lf 137999850078246) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 891820484265033796) (lf 16040927463) (lf 16040927463)) (lf 878288798956634136)) (node (node (lf 810742502000967812) (lf 16912449576) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1044949476249747592) (lf 6051162634893771505672) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 2007157) (lf 810743601377476654))) (node (node (node (lf 1543577607) (lf 8264852997332330070040) (lf 1543577607) (lf 1543577607)) (node (lf 65424633159703) (lf 7896107283534492270646) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401625) (lf 9003056020057410568204) (lf 5973401625) (lf 5973401625)) (lf 3440927)) (node (node (lf 5435940877) (lf 6715398554930970476572) (lf 5435940877) (lf 5435940877)) (node (lf 4362575925) (lf 1130533257969762312) (lf 4362575925) (lf 4362575925)) (node (lf 140752589668572) (lf 9002947946860493013028) (lf 140752589668572) (lf 140752589668572)) (lf 3391835)) (node (node (lf 1302683) (lf 7896026205547059920926) (lf 1302683) (lf 1302683)) (node (lf 8412670172895966150788) (lf 1130512371275055172) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108541542600) (lf 936857580050448454) (lf 128108541542600) (lf 128108541542600)) (lf 878301993364799516)) (node (node (lf 22542605918217) (lf 8265006130714777223212) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886871693) (lf 738665111585325064) (lf 130305886871693) (lf 130305886871693)) (lf 974935) (lf 900819985864613942))) (node (node (node (lf 13356032135) (lf 7084360455804573614104) (lf 13356032135) (lf 13356032135)) (node (lf 9076653869361651925142) (lf 7822338327135587500096) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827037) (lf 9002839848374808018958) (lf 1827037) (lf 1827037)) (lf 3506477)) (node (node (lf 14295474323) (lf 105563585773596) (lf 14295474323) (lf 14295474323)) (node (lf 12684992669) (lf 1130534357749841932) (lf 12684992669) (lf 12684992669)) (node (lf 1990851) (lf 8560181054193896308774) (lf 1990851) (lf 1990851)) (lf 3342697)) (node (node (lf 4362330141) (lf 138549069316126) (lf 4362330141) (lf 4362330141)) (node (lf 48933703852103) (lf 1130537660177088582) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906480301) (lf 9076843033735778336848) (lf 15906480301) (lf 15906480301)) (lf 810737553727979550)) (node (node (lf 59926403964965) (lf 7896026214343152943150) (lf 59926403964965) (lf 59926403964965)) (node (lf 6510223433) (lf 8560172030501967134728) (lf 6510223433) (lf 6510223433)) (lf 7986815033) (lf 13422362691)))) (node (node (node (node (lf 1597573) (lf 963886879429279828) (lf 1597573) (lf 1597573)) (node (lf 1581231) (lf 7822239241346715402292) (lf 1581231) (lf 1581231)) (node (lf 14295916741) (lf 1152999579327774732) (lf 14295916741) (lf 14295916741)) (lf 9445872513900345131196)) (node (node (lf 7453250302387237781643) (lf 123155503644696) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 94298575369917379513745432) (lf 123158993305676) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 8389369933) (lf 7305649325995941199894) (lf 8389369933) (lf 8389369933)) (lf 3408193)) (node (node (lf 84023517546408279848181766) (lf 819741997224230942) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1441187619047702584) (lf 140754333909014) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443547813) (lf 9002947957855609290808) (lf 16443547813) (lf 16443547813)) (lf 3506557)) (node (node (lf 319523) (lf 12885426216) (lf 319523) (lf 319523)) (node (lf 128106595147973) (lf 1130534363923857512) (lf 128106595147973) (lf 128106595147973)) (lf 1941713) (lf 109964249595944))) (node (node (node (lf 9463472261) (lf 7822122132363240767512) (lf 9463472261) (lf 9463472261)) (node (lf 101716973740197) (lf 138550545711156) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108007568553951430) (lf 8560172032700990390284) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3178761)) (node (node (lf 918828892453707908) (lf 864776894657396764) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1548467) (lf 747672307484549128) (lf 1548467) (lf 1548467)) (node (lf 778327) (lf 8560118002699601379364) (lf 778327) (lf 778327)) (lf 3490125)) (node (node (lf 7896026205551422750854) (lf 8264925058224903012382) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 97926681115943860034904130) (lf 1130538757541249062) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16577847527) (lf 936856480538820676) (lf 16577847527) (lf 16577847527)) (lf 878307490654584856)) (node (node (lf 8412526040113556504708) (lf 1135030259721961512) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1053954476615417994) (lf 7305541231908302716936) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 8389566517) (lf 954858784151855150))) (node (node (node (lf 4764852231) (lf 6641602569237720039448) (lf 4764852231) (lf 4764852231)) (node (lf 93696104703966975552176150) (lf 7822338321638029361206) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5973385241) (lf 1153055654421626892) (lf 5973385241) (lf 5973385241)) (lf 3178789)) (node (node (lf 106505) (lf 8264925057125391384604) (lf 106505) (lf 106505)) (node (lf 4094074925) (lf 140754333794312) (lf 4094074925) (lf 4094074925)) (node (lf 106994141370981130044981282) (lf 1098968476817227812) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375457)) (node (node (lf 10478164998020038606860) (lf 105563719991326) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 127008023060679) (lf 1044942876092203076) (lf 127008023060679) (lf 127008023060679)) (node (lf 9224444023324234301610) (lf 1044943972181147718) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 900827138327379996)) (node (node (lf 57727112241161) (lf 7896125292435443646508) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306960629957) (lf 6789149491433807593480) (lf 130306960629957) (lf 130306960629957)) (lf 135805995245751) (lf 12886237248))) (node (node (node (lf 4899282953) (lf 7084369463003828371480) (lf 4899282953) (lf 4899282953)) (node (lf 1515577) (lf 123158187999296) (lf 1515577) (lf 1515577)) (node (lf 1810587) (lf 8560172033800502018062) (lf 1810587) (lf 1810587)) (lf 3506479)) (node (node (lf 12147957893) (lf 109961632350236) (lf 12147957893) (lf 12147957893)) (node (lf 4362592311) (lf 1130494775464869902) (lf 4362592311) (lf 4362592311)) (node (lf 7047258181) (lf 1107976775717814310) (lf 7047258181) (lf 7047258181)) (lf 3285391)) (node (node (lf 6509813785) (lf 8265105202209998159902) (lf 6509813785) (lf 6509813785)) (node (lf 48933166964745) (lf 138002668650576) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449960495) (lf 1153056758496673872) (lf 7449960495) (lf 7449960495)) (lf 864777994370547742)) (node (node (lf 11068532865973856010252) (lf 8265006131814288850990) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15101206733) (lf 8560181037701221892104) (lf 15101206733) (lf 15101206733)) (lf 7852466233) (lf 1135017065582231619)))) (node (node (node (node (lf 1597575) (lf 1135023665269669972) (lf 1597575) (lf 1597575)) (node (lf 92487031301390908245950482) (lf 7527136372163099492404) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1761367) (lf 9002749775282748817420) (lf 1761367) (lf 1761367)) (lf 210014640521278)) (node (node (lf 5167751181) (lf 8265105198911463276568) (lf 5167751181) (lf 5167751181)) (node (lf 106115288703129) (lf 9298113888429124780108) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101305037) (lf 8560172038198548529174) (lf 15101305037) (lf 15101305037)) (lf 3195205)) (node (node (lf 87421443301511) (lf 963857187447570462) (lf 87421443301511) (lf 87421443301511)) (node (lf 17248559289) (lf 137999715860516) (lf 17248559289) (lf 17248559289)) (node (lf 7449944167) (lf 1098979471933505592) (lf 7449944167) (lf 7449944167)) (lf 3408255)) (node (node (lf 1400995) (lf 954873077803057192) (lf 1400995) (lf 1400995)) (node (lf 128107132035269) (lf 1130537662727225452) (lf 128107132035269) (lf 128107132035269)) (lf 2105553) (lf 117653516083240))) (node (node (node (lf 1155205) (lf 6420178589958019465240) (lf 1155205) (lf 1155205)) (node (lf 134702591025317) (lf 8265105214304626065460) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108007568553853078) (lf 8707800028486463782924) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3162391)) (node (node (lf 96217938911367) (lf 1008892084880736284) (lf 96217938911367) (lf 96217938911367)) (node (lf 1564843) (lf 1130511267736879112) (lf 1564843) (lf 1564843)) (node (lf 15101321375) (lf 8560172045895129923620) (lf 15101321375) (lf 15101321375)) (lf 3424597)) (node (node (lf 48932092846089) (lf 7379508364282998194206) (lf 48932092846089) (lf 48932092846089)) (node (lf 125907840344261) (lf 1130517868027969592) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577781927) (lf 1044942872669519940) (lf 16577781927) (lf 16577781927)) (lf 13087473688)) (node (node (lf 88859811120682653817520134) (lf 7084360466799689891884) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388872717) (lf 9076428662987640897544) (lf 44535388872717) (lf 44535388872717)) (lf 1135041812513980628) (lf 954862087988478004))) (node (node (node (lf 10134560903) (lf 7822194189957278826520) (lf 10134560903) (lf 10134560903)) (node (lf 101717107859607) (lf 117659958689846) (lf 101717107859607) (lf 101717107859607)) (node (lf 778333) (lf 7305649321597894688782) (lf 778333) (lf 778333)) (lf 3211559)) (node (node (lf 3422740499) (lf 8264952078723155656732) (lf 3422740499) (lf 3422740499)) (node (lf 8389107757) (lf 1130504670935449612) (lf 8389107757) (lf 8389107757)) (node (lf 1876163) (lf 1153055656032239652) (lf 1876163) (lf 1876163)) (lf 3514795)) (node (node (lf 86441664369572064459407374) (lf 109961766567966) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1035937878814244998) (lf 1130537660042870852) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13429720636300764741676) (lf 9076843028238220197958) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 954848888547205148)) (node (node (lf 57728185999369) (lf 138550008840236) (lf 57728185999369) (lf 57728185999369)) (node (lf 8117504253868195217548) (lf 9002758780282980319240) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 135805928128694) (lf 954868679756505152))) (node (node (node (lf 110511187370117) (lf 8264961083723387158552) (lf 110511187370117) (lf 110511187370117)) (node (lf 3825655861) (lf 9298113881832055013440) (lf 3825655861) (lf 3825655861)) (node (lf 1728715) (lf 8560181040999756775438) (lf 1728715) (lf 1728715)) (lf 3424565)) (node (node (lf 14295474309) (lf 7896125283639350624284) (lf 14295474309) (lf 14295474309)) (node (lf 4228309039) (lf 1130517865209397262) (lf 4228309039) (lf 4228309039)) (node (lf 7315693605) (lf 9076897053841562697766) (lf 7315693605) (lf 7315693605)) (lf 3408249)) (node (node (lf 237593) (lf 1008900880973791272) (lf 237593) (lf 237593)) (node (lf 44535120437257) (lf 1130534362313244752) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960233) (lf 1099008059235991640) (lf 16040960233) (lf 16040960233)) (lf 10940039198)) (node (node (lf 15906218125) (lf 112161863598126) (lf 15906218125) (lf 15906218125)) (node (lf 5839167571) (lf 9076734907762302648328) (lf 5839167571) (lf 5839167571)) (lf 2072827) (lf 954875276826345507)))) (node (node (node (node (lf 1335443) (lf 5829873772398985314328) (lf 1335443) (lf 1335443)) (node (lf 8929043885775664726162) (lf 9298023803242437673012) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103366625961301253300994070) (lf 7674593209172499939340) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 17249050817)) (node (node (lf 95118293049477) (lf 6641539521041959993372) (lf 95118293049477) (lf 95118293049477)) (node (lf 516157) (lf 123159664394326) (lf 516157) (lf 516157)) (node (lf 16980353237) (lf 6789149506826970382372) (lf 16980353237) (lf 16980353237)) (lf 3211591)) (node (node (lf 118207768879239) (lf 6641602572536254922782) (lf 118207768879239) (lf 118207768879239)) (node (lf 614467) (lf 1130504672680280102) (lf 614467) (lf 614467)) (node (lf 7449927751) (lf 9076843020541638803512) (lf 7449927751) (lf 7449927751)) (lf 3539327)) (node (node (lf 55528357437477) (lf 954875276826345512) (lf 55528357437477) (lf 55528357437477)) (node (lf 1044949476249747652) (lf 1130538762775740532) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 16577896691) (lf 900827139401121836))) (node (node (node (lf 1613957) (lf 7526983234382605828120) (lf 1613957) (lf 1613957)) (node (lf 9002857885867424759972) (lf 7822284278442500816950) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973401685) (lf 1098955282677694476) (lf 5973401685) (lf 5973401685)) (lf 3440925)) (node (node (lf 95668115988618) (lf 94568469331996) (lf 95668115988618) (lf 95668115988618)) (node (lf 1400987) (lf 85221278679048) (lf 1400987) (lf 1400987)) (node (lf 6510288977) (lf 9002902910864219226148) (lf 6510288977) (lf 6510288977)) (lf 3408215)) (node (node (lf 101165338640520) (lf 7896017198347805163550) (lf 101165338640520) (lf 101165338640520)) (node (lf 8412670172896167502018) (lf 1130534360702631992) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258185) (lf 9003056050843736145988) (lf 7047258185) (lf 7047258185)) (lf 878288799225069596)) (node (node (lf 1035927981531652258) (lf 100067101294636) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 100344827939109294114947084) (lf 6125057697579801018376) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 9298262528114529304756) (lf 1008905279020490804))) (node (node (node (lf 11208351879) (lf 95667712540696) (lf 11208351879) (lf 11208351879)) (node (lf 105015642742935) (lf 8265105215404137693238) (lf 105015642742935) (lf 105015642742935)) (node (lf 778315) (lf 1153011674090078222) (lf 778315) (lf 778315)) (lf 3375405)) (node (node (lf 10537345171) (lf 7896026204447548293148) (lf 10537345171) (lf 10537345171)) (node (lf 16980123837) (lf 85221547114508) (lf 16980123837) (lf 16980123837)) (node (lf 1892515) (lf 9076626837863919976486) (lf 1892515) (lf 1892515)) (lf 3260771)) (node (node (lf 999903581552459918) (lf 8265060166213724373022) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 44535120453701) (lf 138001997561926) (lf 44535120453701) (lf 44535120453701)) (node (lf 16980484325) (lf 1107999865461997648) (lf 16980484325) (lf 16980484325)) (lf 1134992876326379548)) (node (node (lf 11745452171) (lf 9298167914032467279916) (lf 11745452171) (lf 11745452171)) (node (lf 8707854109071898083468) (lf 8707691939896383438856) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7986913385) (lf 1135012667535679552))) (node (node (node (lf 900803497552822404) (lf 9298023787849274884120) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3825655833) (lf 9298077857433082495048) (lf 3825655833) (lf 3825655833)) (node (lf 9224371956932425629850) (lf 1153035863346249742) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3424567)) (node (node (lf 954862087519273106) (lf 117658213859356) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 516143) (lf 1130537656418992142) (lf 516143) (lf 516143)) (node (lf 15906709733) (lf 8560172056890246201400) (lf 15906709733) (lf 15906709733)) (lf 3539321)) (node (node (lf 794653) (lf 819754091852234792) (lf 794653) (lf 794653)) (node (lf 57730333810761) (lf 127553751547992) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040927441) (lf 9076897090125446414440) (lf 16040927441) (lf 16040927441)) (lf 954870333990141982)) (node (node (lf 61026049777679) (lf 117659421818926) (lf 61026049777679) (lf 61026049777679)) (node (lf 1744981) (lf 1107960283043397640) (lf 1744981) (lf 1744981)) (lf 1711436585663037532) (lf 14362001475))))))
set_option maxRecDepth 524288 in
private def p20124 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17ac6648cc70b3e39a4651851b009218cc648825b0bb236ac29a8cc5197238ec62c805d1ba518ce66185e5199217ac6638e6919460124099863300e6009c7228cb48c67330c7348ca30a3618d4319868b0d9a1a8c32d8e310482176429a8cb9063a39aa734c53704b21762208ce691981103e208840e9cb30c6c19941b7831e06da725c18f0a36396271dc18f1c9607fc71d46098a0e1822734ce691985399e0ca8e66943f330c0ca8a1f04b217946644e6b88320d32734c5f119591b0623286c10df61b22733c257143d3996030835a9c8b167c2868e449c8714dc7214e4d88523932731c32500ca10b41ac4357864a016c1ab46838e2a1a0c1554e618a52151c26a85d49c9f017c7274e5f8b3e175272ec3250a560e541ab4e5b832a287a03fc13900fd37f60188078868b0c8c1a246378e0218da661cdfd1985396612181b687a30c8c01d83d09caf15242ab4e55841e02f2729c2031ba9394612a82c49c6f38dc3504e4f819231621e8c3d306850f161e883c508fd3936212847e9c97147c1a54e49824204fa723c5a305891b6e38186db099d070e0ca81c2871f14ac1c785030a8d391620982390b7937f62c98cca8a47063c02485231bf9390e12c81c29c830c6c01383329ba704ec6e946098b3e18242db442b885611fa21bc027086d38fe2cf85d29c7b063c29281b69baf14b46eb4e3b8d4238dc0da46e7839e146c09980730c6a1a2c37385429c73371434f4e378d9a196a27cc47307a910de18d84f908020cca21ac43508e210da6dcc0671b7138d61fc84328cab0c8c32a4e338be217ac6568239198d09ae366863284d309a415a826a9c63063c28d8051036d0d4e19283528c731bbc31c4e2f80c20d5a716c4951b8712d42624a1f80ce370a4ddc11b097210ca4dbc9bb143e0b5c4db49bb859a0b1c16489ba9c5700bc03c8011015138a60c98039034d170624a84c48b77170426a85ba85c7006404e82e29c4f18742644e25891e025c6f1855303da388e38686658de2199253bc5af0b6229da710c511035d103e207847e9c3b387470fc177030a240270ec82d02fe223a70dc085014930de2cf85b88edb025c61b472b8eda1cac0b887228edb05ac0c1876c9c330c1c1314e17831238560c2887a9a1f0614685c173108134266848c3f0bda30f2684c5f10bde311a0d1cd091aca356c2f78d0a8053063401481e9034534266878d5d0bda3422687c5f10bd6343a709c0d90201384604280bc9c1f021405c4e0d810a02a22edc5f70c49175e2eb84db0bb5382e0b5894e90670c8c24a8497068d13366ef88328997133423384ca9c13093438c867f8df619fa423c3230a1a104c1a3483390fa20cc0b2884690fb05ac0bb88aa9077382443e818902e620ea43ece09108e05c443e4e0982d606140c189529c0f17542e982610861381612d843082a305140a84ddd9bba20a60c4818502fe20a2701c4b70989207e701818302e205f440f4e039c0620a40b2883a9c0705ac0bb88a29c0302140534dff810a02ea6fec245036d37ee00a84ea9bf314941a5c31d069535e66bc85ed0bd634626bccd210be235e261cc0d5187137de18e8053069937d610c82c48bc7178c2f08d149be7030437047138e261c543594df188061c2c35bc6fb0d6d169627585f90b4a11fa6f7c2f1061d1be638585f30c5318a437c45ff890a17fa198c31b066137b6380869c9bd706340d14de78bf2379a6f4c31b09de0dd41984de78b4211fa07ec0d901f902be08d84b902c102ae0558009015d36461848d909bcb127419a83d69bc70b5c2a9860482bb051c0ae4de19b76191a6efc18502fe05cc40f4ddd9bba20cc0be887c9bbb05dc0c188ea8c27128c30941058bee1844309859f0a0e13aa07fc0ff00160412041c1930066143c11b81ac8103020c00380809bb700fc1a043c181120f040544dd99b0a1b3a6ebc19504ae070a6eac1950a5a070210ec21d0589359e24e83da9a23359c6848d0b0bca34426b3cdd51ab617a46b34dd58be2179c6af4dd381b204b2340c6ef0d01374628483cf068d373e288804106851a6e366869a8ca31c0c32845d98b3e17626e6c52b1b91372e06d82c4811f052c0474355864a0d526e4c32506ad36e6192853906ad190e1f584c481ef126c32140e781ee039c01140f181c603c4011435b864a0d6a6dbc1451b711bae0a28db68cf71bcc375462d8c5a19ea6e3c5f70c25371638186969b8714e40e14dc18dd61bcc34c46bd8e2a1af2330c7090cc136fe38386d09b7b1af438a87048d871b5c3614dbb8c521b026d8c1451b6136e62528db785ba0542051c4a5014536c62538db09b6b1a5c38186e29b6705f44774db185d605426d7c5af05a6180a6d6c4d10ba936ae29785d49b5305944ab4da78c2e36966c287049b47065c0cc82c48c7b1c2431e4da19b2e0c3a0afc0b702bd367e34786758e1219d26cec327065211fa6cdc43f07ee101a6ccc3f708410b8610c81dd05c20b126cbc7070d1d0b8e0a882e30201365610a824c9b27124c3014d91828e04640ae46558a1a0d12060c7010ca902fe05f80110181363e0b88a608db31c7c18786938c5a1a4a313c6270db2133a336c6f10cd9363625986188cd31c543344d8b81b2008a6c4c14702bd1c1e38487069b0f1c74325c6d70c95361638a871281470514051864385ce0542315c62b0c85) (ReplayFast.packedGroup 6 0x3bbe33b82289ddb0b3c0ce828504593bae28581aa9b0f18846e3461b8216186c6c381569dd322040b5895683df0b3c10a8273033a089c76c81ee8d0b142c0d4424983620be40a182ab0d0a19fc33682489dcf06c41004ee5892a3a521dfc3bf08be1302771c62b029d3b86240844b098119ce0d4850f0a161852231c22b0ce619e434186bb08c6101a303c553091e181a76fc2eb1b8d3b762478de28783157c1e08de68dff0b2437f868f061e0a941518edb83da08ac76cc6770cc51bfe33086750dfd3b5e151822a9dab0fdc21f84209da712d426446ff83da0aa4115462d8c5a1bfa765cecb12ad158635b8406837706ec70c455b8ac2156c2754ed185ea3ad62578eb49d9f0bd430b4ecd895a3a62765c2111b1d3b261fb843f0b8e101c38986169d8f12c46c28ec586023ad26d3cda718b13abe1748eae9d8711cc1ed4ec18a120d1275fc2cd1b42180a75ec4b31d313a4e24585f31d26180a75dc0f7006e026c06f8022849b0be4258810b0b96055c126867f0c8d3abe24c8eae9d73165c2624eaf8c3a3aba75bcda11d553ad62e38616849309240aa82009d631c2c30146df82e61b7a64ec3f908612a262d885f2849706c41254a4b8b76292c7588d830b8e17245234a4b949628945448a850b92042c2d88c9c9d6733241ed4eb18b5a16bc5104eaf8aca371a756c70f0d9213022ffce990b5a1c5c38385fe9d57122c6d74ea9896e3642753c53506a5379e6f385bc9d4b1c5c3838dae9d47122c2d6860298b316b462c4ea19b4a180a74fc5f31d3b18a438c46898d121c72201c6b708053a6e2e686169d330bec2e486169d2f08543414e95896a131a749c6290e151b0e361871c9d2314d41ab4e8f8a1e06a2746c03d034d31362a98c4c9d1714140d44e8989361baa743c49b02a13a16181829506313a0e2828e81806606aa660c3951981362e02e8d8a88171b14359840a9cff090c0aa890e9cfb144402081aa9cdf14447374e69807a39a22d1c4b91b11087e2d1821e9cf700ec1a04e798a2201041a34e77832e0b1273ac02700e539ce27084d30b79393e01e823d1c9d39c611b81ac9cdf01041a24e6d83fe0f7a6f5c4fd066237ac1d881e51c1939ae28183970d99331601f8cc48d9b00ec3664e698a0a398e11a81ac89f7089427d4dcd80ca373227dc4fb0349397629c81c09ca71adc2324e4f8a1e06b2725c467086539162688dc888e314140d5442b88e21312213c4270855390e28881ac9c7b00d41cc807c9c7707cc0d54e398066069a71bc05b1cb938ce09e80789c6300c403e43df8a36073c0da43d987b211ac1ef487d90fa1bca717c88d02de258a2a6c2c503e307c42a68e069c4b14dc0e04413882608fa0f0c1e109d5182e30585ba9c43104c1a34e07810e065a6f4c3b51bd137e612a812c8d2f014434b4df3892e0f52379c02b0de5376e156826c9baf140c1a14dd18a52151a6e7c30502b136d64ff810b13c936ae02c807c9b2700bc03e4ccb9c720d32664c4730989331e25b815a998b104c32a4cc380b60d52660c05b0db932361d6808e91e30554646487d9b6a1c2238ac51906951c2627785428df738dc02946f3876e37a2378c50906851bbe25b8d888dcf081429981c08dbf059447843598a720d6236ec52b06b11b5e29b8e068dab0b5c71246cd86461b9a2f1c5df0bc51b2e0c2887c834306340d041a5831a06920a7c141029d0cbe18d832e82af050c0ab41b9831e06e20d9c18f03650d3618e834c836b063c0da415f8616057a344c6d70d111b2636b86d48d771b5c35d46af8dae1aba354c6d70d511a8636686a08d4f1bc435346778df619da343c7090d0d19c638486708d571c2435546c58e2a1b1210bc6ef042d1ac637986b0899f1b7c26746c78dba133a232c6c908c91b1636284648d131b2c23246878d8e1192155c68705551a1634482aa8ce31a1415542178ce2085a65cc49b1c05014e0298e3c996b0c947174cad83263882014c4f70051328e0298df8815f051c05746138bee184a648c3231bb5078e1918dd081ef051407b4197832e078a0e0c195038106fe0ca81be875f0c9c1d741af832606ba0d6c193035906a60c981a88357064c0d541bd832a06f21a0c32306810d1e19183468a9f17ec2a746118bee1842307c5f70c1d18362fb860c86b30c941ac421f8332087a1fec32907f9069e0c981a682b7051c0ad4161828e05820acc14702b118562fb861498b30b646c9434386460d0a19fc323067d2f1629a8e62943f018c6eb470380be394a380c3231b9d1b9e1e583428d6b008c26e81c088230444011433380b2065410181c0853b104414e813d06651a8e29a8dc88d3f03ec00c80a4853b330466185f11c6632b414e8cca87a314241e842e1860e0b8234ec0590c690a7618b829c8d2f0734725468b9be6150a23bc47708710cce6618bc50666073c6518e4f19862f1419981cf1946075c65686351992179466042e3894a0b8a31ac1951c850cce5e28cc306660e1466046338da2176638486b486672f143198ca3009218cc6518333082217646608bc5198617942f58cc9198e10b46488e45196a13bc01386e68c670ccc2088a1f19810cce20885d9082e33045e28cc319720c7428c804b069a1a7c34e87030e021a5c31785eb198e330c2f28cc91c8a32d4277802700e6113c19945d9882233045e28cc30bca)) (q (ReplayFast.packedGroup 6 0x6744c84fb38282050c45548eb91d605f40b888aa91d723ac0b28952850328b414089a49b2f365c6f74fb18216332a7d7c11f00aa04fa7a3c4b91e8d3eb62d68a329d1f3a3c342860e9f57080c786422b858e08aa7d4c2c7059226e27d3c23d1d25169629a85a4857f11cc15f4fa58c8a3e8e0ed82cf0ce13e8611e81009f3f006c00a80b89f3b172c21f85f29f2b006400980bc9d2f16c45524e0985ee3a5a520ce09044d043e0878f951439043e14182771481043610a82288007043c001810c9f3704246654eef8a3606da155ceef05553e6629584ea9f2f0fdc2024f9584f2284a095c30902553e4e2cf8f0f0ba9382633b82aa8d3f00dc34f42238552088c0f54ccb85f617347048ae0979f3c3408c8bcf199506b628281ac9f23369475a4f4987da3d227c7c4d10b71390e0208e429f1b002c00980789f170e4c2184f8985ca3dec18c4f6b8b923daa7c3cd851d9d3e16008800701513e0e00e800f014932367868203199518060ef809d1919079e0f386008377049c0dd4207840e38627c0c1270246008a7bfc5c918593df600380bc9ef708e41ac4f7980123cda7bbc5a90c4d3dd62cf8dad0b6d1b0e361841c889f17242274f1984323c627b9c2d71d45065e0cb82c48ae7076c2b944a38946158c30a4f7183b607aa7aec61f0631388e1828d888c0f12741ea457385ae181c7118572825712e4095816097a714d42ea44218b960fdc21f810b08412f3e7ae8266977f2f3c5df81d317a507de2538db103ee185208ec11d03753dbe1828318851b09f414688769edb00440de408f88e6026c0474f6b8b8e297a7b4c36317d53d9e10c82629ecb057402e8d889ec71c146c28ae09ec338440ac4dc1897237027afc5b7047d01ee017807a9ebb14dc02f81c09eb714a42ea4f5980aa38427abc2ff1d693d5602b812c849f19fc1274e2580b238927a9c059038536662208d989ea3001c0de4f4f8aa207b2309c5630c253b0e08f8351086910462338ec2822f045c2084f4580aa01f2129c2010552094a749c0b71e89113e2d6844f1d2537066c480851e6d155e6e085569e9b039407a80229e9716341ed4f49866a0f627a3c12902b90afe1d68f3683c30aec15882bf03c13d1605a80229e8708fc01e81aa811b023404283d6832f0eac1d681969e8300ec1d44f3d9e7a05420f0cda303c20b1279fc03908e13cf601b80a89e77054401b8e0c9e730c8c192839e9e6f05746c4805d01793cd601d83469e5700640964f2980b206f2250c33507a908be11782c481cf128407345738aa615ca78cc309058938ee01c8e3a8ae7025c0f645718ae215cc275425186c60942733c51b1ccd39b61b78f188bff12b42ff487d86ea21f2171c00905c537e62558f2a842f012473640dd81ba37e20c8c191042d3a6e2598e9a95c30bec57041a98a1e06a221bc37b086d181e16b86069dbf0c143774d799af2177c2f385e51a2d057e0a3815e846308c47944e218a1a38824fac2df13e90d662538ede80cf019c1ac4cad808232b2799c3051e113cc625b84c69e5f054411e80a881cf054404280e69d370c0430b4ae1895e3a6a56fcae115be11fa796c4b70c461322795c43b1b31332e08c830904c50f3e6c486de87870b34751434d87860f3c23f4251804e13bc28c825100e618c43178dc51bda396421f834c84a3146401384ef089e111c6658e58849f0944151824e9e53036c10f43df80920f7a710c03f1c411a2e11085ba836b1a2c0da4dfb802e37ea1e4c4ef06610e361c683c90e0107e601c81f88f0b010477541f98a1607e40d5475d8eba05943c24f27872201f26dac1ff1b6a24aa792c0331dd707d47754e718a1e39c2791c1c51e43090c4874f1f805e029a237c47d028a11bc0a580ab014a00ec1ea4975933a22c404c89749e3b018c12b81bc82c73c744a7816310f53c760bc81671081399e27681cf0a8539760338e5c86b7019c29c8e6706b618d42194f1b8a1200d41cc8f1a835f00f40d7434d80960d3212cc2590ba93c6e1e483429e33012c0e8813700e53c5e122897e9e2b17240db4f0583123c120d4c237035108f601b8db0825304940948022835f08f40d74f138abe15642754f11861212e4095815c9e1f136c26885bc9e1b0c2408c81589e1712e408d815a9e1312e408d815c9e0f0c2409381589e0b05fc0b988a29e0734c45fa83651a913bf61bb8375180d3ba669a8be90706350a76fc2eb0c213b2e2538ede9d8b129c17586110b1a185274ec6771dd906be28781ae9bc7120c7568de29b5312c47624d8f823e04fa478c8f118a92a2630b8e9d05062a226c3c6bf0e0e316236fc6df1b1e255a542c2eb1b620f343094a4b8b5e16c454246df8dbe0b746d446df8dbe36a24fac4991b0d1b7e76589571dd21b7c076849b01d6292c09d8295062e131c26584b513e9292e3118a4b14fb0fbc2654a4b8c463a1424d80e901be3a24054801100fa04fc74a812e849b085413b80b3049927d62eb858f1dee292a36fcefd0dbe03b40b989991506083c4fa8a7d03b603ac51182cf033a16c47768ed99db207aa780c537037d3bfe2428dae9dfb05cc4e54efb83b61b5253ec091012e36dc53e4ef985be188474246698cd2197a6d4cda911dd3bde16f8dc68c3712cc18085cd0c353bd616d829706313bce02f81bc9de316bc2f945618ac21c2a6c6c3011b19) (q (ReplayFast.packedGroup 6 0x2c945838db516ed196616082b9041211d40b08b2115e62c0c6da8b548c733c54380428fa0221b1a0dcc043000a06e4282851120222d820dcc0051e4a010c019835d08f611b40d581f307b61c048088b610b262daa021c35d0102001402181b90b2a2d820dcd03700ae0014582805916460ae415e81b904de073412182631311010e81b813104420ae402a847500ae058402c82bd00860db40dc826f04c62c9c5848243039a1a5c48786590d0205c414741b9800a08d480c4043a06e015402b80590086165457c8b29161640e40fd81b90a4b08d459d41b98a4a04c412181b90cb218e40aa8fad170140e62c28b0b16522be415c847502c22e3c0ff8155125540de019835d00f91b1e5a8835f16e500161ae86c7193e001278ac47b08da1e147ff83da8d8f1b1c7cc904316a211d4192819308da17ec23d82c30a2216945c98b811c9e17845c846c7a0860e145a686c71ce3177c80686e99f3e2e1a363c475064a064c23685fb08f60b0c288853f8b4a2e221c6c5e70bbe2ccc7cf8b56800b3e64562853f1f322b1481c838d20862adc2798475064a064c23685fb08f60b0c28885a5159a14e4558835d0a2a3e6456290470dd203042a080051e290e360c99043156e144429c8ab1031e13cc2988ac908ea0c9423685fb08f60b0c2d28acd0a2a0d740208f99158a40dc55e838d208e2b1c33d85490d8e166c5658e710bce2aca823c4f30a622b2438083b11cfa07941c68e57158d410e821837d06ba0de464f8ac0a08b17b459b50439f324104562835d193d3e660c985051f3141061bd8b80a05340a481fcb410bd62ce26f4c0271bd114e62fd85f9064a14e281ec5e917012cbe59383250bf611ec161847508da064c2f28b2f0b4a143c2f58b2c97a717e45e9503b9f3e2b2a81ccabd206f0dfc560503596ae17ac5a64f9f8bf217dc7cf50338bf217dc5b485df16ce3e7e11b8f9ea063171c5d246fb8df637da7ccc5fb0bf20c947cc502f876240b601c81f31c1940ae2fd847b058611d42368b59168e0c942d250298be2409e2f68b86a04b0eec1984e7586fa39d2811c37106fa2d1a810cb8106e22b0280fcb5b06ca2b3a3e5c5c70f95407680e8ac116be0d945a6501da03a2adc1b78b46a03b0d841bd8ab89eb717e47ad5017a02e2d341ba8b6ea03710c42eb501996720db459a501786f20dfc5a4501596f6179c59b48eb9e0a23aa809cb450bce2e92804cb4320114046808836906ea2d1a808cb5d06c62d22804d0091671403e807836306da2d32807cb5f06f22d1a2edc4c50bb540362f385e5167113ce2fd85f903260c8c28884ea865f13cc20083b5065d402e2f68b96968717c42f28b42a013179c5c44e7996c22d441b28ac487d739bc1f58e789ff30b7c7fc4bd180b22f421a5cef5020500061af83b509ea0d2c0008330a00f08d471441b58a3606d2802c15d0dbd400e25b830502b93eb620c80029cb3009c27a8e58922324447d6407f80ae00c403f5001a0022fc4696837b1aa940068008c0106ca34ea800c36106de2fa27ffc1f31cf93cfe0f98f3e9bef14946fb4ffd896a32727fdc0590381183e16f860e9e8f0c147a34ff98c4218427cdc2151f353fde16f861f0c253fd629583529fe70b1c7f8c2831f85158675585b30ac1055e180815683ef0ba40fb442189621082128c04b04a139b60128e6c85c705141714fc585f23f127f7c2dd1edd37ae24a8f30805b00b46f54ec9895e3b22544c2f515113fb65f2837517f53fae3838fe69fd3331411f4fe785ae180a35ac1950d6914362868346977703540668bba994f2fdc0648c7c97b7004400380a48a7314e427543d387a6329a5eccbd906c62f6a7f2ccff06ca34127f1cfd71fb32f947ec8bfa9d9f12b47674fe1856a0ab411f472f83121cba7efc4a70c293f761be8d2e9e33051c78c4fdb8652139c26e85d508713f5e7eb8d3706ca353a7ecc36317d93f5e1b8837d1a4d3f56285856a9e87129c6d880851e5d16de7a184db0b6d3f4e2808505047d3f360c2817f10413d9e28183448d7708e425146918d761a4247ac4870906120447a4f358b92237a3fcc48309021fe2676c17f02e6226a66dc4a507a923ee2428487090623ea666c18902fe22ba657cd471ab60dc45f94ca78a123cd2652c2cb05920b34462423388a608ca64fc05b17a300cc03e4893812e024c45242338886112c449422f846608ba5e4c17f11b12f0609c815c977f2f245e88bc1039207545df4bd19792075c0e68bbe97832f040e78c9e97932f245e881c503a22efa5e8ccdb038e2f725e4ccaf194e072c5e44bc7999a2f1c0e481d517a12f1e5e381cf194933366668bfb038e33b2539c443089629ca02ec05d00be3d9a0ccc19303323f327e8c44b12d93f3e2a085f49f9b13a426c8f5e922306240b9891084970bdc1254fcb890a120c2408a969f9312ec41d4f2b80223caa397c1850e5d3f1e009800702053f16258810b02ad3f0e17a86d91d693f0627384d70b791a1673e86851c520f627dfc2151f453ef60b889409f5b26440b88918996306746584f9f8a1e16e274bcf9f1d2e28e27cfc5af1f5932266438c890be231a205ccf9f017213aa61dcc3b17f2034c5dc4c3b81aa033c61d4f7d80123df205dc009000e02ea7ddc03300f102e66fd801d01713ee646b817d14393ede13b8d229f4f037c7d38f0c9f6b) (ReplayFast.packedGroup 6 0x401a1f4c0270a2e13b40028b3503ae1c2437186e51b8a09ac01583c915b60ec48168af5008a04d473a4083800209445af80830be22cd2041c001010617ac5b3438d806615b400282c105722f447a28b2315ea08240ff89f286b711d423c835a86670004199858f16c50cce7cc83330b1e2e32199c58f170617ac7278b9684a30e4c64f4235871a40aa01cc00116ba3e645b9803900022d747cc8b73064a17ec23d82c308ea11b40c9850f0b4a3e7c80a41a98bf617dc7ea403996f217ac5b7400184a21964000852500720ccc5b981a916f207d41f48e8d046a41121f4c1e50a4a094401c833316e613bc0028b7507d22ddc2a481f315ba0eec28fc55700550fa601c825107d207cc56e43e9807209441998b7300020d242fd8205164a073c55e8715018a2bda0d4c4ef000a17ec28781f51c762dd456e83bb00561a6433d81a903ca395c5bb8205164a073c0e683e88353143c0d581a900662cdc0eb8abc87d32af40418b368667094401c85230a0a00e42928251000a17ec2fc819316ea0ccc5bb851f0a920fa427585290a5a2dec59285331e7e2b72299c18f09ea0c7401586951bda189c2e28df687d300e41288b750a4a141432c8e3b15ba0eec3fa4333807209442be8b7c807300e42c080390b060ccc01c800104a219641a485fb040a2e5406683e9205a2b540e78715154d0fa65778ad1039a07cc8038af0866700e42c18b950bf600e41028525018e1bcc6e286e30665081610285330ae90cce29284ef0a3209441a4800516021c5438041f98cb207d201cc2510cb207d412886590a4a0d240fc80050bee166401c84d11c760ccc5c68ae5076e1bcc53d869907461ac401983e9035612ec10886248667149412886590692001419940398a4a094432c8349000a00e4199c3b5073e29ea01cc52504a219641a48005171a00e457283b70de629ec34a83a31bda00f46518afb06662caa01cc2510cb200e40f98e0d019a2bea2b3c593173107e628280050bf617e40c98973076a0edc2b381f9130d149631a8b510a4a2d4c2c38b5a8a4b18d45a8850504a22d2432c80050bf617e40c9852512e729ec3fa854509d518d61288b49000218d4579838d16b2031c56c8e3b0a1e2d5c2f68b3312e6096455b81cf164107d62fd85f70a1607d24b9c083206918d600084750c6a2ccc0eb81cd156e2c8402a82031f763ca46c880be8c6b14f4000825106921c5455b81cf1642017c31a89968e2b00cc02a839f00f9013e2ba8b54807b013c38a40018002266c56c81f916a600f4128865903e62b7c4b9499b800200f41288b490cb23bac5a983b91339265e1c68b588a4b0ee471d8ad883eb07d42b540019c9e11e423684151c9e094432c8349000a17dc0008b790a4a266c56e8a4b0746265a525ce4f16f217dc2918a4b16e9266e12881f912e62dd24cbc9970b5a266a4b9c2510cb20d2400285f71c7607cc28283a31336264c2a989728a4b000401e82510cb2149456e8b0583e62b7e0d38e2b01d602aa292c00104a219642928b751c9e2de42fb8a4b8776268c2d6899e805700ac81245259c9e2de428586c7166e148c2f68b728a47161c5be400180020ed41db85250a45261e2c38aec8acf38ec5724525807a141471d8eeb15c9148e1db83b51c9e148c2928e4f03f22cf48058b8c8a4b2b5c57485ed15c5148e7278251069200142fb86c7046a142c5cb8523160900061288659069200144c9899f000239a4291cb030745000612886590bee268c2d682510cb200147278523172214640008b9703f221f4574400189de14642a186e30dc237146f680008a472d043c885fb0bf20ae415e81930a0a13ac296852904ca2cb45cf8245130d09467278567206a148c23c846d082a159c2928595069200141288a4b15be265c58183a495bf10045818aca949737442b349a98bd62b7a2b3c5250a4616541a4800508ea11b423c8b511c9e10545c88401132e0e947c68431161610644d445258b2a3eb45a885230692159c1d2800508da17dc23c8e4f082a2e4452585ef080214945104fad8ace148c1a485f908ea11e42f585e51c9e2b2c5cf81cf0dae2cb22b3ce4f0a4616542368479082a159c5c88b030bde2cea7c6c05702723eea2b3c52308f211b420a85671b6937462b38adf0a4536d65818adf8be22d022b3c5eb0a472b7c2b38523160f17b459c404388f611d423684790b1e010a12cc5f90a6e0962380c7010a852b7e56f83490bf211d423c8b890d8e13442e98e050ba92c164cd89970b662602581c033046a04f4080cf8d0201010e5c18e3b00852b7e2918adf0dd3177c3744adfa01a148a380cacf039e2cc2363c03d1cc5159e7278b868a4716545c041b98396148a021c3bb15bd00161ae8005008606e4380901c837306e43638e7d03e6159a363c1b90d03196423d846d0b1e3cfc1ee465988f611b41eb81f907a9159e23d846d0ace39f41eb858907b9159e23d846d0ace16541ed41b98372010c002828f958a2d841b790208373001402181b915720db456041b986e20e145af41ada0462ae41b18ab6808700140198043035a390c0dc900f16c106e600280431c8600cc0d681a7206e01540f981b906c62be40628ae28373403c5a84043857240dc02a847500ae058402c800506ba0b0415e8479008606e431c828f0a0a37442c0826d0872082432c835f15ee)))) (q (q (ReplayFast.packedGroup 6 0x1b1c00080051cde0e5c8148032800b00040028397005640fc59d402b800200141cb802b008317b44d48b86805700ac5c840058002390c0798595006601040408005008a165c567404583ae212c09b90268083165c5a2403397222cec015c5ef1701009e000802b004e00cc3c28039970617c459e4027807200cc000802707361e145c64039806600047ff8785158e0344572403380720f840008511000a17ec2fc81930c723ffc78a803307362a9c1dc89728067000473e821107c215442fd847508da0104102803280830f840008e7d0422154427980410a5e1664021c47508da176a020c00100560104279853b0b06404c5ca404180020f8431c80390a220c8c2fd847b058611d423681930b4a0e44560802b16862b1201cc55107c200042798e7d08ea11b40348639042215141d385310067176c2cc402b800214440208e62804f0f8431c800180720f84015806900023e6401383a91b71009e01380011f3200ac01c83e10cb2032c0688af9205a2b8a013c027005600e41f08659000a17ec27680331642073c73380490dc207ec060804307722b6471d902d09a22bcc10b804e808700047cc802b00d200e41f08659000a0ea44c940338072009c000802b000a37a46e286e31cce2cba013c18f0072009c5a983b715ca00ac1f08659019640b457d4027805601a40008f9900720f841d480011f3200ac01c83e10cb200144c981f5171a073c6dc8b2a800300e41f086590002009c0fa8b62804f00045a3802716c213bc01c83e1005601a41d1831b0cb200142fd85f7076a37a453f87e113261a540eb81cf166a2c8c7cf820516ce2d942a485171eed009e0158001168e009c01c800500662d8c27a83b506621a6433d804503ca010a022c001168e00e40198b63076a00ac013800509ea0cc434a80c10a0a0c6c2fd85f903263a2c238800f09d614a4296833316d22c8c5b381b9046e2cd2019c0011f32161c5b5402b806600047cc8ab91d0607945a3850500720f8432c800503ea38ec5b18adb09ea0ed401586990cf6010e72b858116c900ce01c800100862ae401980d315b500ce019803907c2196458240438086020c022418f80720f840fc4083864a00e41f086590bf2064c72780830bd617945cb8b9f035214d42ad4083864a17ec23d82c308ea11b40c98b83170e142c2ef853e808b010c01c83e10cb207d45c64043864a00e41f086590bf617e423684790326010c022808316a22e3c1da853109d6143c5c88b81082a10045c083e108ea11b426284bf1529020e0418b55032617e42fd83250a6213ac28790348107016c0c9818f0a72143c3738082831f063c01c83e10cb203340698afd205a2b9a0c7c039076a063c2c18b30831f064c2fc85fb064a14c4275850f00720f8432c847508da17dc23c818f039a268c2c184150986267c4d085ad08962e1a0c7c1930bf217ec192853109d6143c2368479082a063c2f58db4831f2c0c59c404580860c942fd85f903262b145648531008a13aa021c0390a92010c5628ab709da145c1da8209154e21f437986950d3219ec2aa80c71552063c55882031cb9063e55b831b031e07343138ab30b5240ea104ce3b008b143c56585eb1581010e01c83e1008a143c021856d0aa211d423685f70b3208244d48317098a1892104c47908da10545c38b03160d01160218033035607cc0008193046a00cc0d581e508ea0c940c9846d0bf611ec16185a509da00e41da8e570dda1a6c3798aeb0bca39c2021c033007215240028b5109ea0ed402181ab1c76079428f8ae28087143c5c8803916a20ed427a831b0a920f8432c800508da11e45c0841508020cbc3fb86950086189c290851d0bde2ca45c9869d1675010e20085f70b522a5a01cc0010072010c022820916c2094456242099f322ae41ce857f071a2d92022c043007200040228b611cd20822199c5150a4e14a42968b6516d22c8c2a4859b031e189a104c001166a2d7c10485290bd22da2104c001166a141419985fb0bf2064c27582090a0a00045a386811c761e441dd8ada8413141400081cb16461c0c71d8af501862b6a022c0431f3200e42cb8b948087010c01c80451f3e1614041cb9b0bd62e12024c1cf009206d2022c043007216145c285f1167d010e01c820907d2020c28b833306b60f7c6e28523066613b40008005032614940eb85430dc21b94060826b00862d5c2878539205606e4590404389da0014013802b079201145c3850f00850116002802707920ec40eb81371cea01147278ae9205a2bfa292ce4f1681148e01c833307d20824041835b07be37142f68b33086e2ce21efc51709da00140c986e30a86399c0eb8b1f0a72143c81f435b956617c4560420987d2020c19984ed000a14cc37186e11b8a03041ad8209156e00ac2918aa68413371419984ed000a082410b8b210056148c56a4209866615b46e282090a2e1524276800507be063c0e78049036e090429243df96422bbc01580611c222b52104c4ed000a0b0415c81fb04120f7c590802b004e2b5481783c88a4b371419984ed000a14947cf8bd316b22e7c18d8e590b561b6a299cf9f0666001429285330bd62e2412c8b271cce2b02299cacb173e399c12c8b2c8a4b179437443e981060ccc2768001000a2d1c55c83e90a4a37143718e67164609648194525800a00ac56d852383e6) (ReplayFast.packedGroup 6 0x17e423a82b9057a11e40e186d704cd070e0d58261202506ae1208b4500022c740418acf03a20ae415e8b3104ca098c5e28b6b00a606ac32d41c1968a000458e8083159e074415982bd0a02140c7e98ba1203e08944c041ab84d639b45c541a9801e06542fd85f906da0d845ca8b5b0a5a140c27540ad80022c741b3836d06c22df45ca8b5b1cd63c6c57680291731020e0418b3100f22d1423a82b9057a38c402a805716022c3c13181611cfd01e60008b1d00f22d140e881c5159e2cc4041c0311b5501e60078001163a17ec2fc8079159e07540e38b951662065450f852d09d6140c2ca8b5b08ea0ae45be8377200901e609e8080801f08dc007404f8b8e2a22007c8070312003a010c6b70d5900762d6848b1d91003e3e98211001d005e1288ecc801f005c3aa800f0a65005e0078237009e201c00e80170a2900760c28732802f0c1416e8021003a0fb479e846700f1003e26e8017015a003c0e181c0801f02b479984dd09ce003c2e98202801f02b4799852509ba139c2ee800f09ae06ac11b8807064a020c076832f02fe1d6c0d484431a310cbe0bf87408107020c40343299d9a0c9e6ec8ee08107020c29284dd09ce177468c8cd119de07143ca4325815a005c00e8e550276373a041c44b01050c8e5ff80c91909080e14a811904d1070e26e80171f56070a056c02107c208dc403832301da02b407582030a4e12141928fe70e1e1b240b9877f095a3b82192c1730ec50c8e11b8517100d06a613e8746815b03b416e8021001e00746d884a701d602a41e68fc10c29026624280499b5e110c7564021846e201c191802100923e0c19383d708ce007428b830500f3083c79b404980f208dc40380211fee012427980ed01d61ed43fe844b02e61204406877b0ac212e41fb880080f31cdc11b8185100d008611b880700f214ec03c84dd09ae151c03c84e309ae008400b800f003a02b42b5820f07d23bac054807d0d6a0a74282878f0132143a056c0ad00f20c941918d4b1a66358c1b187e50f3e003c00e80a90ed902b6056832f0aa206a430f8598835302b403c8017001e155c03e8504815b06a403cc32506460e7c2c580ad0c3e3bdc307849f1f82005c10780ad0c3e0b7c2988325001e0c8c1d08079052e3dbc00e8017017a14bc63f40ad8a62138c26b80170ad602b479c8e83053a0ca410785931baa35ac6758d13038a13b2194c017001e38ca056c329064a0c8c1d18593001e00740568c3a86530c9419183a1001e007411b82dd0a62201c26b8325002e0c8c19481ab00f20a7479e80eb08ce04e41cf84310b26147c29f4531846e14c44034049846e201c27184d7064a0c8c2fb804f0a9201242b5855b073e159c02485548ab7138c2fb84d70ad614ec3cf87f10fca154c5ba40498a92013c2368323064e0f543f4858b009115262cb804f0fd216542fb84e309ae01242b585491731155e3f2879f0aa61fc22aac5f70a9320343fa85530f45150e1b4838317c114ce0bb87368a5f1dec05987ac8a47369476e43b7876e3112287cc1f039230d2276c7910f36154c3c6432f865e08dc403432f8312148c197817f0e950cbe291872f01da148c19784ed0a1d0cbe19787f90a4606243ec85230a6612b429787dd0876130229fc7990f7a06743d2453b8fea0f8c3f44533865e14c61f287f48a5f15b43678d850c320bd43e9452389c613741078574865f0c9c191832f0b0a15ec66d435b97d214bc5f8432f82fe0cbc19283230a620d6c2bc85770a460e7c3a7453187da013c3a7435b86460f647c1818906b50cbe193832307c215ec66d817f0ea9080e19782028a5f0d8c603452782e61e2a292c5c90f95148e19283231a6a35341b18d688a433bf477441ad835a39e228fc4431ac1143e0c4850e8a2f05fc0b9873e8a2b05cc0c287268a1f05cc3b84505864a0c8c2828f0306c6142e1b88be28a0b0c941918d25031e352227ac5631d9513ce0a284a51b3913be148831887d3187c76585651fee129c17583e889db0c9425c811b1e223f6a25fc5b11b3511c625382eb1d96184c2b28f2e87d3007479743b987723f945ee43df8c3e0f262b28ef687732f641b8837d19f50e762d68ebe872f09f40d88cde871b0a14658435d85a63ada197c5ad065d0d6e108874a8667086414883318606098a04cc74f0fca02643cf432f8b5e1ee2128cdd9098108de11b83f104a2164c26542c385123f0a128c04f0fd20c9419183f1073d08de02787e8846b08547d84217896a10c2104c3050b45081625b849b098d07e61858f08809f003c00b835d00fa013a0d4c4dd09ae151a027c323064a06a402781f50b2240020facfd706de0e141bd8d288353013c0d4859103f20c9419181f501970d841b68be6809f013c0654203903216c43e141f9864a0c8c7ec41f597c206e61bc8bee83530c94191900081970c9419180cb17ca2fb41af8bf281970c9419180cb06d60ddc69340cb864a0c8c69783651a8d013e02783250646032a0c7c37d1ed1032e0658be106ce2f8a065c37306c22faa027c37b009d020e2218812809f0c94191838106de3492024c3ed1e7100be0178f40808b13c42a1402785ba039a002c4991ff10006013800516de00042798e4300922cdc11b8b790bd6178402240498bd217c4022cb7b0a522dca019c419161d00ae5a285f11729001672780010a22)) (q (ReplayFast.packedGroup 6 0x7e3e7826509360f2400f83c709360f240768266879312d417c8dc2878f0cbc0b88780865f0f0c3828d851da10c967508da885f3165c263401f803e0be2133c7d504ce0b3419242c1892a0b02192c7d51f86203a17cc4b71d723cc2160c4b71d7237aa12dc2db04b50af61208808856f06243e7425f85063afa12ec25f04ba0b12150c00706a9094e24285af0df236ba122c2eb1fbd04b614a85d68017002c003812c845f127412240cb86de032a0c7c375031d080e13a8f9a822f080c08b41578966055a026c2b7009903c61e380f084470bdc129421b8542088a000c001045d0136160804c8227086c0898e18851f09e47e14241851e09043e7428f851e0624401422b84e208541154241851e006c12082f9057a1d7217cc61f1fee0b7c25383c91e790af60bf81730e750a3e00d8499051e0bac757861d0c263cba147c28f0eee0ace0b28750851f09b4120c1470bee0902136c2650f9d09ae24c8e0284b70a5c12d426785061eda132c17d0ea1098e2ba859884c30fc4701425b81e6066212cc7071dfd091e2d78766848b0fb425041e185ae113a0e1c1e10b5e070a120c30505be368a11fc58f099508de24b8eb2844b041c665401f801a007c24a849b0205080e0a285f705d6368a0ffc77701661eaa0f0c7c10b62205a0e8c2ad04c5070e2d687b68383032c5f040a78022001c05341b7821609dc2e582f91b2906d61de8461080906b618586ee801f0c2c00741ab8b623b220d4ceab1b7e3b820d2c1d519ad04de16e81371d0d012e6c48f65009504de80181291dbd003e25b86ef001e0572099c07700ea008a094c085006e003a08bc4b705d63a1c11e86ef02ba021400741059776329a078c54b01120eba007c00f1b15009e007802681cf003c7a340ad801e3d32041c00f1f0101e6007811680e7003c7d34053801e3a4a026c00f03c1012e00780e6808f003c75d4045801e15c2021c00f0251010600780f0807b003c7894039801e0412019c00f09d5008e0078022805b122c2b0402b806a0d02012c0250066010c01585f908ea11e436b9008805736e4012c0330086020c015802d0072009401e8ac115960de46628ab6807b0e141be8b87198a2d3201ccb39070a2aca016cab1070a2c9a012c001057a0acc2d3823f015a0ae40128aad158208941b6807315722f141318aab048625fa012c001057a0acc2d3823f015a0e141b88b1716be009403c84fb008e193c5e280c10d2e2c22015c0330086000404180ad005616342cb85830072010459c8b1515662c7c59b89a9007a399c0688cc515e21b8c56b8b331b8a194401b802c808300e423d846d008217c46628b6f169a0f54025403d8a3601143708ded018213c40268053036e2cfc1228243007a2e745868bc516c9020e0158597008600cc041807f026502b60008137015a2c5209bc00103a60734589413388ea0ae48024083a02e00d4662807d00b6020a06cce910861032623a847917a6406a056c1d303922c7a041c041203101e659c8225170d011e15e82b904ca2ce45938047171101ce5668001155a2acc15c82bd15620994023c1c51e2d00ce019804680970ed44c9404780022c640218b3b05720af40418ac503a2011c594804b051e01cc5c98265048a2622039c5f905720af45e2853504c61752025c0431676020c0008b19158a07444ca404788ea0ae40239005158a0a3c025904116a1012e03c8b7307022e02023cb3b008e2f1481e8b92808f018c0ca800116322b140128b3b03a217dc5b0804b051e02b409880730c62371432884fb172233145a884fd008e3902056c28f158a02b40008b1916760acc15e8cc5047e2e441128869026e2e02056c00f158a11d415c81ad01b2033c5718037004602141e740838102010c041805b1c61020e09c8b8116c2000458c8b3b056611d415c82bd08f22c2c2189005083200c41b08dab16a2098c5948cc5048608fc5c88225142101e606480cf15f22b8c65a84d10d99010e01585970085014e0ff804d0369010e01583170085011e0d283ff0d1500ce2c9802b80f200cc5ca8047005611d423c80531eb638140994053808e11d423c842f008e2dac4ca81ab174a014c5c58b0f174a0ae415e81a90105014e4ca8033172a011c5b5802b143e2cc42e480530cae19445c5836f015a2b3a0d5c033172a105c81881338bf214a42e94033971606ac0158001163a00cc0e481d516621a745674033808e2dac5c5836d0056096459881330bae090412d80330df504ce0238b6b17160db428c84171bee000458e86a10dca0112041cb3104da091c4c540479716011c5d2847505720af423c808316b604cc58784330836019c598826d048e291c1bc837b172a33045674133808e2e942f28dcd1729020e02380830a5604ca0d5c5e5174904ce0998ba48107011c5d28083026717945ca40838bf617e42818dfb1b91011e23a82b9178a40140238b95171614d435185fb0bf2016c6fd8acf0a060dec5ad40478a6a011c1ab8ace808f2f14587802b1716000458e802503aa011c099838500e618bc060825917a62cc41208eee8057020c5a2802b1eb62e942f48b8a8107020c015c02b1715020e0d5819503822dac29c8b4500022c740418acf03a20094280850317422d6c27d86530d3610dc5c541c1801e06ac0ca85fb0bf2070c5ca852d038213aa0e1c3490356) (q (ReplayFast.packedGroup 6 0xc840a182f90d66101421e87e6879b10f4202400580e2122c24484eb078e139c135831b10161fcc3a98005150a331469a43c789ce01c4201826b078e123424583cd0c421d7c40d813709e10f1e1e684e70c4201c41ff840304d60f443f6881b089a12841e3842287a301c41e7c43f054f091c15384b0879b0f84265438989ce01c418d8321063a0b7474284050d661af417c841d028617343b542f986420c7c25786c480e3100c135831b05f2131c1e687ed102203b407c873909b21eec14383cf103616bc3cb831b063a01c42a0838909d217d21e7ce890c4227d41e88d3a879b0be426383cf079a124413584dd0fd611643be44dd84d603b407c84f30dbe1114190831d0b8e137420e83010d7a1c943b486f5050e3bc2279ce8904d60c6c278862113ea0f4469d84450dbd13c63f784590f11131e1e783cd080609ac3a687590e7a116618084dc879f0f3422c82f9879a100c17c826b06420c743e687d70fb61d2422284af0b8e107435e86f5079e1dbc07c87b1098e0bb417d81170f8a1f7c75485af0e5a13b614385f2898f0be420187db04d613743e643cf88060be43ed84af06420c7413587cd088a0f3a248c403095e12cc211c759026e1e0a1e6c2f90fa2108c1de849102820c742788445048e131c1e68774898f09ac1de842309da3fdc26344f184d60ef421184ed09221f8c7fb87ee89db12bc0a08321063e124c1238687088a1c5c27844c7877a0504135831d0fde1e2422283cd048d108e1de81412006041c2118493096e131a248c14109220ef4276826b06420c7c257824708461a1c22281070e2e400c278cda90ee513b620182f904d61f343ed8445048d108e190831f095e1b04211424786420c7418f84af048d132625784c8877b100c3ff4021877a008420244c789be202a201c4b50806126c26384eb8c46139a274c6a90df9139e17c87d08943113425044df89321884263440388060be43e887791e661d4c0bb873489930c8418e84c885f30be40be875285f30be43f984df09d2028c27580eb09cd13ae226831b05ea1e843d982c9050616c4187869106e113a627380ed0ff5139e0c1873487d312d41a04387892e0fbc26243538d4e0e1a19fc35306aa1344003834285f30be419f83e903061c921f4c16d0e690cfe17c833f01da0fa226ec44509610fa60be83e90e79136622284550e710f5e218853519690be625b833f092a0be42e0433f867e1fea007c0f70136027c00743418932136219fc4dd067e187426e83d710150cfe1d8826b06360c7469d8d5506820cfc0038e4489cb0c6c1908eab0b6637c226ec4dd0ff5137e13587e689bb09ac22687e689b31874263438786360c74036838689af134c1d744619ca61012150c2a106810fa60b3875284d70fc41f4877907d2118426c826b0f1232e43af44b186420c742e38eb5095e1b0a230c4b1092a380c23044b189ae12c416683e909b2137426f8cb90eae1c841e18f091d521c4418587450d261d0c271c2791bdd137e0c9873c89bb12c41f484df19721e0c26e877c89bf1d643ab84dd887e0f5a26cc17d0961135e0c184b089930acc35f841e89630fc423c87d08943124c18d832118b216b46f844798c46132a230c3e90ef1116609b875288af12dc24d84c8886f1af435944338c421264798442386420c742e3842287d30fa41f8861d09950fa61f883e90995106e190831d0b9a108a205c3f11b850fa631183e902da1f421f4c80b02e20fc426586230e5a12cc0a18321063e102c3eb80ed07d21d246d484930d11102e18d8321063e122c2d6840a8833125c321440d84863392204c3ad0081100e0b2875287d338b43ff43c78286204425983c687af0c6c19085ad091637c41e143cd879a096a123c687048d0f1e24583c687ab12c4190831d079f171c20e83cd9b761c646d443c786360c8418f85ad08061192123c6bf048d0e7616d8df486e3102422c840c857b0af46a183651ab10af61be83711a590ade17b8ee685670c7c190868684b7116422b82478b8e1072120c27904fe09dc43341ff896e020c0ae41c3890a3a94766412985d63d0a006c00d025104ce0068132801f0034007404b801a012a09bc00d026d009e006802681cf003407340ad801a02b2041c00d010501e6006807880e700340394053801a014a022c00d0089010e006804280830034020403d801a00f2023c00d008d00e60068038806700340194023801a008a0ccce470c2106561f884ca8327126c6e140b99fc22f0200fc5930037162c76540159dd214846b4837d17f1003612084d909d2006c00f8211002a0c5c2c983150626163400681451b4611b423d80251e7a08bc0cc85bf038640a45c8401581720036120801f002a13a426c8793042200340c9801b014a0acc3c387610e7605dc0498723032a1d9c123819d0b72305a0cac01f0482096a05cc01f002a13a426c84e5041e137c05c87930422064c16e81950f3a1d940b5872901d63a140ff87a70baa1ea40ce85c918b9065600a8777003e005427484d909ca083c26f80b90f2602cc16e8145032a064c6318c5f160207146d1831118d1005600f820f060a051c00a801b017a3cdc37784751b460b74401817f0ea1007e15b801e84db12147568eaa803f007c401426585120e7200fc2bd003e1f3c132872b04cf126c70185970409007e00f80eb04d9) (ReplayFast.packedGroup 6 0x13be18184ee8a1f04ac7b6850e87f70fec21a45159d9a21ca10ec303043913e623384f889ab13546d6450f82563d4402143fb87f61752285c6f1198a1852284c05700b63272282c3e5144d14066dc8e9104d113fe0598a0289fb00d428644fb9b9a10ba1eec46708e60f72279c1491b9513c616982d111d913b61c2837917c513ae1f38a6089b313644a744e98a52397a273c3f9085e019471a44e5890223f226ec3e511e5136605989ec87af046c25c83d71375133e2688346899302cc4fe4491823e045424844b18aba39cc12242418992090425844c984820a2c1418864896321bc1438a0c8923027c6d8448d88d2392a220c5ad080d0d6e781818f0a16349215ec2bd06b510f61f383e514f5108e08f8422813f026c04f412589720c2c6c4815d024a014a21bc3e514c9092e13e824a8847045401144098b620c8676685c904ee3a7a058c211016104ce01181331b1d02c605881a982e606244a740b1841a02c2078c45d005902c610881891c2a02c40c480eb06423c2c7888ef301da12e425d80f10c4a36c42c981f31c2201545df898e81e3028c07881a886433c4420441a98b7612b41908a3b147e283452183e503510c8625684231d9a285c1908a1a884729dc7db440981d60a62078c147094e36c4765835901e215a46f340b181620c2c78484bb0416377212ac17f049f062447340b1849e20a478580b1199a3c440c4817f11b223242e48ecd04fa1c6438d867f0cda092c15482b6849f3c4425c8f33060a0574083817f030a3f3441288270b92093c7664101830e081416f84a704aa040407586eb01220ca477b8e850aa20f7c11f840902e628dc4ee8a5f03de26b2204c917128e248c0f7893e8653061c30f8204820309540c384a7040a187c77b858f099638bc44b816b12dd036e01881008033006406d8e76846708cc54f4255830e129c10286eb060a051416f85f71fee187c1ef847102523e1418c80871b9e0b1412a8dd2840b081421e8a6c864f3cd46284205864e061c1028328864f29b40be88fe840b1874102422f889a16c42fa41178616045a0eecf49045e2f6c204409f813e008a00bc4ad002d023e18581dd01d2037c1c4805300f2023c6c4432187ca0c9a127c1b104fa093c38c41879542124410784230642124421b818702ca258a21bc423092210dc1088165088110de19084910c46108c0a68437060a08446f58ef50156116424685bb189d108e248820f0642124425888ff064210dc24880ed01d616ec07580ed091a02fc21184c78c46322a258c13711fd1246536817d14da0c8421b88ff087a03ac17a8ea901da12442458a988923123475f825f04f22842017c02f1c010c86194830d041e0c82246c5af0b5a28c2194ca9f031229b2190ca6d153e05fc47f8173086e03b41088321125a248c4b482d703b63a8c220870d1b6e03ac3328091127e07ac0ce89168643084421b83211b6e03a4075809d01be01e40508dcf00aa124414a813e86430b7407683211b22123478643218642273c1f2832886430b5c19085531df628142ff89e686432a4c1908a50865327644e084ad065112860508db6892328ac0e18a568847108c4b1448d88ce3cea230c5b30ae5116622c8097012a230222cc9cf012623da220c92d12ba3bec4914437886e223210ec5f9043910f60b88962886f060c20e4005800a133a20ec88d083a05dc47f441d883a05ac4b14423816627fa20ec41d026e29b220eca9f030a223220dc0530c01101610a824a8807061442243ff843232321eac5c9036233e212fc5af04bd0f4610c8bce80c73bcc0de80631b9d0f3e25b8340879b0c2c0d6815d0222014a0ffce87006e0c240ff80850ddd0f1e0068db086a7129c1ef43219d46091e6d28ecc830f125c1f78f2c800b00140bf8246800b00140c3880482c30c1425c83530411010e25c804302c1061e0c38752863f0f2c135431d823e36c4050c09d0142008a159c50109fe091212dc03b108d061e0c3825b08861ffa12dc25b01da061c225825b03121f5c79981730ef9096e0c384530e69061e12d8753048e061c3ff81850e6a05cc1598f3301da06243eb831f01d61ec2159c0ed0efa0c7c0758768830f096c3ff82b3048e1d4c0c3880b077a05cc0c28724830f0acc12381870fa10c6e01f8cc51d8209120c3c1870e690ace1e382470ea6096c3ff84ad01da0c741598f330fa10ace18d83210f121df424084050bb21b4426083e505650c7607684ad02860c743fd43c78312091a1dec4b904120c146d88353801a0572153cd971db9096e3a9835304b6202c1de8485054d0ef6002881d000a03ac3df831f01da20521c4c30b00a6056218fc48b09c9096e12d8352863b0c6c190831f0902118212dc0ed01d6096c15384b107aa120417d82ff0711096e002831b063a20543df85b1079e096c21b837087131f243be80730f5d0d4e39a8185048d0be62e384ec85671dd47fb876e80970b74182804a84d700fc71083470a120912123c005100901c631984c0800b01c418d8321077a00140a0848d05f21acc12383cd095e0acc35f84e700e209ac3b99003020e132420d84410f8e3aa4398424784d6054c36f8005077a01c42468141087a091a002c753000a0ef425784eb078e139c038826b06360c8409b83d10ee610f41c484050e4a0d4c35c43d1800a0ef4038826b0636))))) (q (q (q (ReplayFast.packedGroup 6 0x70672d8f530a6e10d20dcc2e30159032e7f181c103ea032c0dc457b86d6353a208c0fd07f705640ae8e1b082100ee208803b09f1014e1fd843080870c2c07280f500a61804021457987a2343a277c2db09dd15de0bf88ac8aeb05fc453457183b63b9a242c485090e22b22b6c3bf0e39143e1e88173125505d64f68175125509461288ae087a30f4428789e102fe15b2011cf95004515b607588cc8a1f0f4428744db89b63e3a1e8c56d07a215c22b6c56d0aea0c1416e85770c3e11c46d88f6f002204ec7b045778ada15d4799810101da0f445178a2905fe00722bac3d1031228622b8c17f11a90a6e7fb829a8adb0f440c2886a8ad73d646e740238116008a229c17f11f90f46229818902fe15ac10883051dea187c07583051dea3ccc194829707a2091c38b870701e622fc0f38f7311f915ae07588e68acf16b4459445382fe06240c28e150ace12b42b58ff702de20ac418848307ca3d5c22982508ad70c1430f8f888ad3169c76445679c2a0b6c0c2856702de05844164567905a03e40c382ff11160074448456582c205ba23dc305052201747834161894a05840a8419788f6065a229c453088620c21d6c3090759157e47f843b11f9152e221820489cb121c272453b85ca16d425141e782fe240a086c215059e1a3c0f386750219148e10a82f71481079e346868f0d061c1c0f341cf850a31520e3c1c71796334c0e78ca88a1713b428541d7855e376a0e3c1c7039207545eb41c799e6071c60241cb8a46072c0e681d717a9072e67881cb180513b629d84ed0a7114ee1b9837f07022f9a291cd1b17be073c66e451997ea32bc1b68bea8a173fb45f944e3807e0d0a1edc3db1249137e49283db1281123e74b8d22846704c411940fb800e03ea125c215049508be316822e83a30abc0e8424b8ce219f41254441930608544c644218602155220ec44706e108ce223823287b7067448c43ad85260f4219ec3d907b60cf41d6802287d30bac2538672878710846f08fc4873b0f5c78543718b8e3a7c7ab42419b3e3bb20ffc19d131907c633a868f0a3506b61848bce81df157c2de40e181c203bc011400f911e003c4438211035a07c4448820f10be3bec42a41f1896a137a0d6c887061a06b420e8211041e217c0ff8854835b06b42198890835b0b9c0f8820f026e040407c824104220dc40d642419122188c2a441f1861a07c420e839d0786222c10882412006041c1e7c4af0b8e3b546de8ea2878707c4173839d861a1074107813706e2007444543718602142a0f8c1f1112210cc173c82d02ca21020f8c891026e083c05f81011d123abc4fa81f1073a175c2e38e2b0b1e041215ec5af05a60c9212fc4af0b8e361c76a425b8b8e35ba120c2d905ae208a0ffc2ff00f506b67c8856682bf0fdc220400f801e21ea03dc5231d69003e447888700f6096c007815f040a38b42cb8ee482bf0b340be82c3104101ee12d800f00f603e416682f502be1c143888d850d263ad41028f1104820c3a0afc48f1b5e21aa007c55b04b601ec17a8153001e08147888cb907e2057c17388811116113424785ad07861c143858d850d6e0dc4203832d08ba3a6429d415f859a12dc0ff815f035a02d405682411b42159a0ffc1ff10ae3bec43041ff891e16b475f851904f23bec428400f85ea0b341978eb50aca1c7c173800f0d2607fc43084e310e9096e44883cf00f7207c1f480f905ea01ec2a5848f04be15aa03dc61d1d5e36c476583591dca3e1412d84cb07e201ec2c486df06aa0af22b3c48f1dba36bc42743e9903e159c24482f507d2152c2d683c30e161adc2b483f10dbe1134196837087d318741ac85a71d920fa4102456b82e220e22b4c81f09360cbc6e182048acf05c4421456585ea3ad438b870707863b7442b456185120c3a2aecf631db914fe75a87130a7d156e0be882c8aaf21ec0b888408aab12240d5454b90fe05c44244549847e3b2a158c2b103be3cf22a3c489097d14fe21f8f968a7720f40ff88708a7334c46ad837b17e907067f181f50381146628c885c8a6b025c04a88228a67172c129429b8c3e0d4c14d452d812626f214dc2eb094e05142fb83051fde3e240948f3d1b620a6c6e780871ca106460ef852c800b064400242a98552089a10dc21b1f4514c67a782448a4b36147ab424795c23d5c463416f8a4a343c25c816f1e2202c40c2830b1b1214c409482468a6312ec1078ddc8a5f3b8c387452d860e37d2293c09711790b2e16682cb115905be0b78525830a221a279c173030a20fa1dfc4830d921abc1df439d8bee0b740a28303073a13cc7d0416f82de143e0c2885e82df385c0b7861f1a1e0c141de8f11042202ac287818502f605fc7e680970a4a209a0bdc17f104505be0588e1702de061468784b900963c44241817b10f222541f2844b002d05ee24183e51df62144293801682df02c40b7817b048d14560bf8834848f215444885230a2905ee25d8f11099905be0bd816f120622fc12388dc82df05bc0bd8f11114d14ae17f8fbe8a4f114c22588568a4b06c46124521812a025c45d451f812a025c45f450b85fe20da18ec03f0a15045608a831c873b0c0c1ce42e985d2159430a4247848e3b72153c4ad1dba0a9c6f187050bd23e1a28dc2c91bdd0a9e16682a68a3309e442d44f1994a13c44db450f9de6143a28bcd791ae1) (ReplayFast.packedGroup 6 0x9b2010c173035201046d880910042005c0218ff7045624e2020c17f02e60102124c52711b508d60bf889e845f256c2048944845706d4489422992da10244a5421f84ee08d20d4c017035107c60b9894e83bf05cc4a641b99a8a32b466b41b58b620a142a0822f1dd906ae0b989508133076c04c4197855207aa0c8c2791429060611482a30591008624183e3065a112407186d10982117c22e802081c71aac2ec81b4815f1adc1d984648153358c69883bb1869026610a82730491023600b8073808624ea024c017124101064538017802e0124020807301da3ccc05581870652116416f8e850bae05fc1934073802e03b412a4041809201047998ff7030d010600b8049040a3c2c02083f90972046c218849d07ae018405e833507da0232020c3f90972046c218830b015e01840204049802e03b403982e302fe01cc2558017049e064404c88fb0092240a04cc417093e187c16f8ef71d0a163c12d407382fe09547fb8017008602641f083e711aa240c05481191b220a54239807311dd02a60cb88dc81330954255819101323fdc48140739bca04fc2b5813f006201ca020c0b5008101ce071838880e307c47ab4017802e01c403983d1035602a425681811e6604047e581df00922a720c0c071035602a40c081df13a62a3454e82a714d50606038807313f902a60d58017028e010c2fb823d1b6204a417580df01523c3404381b9060a06020dcc01700e201cc0d581291e1a0f446d88091037106ae03983d100e2005c0d589fd153a0bfc0e18eff14aa1c147888d851d6a04020f8c2590e2d06ae03881aa8373274c53589fd037229520d5c1891fee29aa039c071002e010c0fc8111095a04040398fcb145206ac02481df87ca2a320d5c071002e010c54e807382220c2c0a385f7094e01cc17580df1e7a077c0c0c2c5043e3b12038c01700e206ac1e8818103e2040479982c683e30f440f883e5045627da0f8c43b095a1204260826d0d9e14945014181802e01c40948f0b020210ec78681ab07a20c8c1f289f7030229320d5c071002e07e4080843b0356094c13883e5152226742e381f084e310ec2568481098209b436986290b8e269c2d882850be5094e21d84ad0902010c28284c10d9e1b446c287071d6a0a7c7518a2e8357005c0fc810107ee10ec03884ad090208f4135825304e21acc2ec810702721af4368841f09820d241f083a1087901c600b81ab02223ccc03883d1058f010c25d85bb0c4a112c2d88d7a835701c400b811107a21204080843b07ee00b40d58a0280e3005c08883d101d212b424080431b620bac06f809d014201e4190810109723ccc7858f1100c20b1c22585b109463e4c21c8ec307ea13ac0388406858f005c19081011e120bb478580e91b62027403c80df014204441e882c700c23ebc21a826f0b861b64767432182220f441908ff7090216c476482ff13d90c8e21d81e7895a12040f34321887604441e884ad009d044607482710222106c03c427181be0e220f3c1e70981094e20385a71d8908ae17f8a911f223aaa0f8c28504a5079e31984be8373076c163827103e2146c115868f0b4e198429840f58b620fea00bc45302fe03d447a81890372239c799855f030e0ca447b83e505be005a0dcc1b9031203d4255843b11ce23cc0f38321117e240c1718de286430b7c123c61f1d09079e1e881e7082e0f4405585d7117e091c2e3861f0e2e31445d185210a56149a0dcc189041e239a0cbc443032d06ae17f81aa81eb13940bf8453008603d40dc8f0d041e3df4128cf95020506e67fb80430371079e12387170e0e3aac0f341b991aa23740e18902802f3a1400b88de81eb03d4102844b1e120ab4788804304a211dc19081c303710c8625185a7064103d6021825108760fdc07a802d037109460c488d28373062447640f581ea0c2408c843b095a158c01d83e1037103d621d825108ee0f8457085cd0e2e1c643838dbb0c5237e4083832307a23aac23d88d101ea23b223dc56300760ab425185a707f709dc7ce432387c2010c185803b0aa2158c278860503cd06e626086cf1b0a171c76788e6832f09dc29941818b6209dc1b840f58e2e1c7c38386931d56060447182710a35039621d826c8087065c243848109060fec072804301ea03e40c28173108503d60cb84870902120c1fd80e50086377a072c185105603e4444404387f6065c243804301f202de0c2882c80870fec0cb84bd08fa385c0dc82210af2039407a838908f6010c7aa8101016e0c8a23ec481090e061441743fb81e6065c07584e4832f065c1fd8e16830323140c089c8809b01342a742518956094423b43fb81d608840cb8f0507a20ffc0cb82211e0a0f441858f09040a110c0cb8f0504420f441858f09040a171c2eb84bb07f618946be43fb8442065c78283d107fe065c23e82211e0a0f441858f09040a171c1fd447d84423c141e8830b1e12152a1fdc1970956088478283d1061611dc570871d0d9213041f082e30ac600ec29d810708f900ee0ae803b07f50b26164856088fb2b8438c8dbb1bf2114a23bc18917910ffe14983fe832f08840cb820f0af10c8e2eb85c70645065e110819101d605cc2ba4191841e0f4208ec47d032d038610c811d01c2052e0a581908807336c27c847685c705fc26e425b8bae096a04ac0950a5907d60b784430805)) (q (ReplayFast.packedGroup 6 0xb60168173007900b6038804f026e00b40768a6a82f7271403d8a66805b00b401e4175855a3cea0b9c2d31fe1053600b8a58816f005c5298efb1385013e7f98017007a0b4c2fe807102a6088420b814d0262010407685bb1d2e013c2eb810b1b06062c32680c10422164c18b80631d1a35fc6908cf719aa071434b83cf1355013e08c82951b22119c375856b027d00f6038803d026e02dc0278ff313e1013e038803d044205ba01ec017016e01c450584af01da281c02789ef0c3e00f205bcff3016e01c409b822114e205be24d84b7028a03b46d8823d0c3a3abc22b835907823b2a097c3af08fe0ff42d081f681cb005c55140b79fe602dc038403d802e08840a284a705d603b46d8847106b23b2c0438f0f007a00841828a6e816f005c11080e501da3a5c05b8aa481cb005c072812f1fee29ba097c0ed05d6129c79d82ff025e0c1430f8dcf02760c62097c01714ea155453440e5802e129c1ef8a6e81633bec49040719fe603b40588961005a01c2058c0b101ca03b411080710bfa16ec05f812f099216bc263412f80e2039407680b105ba188c74282210bfa16ec74484170b66084474684cb07de0fc42ca8f8519220d546c981bd0196071c4bc8043130903964a780ed14d601c424582bc816302c400b807101da0394016896a81cb005c076822100e217f42dd8e97042204bc0728017140e093452e40e582d2005c07283c313d1039611084170bae042c7468cd501ca023600b808c82d3005c0598a00825f005c07682210bfa16ec74b82951d1a3b1c3828eab13b60e344d5410b802e3daa072c2fd02860b4c08582150b9a3f1430d86450c92191c338866d0cfe07f411140b1802e254c03882d30b5e0c9424580ed14e900b61fb843f005901c67f9801700e20b7407680b101ca282c50489310c4613fc74283c313d5039603880b101ca259c16e86231d0a0bfc0a184ff0422296c10a8fc51f4a275a072c01701da2a941108e97016f10fc1b88285135d02c616e8221082e3fdc6d8823d0c3e0d4c04880df1d963a140d38f850aa204bc05880b7124e242c0f7891c816f105c2eb89b313ca042c2e681b5192502c616e861f1d0a36c47658ff706a63e1406f8417025e154404880ed0162248416781db03da198c35b89590a8e2582058c2dd0c3e3a1420b85d71b623b2c2a884a71fee0d4c79d809101da02cc05889bf059e076c0f686630d6e29342a38a548163042c2e68c52811b07fc4e1407180e2023453880af8c3a13d2046c01700e2028c4a98a7913de271c0a1830105d603b46d884a314ea02446d485a7087e0dc438b8661043501c653880ed04d601c4757861d02520d64765894f09b2088420b8f0f1c7e29945358143095e0fdc24485c7097e31c405781c280e3005c4a98a69084229d2021c0b3078501065378017831205fc00b80b70082083c0214041802e0104021818510be02c468585fd011a01c40c340b182e605a2021ce15002f08a402088e70bfa005c058818701da028c021808f0356077c0b983e501c9010e00b80a301da17f4058818703e20f4421b804281cb0394124404381ca29aa020c18502de010428a822911d901060b78173030a12ec0ba8ddd1fee083c16f861f105601040b48211015605ec29a8fcd1d1e010a0bac0170422239c0b7c16f04a605bc00b821114e105be0b981851b62129c175809102ea079c7fb820f0c3e0d4c0b78ecb1e7604042a8829b03ea321c27988371eae03342b641e79c2a05d60b9801701da03ac0518353016229cc0808175011e25340d5893507ca079a0bac01701620404076835314e6028c0ba83d1086e079c5354175845e05d2129c1851121093e17c86f50dee361433a8ed70c2d08be17f84a7045e06ac7e48481002e02c4174856902010926047820b01d624d211ac28708390236799808c81cb12ac072422f81da3f220b7c16f0162005a115c0b312cd08a6108801683bb2abc71c8b108387163c63e4095812a09220d4c2730809066610a81db033a09cc1554099859e026203cc07902b505a602083d11071013e21f804e81c30a4c0704161893a0cf20afc61d0a910526245815e81e30bdc2b8408d85ba1592039c2dd02c1012628789e2808308842bc401982920062010c5f90331005e0208017004205a449040218082008407688be808305cc0204043833a306a020c17f008600840208e8d009202340d480ed002e22b40e1889b11420a140ce8295196616342cb81dd09ba0a72024c1a9004203b400b8ff7112602ac30f8073093e0b7c02186730091010600b895708a2010c00b802101da08d407884850aee16bc6d7870b0c52010467640f183520084076801700860b7c30f8ff71d1e02ac4498049983606740bf889a804305cc010804880830a147e740218042005c0b98960804306a400b8043004201042dd80f1045216cc755870f0d9206a400b844b095a3b8406a80d3019a2ff461f8c8300ea083c707422982e63f442d88229052a345c142891a81e305cc49d409d81d236dc04e8132808306a400b82df0c3e3fdc0208db1041e3a140488f85037a05cc07841b5833a25ea078c35900863b2c7c985a70aa203c4225822f07ca0efc33c8eed122903c6486850f07aa24ca020c17303523fdc055861f002e224c2258c428043005c36f8173008600841f38017127611240da891b01e2) (q (ReplayFast.packedGroup 6 0x5c5054299802e2422147c017151d0a0e00b89e88503005c4704271802e284a136c017150509ae00b896a84b7005c5034259802e2a1a12ac0171155094e00b895e849b005c4a44249802e2502120c01714d108fe00b89b8845f005c4364229802e28ca111c0171471087e00b88768437005c44c420d802e220a0ffc017138507f600b89de83ef005c49241f5802e27520f8c01713a107be00b89c683db005c42641e7802e260a0efc01712f9075600b8976838f005c48c41c3802e26320dcc017135d06d600b88c28357005c47c41a5802e235a0c5c0171209062600b89aa830b005c45b4181802e26620bac017120104ee00b8a9a8267005c4fd412f802e233a094c0171401045e00b888e822b005c4b84111802e2a2a087c017144503be00b89ca81d3021478f40d581d60052057c4b50831028600b8fb880c3005c4e185cd13b900f601081011e1605d4784403983221b7a00ac0af0029006e00d85171af234742f48d7e8037169c2f18d791ae617bc68f4015813600840808015003600f403080ed002e00e4788810f0532062a01cc0171d0616ec74b8038807b00840808db1056603b409c803d06b206140e3403d8566161c12281850311006e07680210202006c788811b053204fa00dc01700363a5c2dd8061002a026c0888e8b1222335c0bd818105e6070c0ce803c8037005400d80618b260056050813d01da005c03080e9014209bc00a809b004204042dd8e97181236040778f111e120bb406780d5189e35b40db8d4506fa06d453140ef9b02302436f837d122207540dc40e981da005c03080a1002a026c01081010b763a5c07482991c723c4401cc03919ad03a600b80151d2e16ec03080210202026c6c08c0901de3c2c07480cf01aa313c6b683ed1c1903be00b8e970b76302474681a5122102860308015022203b40c54061802a189201cc17b02e2060200ac09b0042040425382eb1b6203b409980150276018401c835880c3005409e813b01da04cc18d8db101be0bac0108101022a128c0508f0f01de3c4425c8f0b00c2014a08ac015027a03b4099831b0136008408081291e1603be0d586de802b04cc0768021020204541ac8ecb0a0e005409c8188802b026c08a83591d9615440768f0f0b4e04cc18d8db1012213d47c283f31b92045c00a80ee822f005c1dc8a6313961bfc511411581da04cc18d80df013636c41758021020204547888f0b023604a42b184a301423e4c0308597080504560998db1047a026c1f482eb022a04e4088807d1e8a07b47c282f5022e128a08ac01701da04cc18d8021020204fc0908115021e1b7c1f9812e826736c407681df1d960f4c099813d0b1e0ea20efc0210202037c0768db1026604f40ef8351014209ac2cb83a8826736c406f823d01360fa401081010266021478581e7027204440f682f51d8a045e00b81170222169c488803d02e20c3c120892483db005c4a9818111e1079e6d8823d01be04cc04480ed094e17dc0a2813f084e077e1d3831f0749071e1ac82eb094e026c010810101da00e67878e73007213d421a8f851b91070e00b89b913be0d744ed41b7879639ea0dac0171396288c54580f7149106ae2cb81918a1613b40c8853906ee34da0c8c3831fb9062e00b85bb091d062678785bd0b3e0d5c21a41858a8a0e5421a80ed1cbe173c2de4181802e271c7da8a1c82f7005c26f416f802e2692097c50b09da34541be8cfc822f005c7d44111802e0a0450e8285132103d600b8a8081df005c53182831445026e108809b015f126c01083c90201026e00b80ed013616ec74b8021020201043128171005a3c4408782991a45026e01081010082026c0b8802c813707dc06f8db1013e03b42488f111e163e4c0308434805b005c4b2402181d600b4107809b01ea008401681110311026e010809b005a03bc07a80af136e05c417a8117025e03a4047412f923e01ec49c411792863aa40c88fc2815f00b404d8021022e03b430e8195015d03d60108a1881df083401640af82e224e449e893705ea0cb4244853e811f12dc1e64021825e3fcc01680ef004202bc07a80ed12a228fc047811105f605ea057cda90e3219fc0db8a3c804300b404d80ef02de00845218955042a09dc25b830b044a0572010c02d0136045c07680af004225444a682ed0aa905be0af821f148503be7f9809b1d52253c07780ed057a122c53540ef805a026c1838a710043126c0a282eb01da3abc057861d056200841ac80ef1d9503d61698ea30e1618a407a8a3c813705cc04d812f841e00b2086c017131a15744d040f785a60c3c75f845b0219026e7f9804080e30a0c0ce8180808f2f0c7a28c56805b00b407589e1008701c40168047008603b409b80eb01360bfc75a801d0e3a24f4507864b01663f1204dc2dd0c463a12021c02d00e2011c04d80ed026e03ac07b8943142a010c51a40f780e2011c310823f13e9026e0758ef9145d011e03880eb005a062c7548047030a03b4166832f1f8609e45074047830a00b4038818b1d5203ac023809b142a26dc147409b80e203ac0b74047805a03ac5178071008e062c25b80f701363d9415c801301da028c20b849b01d60514258812e830b00b40c2418b805a0614075802d031305c449d418581d628620bfcf630c0505ce00b8a2c80e300b4027c01701d628b201ec0171f79) (ReplayFast.packedGroup 6 0x55c74d8d8d04fa035c2ce851d0ade0012088c10f042209240888127824e05ba088c61f01da08a4108823f02de0714111848b0252076c17e80b3040219ac15c8fea821f0a140b7410782a60864171820281ef07fc0ea81a9047d02d622a80a3814602d453040f5850e111c2e384af049d02d607b88ef02ee220405a8f330dbd02d605a81ab01ea291410a8277016a1b7c2199003044a061a07ac6df016a03d407b88ef060a10cc8018deb1dea061c0838a2104be289205ac6df01ea02d4077c5fd05be3a1401e40b581de03dc477809301ea0c1477a810f0222124c0c08285033a02d207ac17f0c4203d20bfc6df01ee23bc0f78623007a124c16c8a451e6609640bf821f0b5a03cc13640ef842203ba0f7c0f503573aa436f40f781461b7c0068a60814703d436f84b701ee3aa45228341014503de0c18880814706ac07b817d11de03ac05141ab835636ca0dec5970b8106ae36f84b7014603ac0c18387001d028e18680150146060c43440f783060832051c2ef04f2060c0078885014616bc07b8852834b06e41428222825f059408a8c5901e609aa096c5ad0315026e16f8f5c813306740fa40978c460652038c281036204ba01ec097022e0394103801f04220394103801f044e026c0fc401f82de089c03884a705d6005479d801f007a187c107803902d23222038c227015606f404c81ab00e208740f740998c3e0b7c10781291d1e02647b78f3300c604b40858c23183206c40468270813304cc1598127046609541408099034908ce0ed816505aa0934124823183d6382432f422781d60bb430f8211041e3bd414b80ab037a0c1409480dd044e059412681b104fa30747808f7e844f095414080b3036209f46068ef31839081e0728ff7044e005410342279fee0bb210ec17d117d081e7fb81f9808207c60be817482d305a401641ab848205f40d541e18532059408a41df85a2085413e8226812f025c0c18040837b147c11881f0812f025c30f80e4812f03940b58096835f07dc00688be8247092400681a4812f048c098821105be083c7fb8177035e003410481a5025e22fc05581ab012e039c031821c835f07dc12a8249049a094c15481db012e0b3c7658359042a09d42a885a71db5048e098821102ee083c091825506b211c47bd8011035e37f40de80e7003e2efa0e5c2bb040d05b67be8f44814305b40ef81cb03c22fb2038c015014201c400a804102fa0ec40f280ab012e16c4119818a80e30054020817d030a0b3c0fc86630cc219dc347807083f30054020817d030a067416780971ee207e40974233802a06140ce81e50b5e0a6424f8e8d182608cc2c68c1a83f3005402088eb03f23fcc10242338b4e17ac3068593182902d616780b5029d08c604b80930355087e08785af0221087674781b1033a3042105c29902ee086a104c28102ee087a101c0e702ee07b20f0c1df06d22fea0efc16d03960dfc1b38bee83970e0c1c0857a82db1464657838506de35220b1c163114e05b447341b588d210aa0d6c2f10369063e0d6835b031e150a0dac48b04c906b61ad81ad06ee0d7c5f741ad97ce0dac6944197859a0b0a0bdc46b199105762468dc2829b13442db414585ea3b2209dc49315c21c5c31e814e826f09340b282808253083c0944135834a0594124413383ee05940da412782f605940da819d0349048e0068174821305ac01640e7830a00340e340dd830a05940e340db84a605940d540d182ea059401640b58c8218fc3328677032d027e7428295055e06b203dc5210126232a039c92902ca232a025c4e11c0e0872024c6d5054a01ea01ccff705ba129c30f86111c4201246e3800d1b6238ac00f858f075200e2024c2dd094e187c6e385590c2217dc0a282951b6208c47038311058900360068209026e01240258031016a039a025c049001a3ccc039800f0972012c18283bd1e2204dc16e809f01a2036c18c40b5816a04a206dc20f0b26163409982a30556018c0ef855303950346137820f05060a8c12d81e10555027e0248137041604a2024c00d077a01cc09b8027851e03941088efb03e9003609b81010042045c182820f0202008400680491e563cdc2548107026e009c0a64049826e04040108117001a05340808109060a05742548137004f17341018ae10e3236ec6cc813b01f205ca006c20f042204dc0808021001a0a6c6e7830502ba119c3758085017a017c19984a900920ab411f82ab004e07f2024c09f00920a9c15182cf088e171c14385af049d027e08b80e502e6009e2d78234801b040401081271bfa0b7418281010042049c0a2800d1c4611d423386eb006e020c04382c501ba0c6478c825d0246027c09b85931c522efc0b7400d824e009c1e381010042048c250800f026e0b74006815108da036c0688135059202b2068c29104660ae42dd8dfd17fa30fc0688d5c826b08cc70982b90b7600c409a40db842200340938027078e040401081230942003c09b82330b2e13bc7f785950b1e3a3406d82b90b76095c5e38ccf187e35dc0f481d4826b2ff409a8d1685db01040be80eb02e90ba610c82e387fe06b2164c08b1e310b1e1cd80350689091612282eb0a9a36c200bc01708810af600b83da801f005c00742b9802e3a5a159c0171f650a3600b828c855b005c42c42ab802e26d2154c017125d0a9e00b88628547)))) (q (q (ReplayFast.packedGroup 6 0x54c101803b051a082403181b10092165c1f6859504910126024831719d6034c612404999b2034c60e403b841e0c1415f8db705b6084410c84ef0522165c2c6803b07b2359c07e83390141007e013822f02d6007a013c04f02e6009c18280d0807b076c06980cd03d619a415b4027852e008c10880b1025200047fb820f1dea165c2c9858d007a009c0cd804900e6034414b82e90076018c09c8bbe80e70a5c06e8185020e3ccc0e1813b030d012606981e90126358c68681d30309009e013809101a60f6473e829c807b0a5c0ea81331e660ba4031810b0bae0e5c0ff40278162076c0f586650e1a199c31580f3021a053c0968602804700047fb8023004e088c075803c804f08440008ff7004607f40dc81290442067416780271ee2198c33b803d01da069415c822c807b083c10880011fee008c01e830303c200e66c88f0d013e0afc7be84671c36165c7a540278122024c6db82988047086c105800d02d6045200fc1770245000600f8001004e04a200fc001003e187c0778e1f001d000631184cb04aa084400f80ab0a3e008c01c9003096e3b7c1828147041e165479b8f7d0116020c0248bb300022e9c05181c91e3a2ea2000ce7d034e01cc0008baa8107008c00f88b102ee003c76f820f1efa3e541608623060a0d2a01ccedf041e11e41f8816c8047007c05b80230c46084412a801f0a3e02ac0248039177101ce5d680730b2a0fc45d981cd02fe04245d44073975a2ec41da8bb50b162ecc04181cd1cba2ea201cc2110072008c71c809b042201ca04dc2110c463a0426984d11d063c94107808107e2098a01cc0390422095400f851f0156008c3118c1a804704a41088255003e00e4159851f099a04cc01181db026a0b3c7b8865f1c1204dc18182950136039205bc8b102ca245201cc0390422095400f851f041e02fc05b816f042202ac3118c0e821339745d740398072188c08485950995042612a80390c46065400f82110a3e02ac0a48c4a81472eac0e98bb28093188c0ca806e8073007c365800f0422008c093801f801a083c00f81290c46094c42f816b1255007e16e825504220124051800f01da008c00f81d50312079c230803d048e06e200fc2110092028c00780231d1a03b412a820f003e0c0c14a8039057216ec0fa8efb04460694658401f8422008c12a803d003e0ae42b981f481470124035c00d0211012600682550c463a241278091001e05ac48a806b014604040068211124201240af89668147126c7728ed3081625841f080b50292028a129c49b04a5093e311824e84ab0954007825702ee23ca12bc00d02d6256212ac28f133a0954311824f0422095c75482c108660c1477a88f3139a29345468a91144e050416a82f70b66066212bc95904aa188c127816511e5093e24d8043049d095610789f684a70084127ce95020109260a48cf4848b086473e841281630b6416b88be8147035c05180b10d49090621a839302b908fe2468e94847b3a5411cc469091a3a4410b4227844e226a11ac17111cd08ce25a8e3d072208ca0b3c4b30602059c6d38a70846706d4218420d82ca083206dc17d01b508ae06d8171114908a647481711151089e0b888ae81b312d40da80d902b908960b8816511cd087e4a7817d114d08766af80cd190908360be895081470e2c051420786f6028a100c37d014507be1bc80a280df01bc05141cb889a028a0dfc377014506ee1ba80a283570e0405141a9888a028a0cfc36f014506461b680a2831f0dac051418d86d2028a0c5c367014506061b280a282ff0d8c051415986c2028a0abc35f014505461c280a2829b0e0c051414b86fe028a0a4c5410145007621f801c808707ec021412f8a060b1a08cccc31fea032a07dc50309c5004e00980fa82230dcc051410d8916124c0c540e39c6a0fe427d40db929a059447240b7922a02cc4bd406d80da028a058c48901c5007600e81490b5a122c14f86b71d610256007807b8c4629f2039c02301d602ac14b862305b6083c7b7809500f601cc086858f136627d46268a0280f701ec28f89b0812b008c311809513ea163c086409580460b6c14b862306320ad47b78e85041e03ac06d80b7012a02cc11580b112b104362658022816f188c16d82971ede083c05f40958156303c04a8975036202da06dc1bf01e6053205bc0ab1816318413e8974804703ac0fc802303ea02dc06d812901cb3bec0f040b7852e07d40118f33030e04a40fd80e5075a018c05b85d702160e5c086410f9066370a065c1910752028a056c8bf02ee0ab2005cf2b00160292050ce7d1fd1021e1d380a10145020e1d1818f0145017606580a2804717f401e810f004620ec30f84ee8047086408782e50bee008c0fd814b00ba06ec05681291bb901760a385f700460b841728f19021e0a446ee84a70d760ac2011c309028e086408785f700460a446ee82390489008e0878023047a3872011c5f705ca3c64184810f004636240ac84670106021c0a88e1c80470174011410f85ca17dc087811105260c2478c8f0d0232022c02e81cb017904462fe803c821f03ac06840d7865a028a01cc03901350016088800501d608440fb825505aa024c30f8115092614bc09740058c3e04440b781c501d604a40b28211117e076c17e80b3040219b438d866f0c9619ac0cf8143021e063414c82d70ce2) (q (ReplayFast.packedGroup 6 0x102086cffd0081042e12080408213085c02040af815e010204ac0950081041e6f980408203064c02040ff82ba010207ec10f008103de0da804081eb05ec02040f184c20102077c1950081023e047804081db0e1c02040eb88ae0102073c3410081039620c804081bf0b0402040dd846e010206dc3eb008103666e1804081af3abc02040d19dca0102066cea90081030e6638040817b38b402040b790660102059ce03008102c62e08040815b12d402040a3892a0102050c61d0081027e25b8040813b188c020409b87de010204cc4c50081025e26180408127126c020409189320102041c497008101ee113817d131d01ae09c8f8a80970b4c2d780f480871264713403b800a048401c815c805b0484002861d04d2170c75480390326025c042802d007605f44a7403b844e22b403d88a2805b025c01c8193008608d200bc5eb002d001e06d822a800b00142cb8006800b00b41fc804b1dca0012016c12100d601041298e95047e04fc01d802d0ba23f1c6e4406b8242013e11e8040806f05441038d42802b00dc6004007800e00362658040800f04840038015027e0a5401d8dc3001900f60d5818b02222f82012cd05025e33ea00ac001001a048406c40078242001c09e8500800f04846dc800704d20a540eb848d02ba01ac00a862509460c72003c0250242174421484251b9200440038593019600f409f8295009e0d341e282370019013e6488343009e103a01ec03d01062dc40a88aba810706ac0a58ac2807b020c55f4015808212d40488015037a010401e85ba802b010430e8090800b001400a409180823b940498293012216ea049ce49024208f201ec03d0791024624c8e9480830014006c1f9001a005602088eb002a20ea020c04111d5017603f805c808300340758001107500361338041001a03540c1811680830034020408d9a7a0edc6b1408b811634bc5f1819f1a49022e04582070302351a045cbeb02b22fca042c20d0451020e5b6814d16fd01ee0d6889c80e706a45e3407183962582035c5930195018e2c9808680c327e452781b1133d017e45788b9116622d42b3848b0289013e269833b075d012e1eb812a807b00b401e8f110002207a016c02d02420a4c11c813e8093035c69d404382ce0832016c03d02ea0594016403b88ce11a401d403d894a126c075800f02d600b6788802c80773814217403980020fc41f680390082060c06a800e80730fc402083f103e100de60381ef17d1009e013803718f6062c63b403782960644639402798f231d40c68c808047008c6368c7502fe3202011c02318d607bc63b402382b2064463740218042040200fc225043d006600c819102b2350200ccd7302fe34e200bcd091851004e6158c3f0be2311a005c0851bfe049405e4001800201ec002c001042204a400582210026001400c802303b6005c0a98f33003e06bc03081ff01ee19f433a81de802f04a401181db042204cc09482110046076c0fb80b3041e00040058221003200ec00280131fee03b42dd82b9002d008e10782110002002c11080190026008c00f803b052a001405f8169039d008e00c80050026008c00580011fee08440138039006d00ee3428e39034e165c1f68f7d00de05a45de4037842200047fb81290046002c0098005006e006409985af05a604dc17b8198807304a401b82d301da36dc0488039050a148c1168ed903fd00e611082b8806f088415980ed1d1a16ec15c8b1a804f0064002800b04420844107800d00c6009c0a0807103ba2c440678e2915a5009e0098f330032008c00582d30252084401381ff00c20bdc1254027801a0064002802300160b4c094820f004e01c414082f7042a09cc7048fa30cba197c33581d91ee2030c07840278016008c1698005012607ac333862b0926053a00cc0050026008c00582d30252000410881d503b600640a9801f01ce070c0a080930461006601180130422071c09480b3000a002c11080011fee083c2d780dd01da3a342dd8017817e316a002c0130016088409482110032075401382bd02860bf40028295011a005c7d187171d7900160118013003208440ea800b004e0af409480b305fa076c169822100023fdc2d780dd05ba010c07680df020202740c485bb0942072c245811f000a118c6338213002e017c1984005800a09dc74281c2804f04a4108801903aa076c009802300160b4c0008153003e039c04681410926024c704863b029d007e182800d0422083c01c40198422026400540138422004c0058001004600640f682ad033a04a41698db701223dc433185af1d3900660358013801608840008211041e007c18a85970626163407f869f0026009c0b08d67004a0eac00c40278d3e3d2407f401f8046002c169822100023fdc108820f099a054c1828203015a067400f83ed0b1e02040378bcd1cfa38a40d383dd1ef1007e09480ad03b60bfc266815304061a1414e80d3007a07ac104865f1e22361475a81868017007c16d802700023fdc108820f0076002c181821909de0a4408e85970b1a00dc237804b0092013c66d8e7d01420cdc7af404f88221332024c2450c0d002e01d80270422083c024800d060a2f6c7b08dc10015012600f8027004608440248117099a03e40b581f712c2093416b827b089d01260e3816b03d900ee00f8027025200041078db7099a) (ReplayFast.packedGroup 6 0x171c10e801100be10fc483819711d100460be843f14d5002e0028003019a175c01c809f01da03bc00480010b26002a006c00501de000c06685d70072027c05880ed027a164c026400b81aa171c082802f00a230e45db4007814203ba002c0050b2a00240018005000e3a9c04d833f1986171c0d48d731a7208045ff400980060022003c0030012001c0018048800f033400185d70b8e001c002809b0016037c015400b803200ec69581ef1aad001e00180070013000410240078352002400180210002001c4c7400980de05245fd400782fa22c2002c007001a001409e8062800b000c7fa8cc30006003400280cb00a6008c15040078002000c00381190052001e0038003040a00240058005035203ec043802d006a3d1406380268017000c01080830166007a004c00300ce0e3c0528009010602cc0058bbf1cde03cc721400b804201ea004c003067d001e0018021000e0024718807f00aa030c00f40098016032c09f80650db9001e662803f034603d40068005002e375c2c38d66800b000c01080050026009401980b3001a027400f4005800600840028bdb06a9001600180210062020c059806701ae061c006809d1fea330c0f9807300f5000e05680ed000a000c64880d10b2e02f2002c011000a000c00385970029001e00285970006001404d8009021e013c08d8001000d00462ca80058006004400d800b1b9a000c0028e6101fd006e00180111c6e00a2008c0cb00b60092004c0a307f210540018005015a002427480e28013000c056801101ce0022008c05d0219002607980a307f2105426d8003000a02b41ab8dc90086032c008811f09ce026c0648c3709ae3932001c039017a02bc0228003027e00242168059019600fc286801a8013021c1d0803f024d000e01c80f7001a01dc0018349021204842c9800880b70d240014045815e00e405e813d00b603fc02280cd00b21354065803f068d011601c804480b700e408d804480b300e409440578bce17c462040538b1a0372026c001040a171c04380cb05420414732804d09a203c401f80b680a3034c0678bf6809b02ec2678e6480930004010801e808f060c53540438086011c5bf8207169d011e0a882011695010e5618abf03de2ad201ec083012d00ee00c8d52806f0a2c13f8a3c805b00b461940338146020c73d4015802a00dc6ba82011a7500c60538354805b30c40c68c3c805304a4012c1110085002e045803d0116002c5f2815717d9008e05e833f0231005e01f8f668027164c2ca800c8017022c0c781bf1a4d0026056809901ee0e7c05b84d5085d001e0038085022e0122001c0230062000c71880090a7a01dc05680990122009409e8d11034600ec7ba4009815a026404880f70202009409e800100ee14f405680d3003e36444dd8f0b1eea002c00b80128007008c018800901ee0404012802d006634a469b8003073a000408b4003823a34f40238cb709ee04f467f80ad01320244236800d0202009420b813100ee01342168c97024a34fc2dd80690442014c67181c50486000c32781a1005207940448c2e8007014406086370366000c0fd815302aa02fc637405383820384712404d9a6e04f467f85e91a81011e09e8cff1c9e049469f40339c6e02b4011803101ee00ca016c0ad004600c400480f7008e00b41ca8033827210c2016c07701ea0474083800d004a04f41cf834f006600040268ffb005a048c7858e4f0016014c05483b50119014e02b80d31ab633a40298d6480af308461e8c4700a71004030404d80ee023c022c001024500ee006813d015a0264048846d0202048401d80571c4a01140d14033801a04f41cf834f00ee02b404c809108da03d408e8101004a04e408580530b9e015c71280330a26011603480e10b7500ce01980450099015e0e8802d01c2044c0814053800202b404c8091020200947ba80b90245011e71880238012009409e80571f5e016c03a80591e16001402380530046326c6a7815500e1011e29e802300d6011c0f78c95018a3382023cc9919ca011c0aa81cd121d01ae67d81ef1a0500c6018803900f901a611d860a808f103464c4025815a02f41fc8509006201ac03e4009815a002405e85091c79002601a80090a22036c07e4009825e02b40528035027a01a40128cbd195602ac00280091e8a01f4023842300f201646478ca1018b05540e68f20815702b4052812f004a32f465d80e509fa17ac65f4025815a0294195813d0156340c01280c501ca13f42f58d06818b0cac052813d004a340c01a8f450296319468081b7018a309a055c12f015a029401a80ab022a00140048f4500fa108c03c8c7700b2326c0aa8f2319cd045603a8139022902ae2f8812f014a00d46a78139021203dc1cc86550bda3542052c03500b63c9a044c0a5015602240834053886a14a40568052822304440a5812a822304b40c581111a5104b60968d3080130024008807c825b05646a4412b808606440f78d248253164c00641278a0603f208ec00d0b0e036405e811d001a0404065813901fe182400081231e4a02e2092c5ef0bda34da091c101003d02e609c813d015a00c4092815b0172094208ec03f03c5045e0e580848087010c6978d27031a34da021c0431a8e05fc6ad404382ae06ec6a740418086010201dc03b008100b60168040822b08cc020410f84a6))) (q (ReplayFast.packedGroup 3 0x156c07c8ff310d5002600280030012003c446808301b10026003809d000a000c0048163001605e4166828b11fe02f478888fd089e2372005ca6d11ce02f478882d914d628f401b844e80130274002809301b20812003c0a1013a000c448818314e1001601c80030136003c03680390006020401c80030136003c05a85971801000e0008003000a253c0b28005000203544734005800a001c0b880030002002406a82cb1f860a2403d4003800a033400680030bae00e4077800b01a6164c688400b8012001400180010b8e00e404f804101da02c4077800d0016004406685d7185a164c02b8c48802303342eb80d501d2) (q (ReplayFast.packedGroup 2 0xc000800c8007002c04f8007000a000c01e800e8017000c005800905cd002e004817702d6229a004c00900060254003800501d6155a004c0010306001400380eb1c15001e0038009003a001c004809d0016012c008804701f2060c50c4011813a001c004800b001b060c0bb88e68017000c43d832f1116) (ReplayFast.packedGroup 0 0x12))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20124 : (runProg 6 (evenMask 217) (s20124,get4 s20124 0) p20124).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [12] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [12] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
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
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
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
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s20124 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4628 u39 39) u103 103),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1169 u24 24),(R (R Z5561 u39 39) u103 103),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2150,(R (R Z6868 u64 64) u108 108),Z2150,Z2150⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R (R Z5013 u39 39) u103 103),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1424,(R (R Z5763 u39 39) u103 103),Z1424,Z1424⟩,⟨(R u45 Z2330 45),(R Z7152 u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3585⟩,⟨⟨(R u74 Z509 74),(R (R Z5167 u39 39) u103 103),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z6168 u64 64),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2550 113),Z7697,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3866⟩,⟨⟨(R u16 Z793 16),(R Z5342 u84 84),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1836,(R Z6632 u108 108),Z1836,Z1836⟩,⟨(R u120 (R u88 Z2873 88) 120),(R Z7841 u64 64),(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩,Z4230⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4905 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1307,Z5610,Z1307,Z1307⟩,⟨Z2212,Z6965,Z2212,Z2212⟩,Z3306⟩,⟨⟨Z291,Z5061,Z291,Z291⟩,⟨(R u29 Z1469 29),(R (R Z5826 u39 39) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2362 109),Z7492,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3649⟩,⟨⟨Z548,(R (R Z5214 u39 39) u103 103),Z548,Z548⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6412,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2588 49),Z7730,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z4051⟩,⟨⟨Z905,(R Z5385 u84 84),Z905,Z905⟩,⟨(R Z1866 u108 108),(R Z6708 u64 64),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u113 Z2927 113),(R (R Z4339 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4929 u39 39) u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1360,Z5658,Z1360,Z1360⟩,⟨Z2246,(R Z7020 u108 108),Z2246,Z2246⟩,Z3455⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z5096,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1497 93),(R Z6004 u108 108),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2456 u64 64),(R Z7539 u108 108),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3719⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5242,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1760,Z6524,Z1760,Z1760⟩,⟨(R u60 Z2648 60),Z7757,(R u60 Z2648 60),(R u60 Z2648 60)⟩,(R Z4128 u84 84)⟩,⟨⟨(R Z985 u84 84),Z5448,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1954,Z6795,Z1954,Z1954⟩,(R Z2998 u124 124),Z4462⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4972,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1406,(R (R Z5709 u39 39) u103 103),Z1406,Z1406⟩,⟨(R u45 Z2306 45),Z7096,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3528⟩,⟨⟨(R u74 Z488 74),Z5133,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u93 Z1531 93),(R Z6076 u108 108),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2515 113),Z7588,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3793⟩,⟨⟨Z776,(R (R Z5285 u39 39) u103 103),Z776,Z776⟩,⟨Z1820,Z6580,Z1820,Z1820⟩,⟨(R u120 Z2773 120),(R (R Z7802 u64 64) u108 108),(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z4194⟩,⟨⟨(R u93 Z1083 93),(R (R Z5513 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2030,Z6839,Z2030,Z2030⟩,(R u60 Z3055 60),Z4553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4642 u39 39) u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1200,Z5570,Z1200,Z1200⟩,⟨(R Z2160 u10 10),(R Z6882 u64 64),(R Z2160 u10 10),(R Z2160 u10 10)⟩,Z3195⟩,⟨⟨(R u65 Z227 65),Z5022,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u60 Z1431 60),Z5777,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2334 45),(R Z7162 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3594⟩,⟨⟨Z522,Z5185,Z522,Z522⟩,⟨(R u93 Z1591 93),(R Z6268 u108 108),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2554 113),(R Z7705 u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3875⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R (R (R Z5355 u39 39) u84 84) u103 103),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1842,(R Z6648 u108 108),Z1842,Z1842⟩,(R u120 Z2878 120),Z4247⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4910,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1329,(R (R Z5625 u39 39) u103 103),Z1329,Z1329⟩,⟨Z2232,(R Z6985 u108 108),Z2232,Z2232⟩,Z3333⟩,⟨⟨(R Z296 u72 72),Z5066,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u29 Z1477 29),Z5960,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2382,Z7498,Z2382,Z2382⟩,Z3658⟩,⟨⟨Z556,Z5226,Z556,Z556⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6428,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2603 113),Z7735,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z4066⟩,⟨⟨(R Z931 u84 84),(R Z5397 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1870 u108 108),Z6718,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u60 Z2947 60),Z4374⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4935,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1381,Z5667,Z1381,Z1381⟩,⟨Z2253,Z7025,Z2253,Z2253⟩,Z3464⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z5104,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨(R u29 Z1502 29),Z6016,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2485 u80 80),Z7544,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3737⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5253,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1765,Z6540,Z1765,Z1765⟩,⟨(R u49 Z2682 49),Z7770,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4147⟩,⟨⟨Z993,Z5462,Z993,Z993⟩,⟨Z1962,Z6800,Z1962,Z1962⟩,(R u63 (R u60 Z3006 60) 63),Z4487⟩⟩,⟨⟨⟨Z141,Z4981,Z141,Z141⟩,⟨Z1410,Z5720,Z1410,Z1410⟩,⟨(R u109 Z2314 109),(R Z7127 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3536⟩,⟨⟨(R u74 Z496 74),Z5141,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u93 Z1535 93),Z6092,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2519 113),Z7606,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3810⟩,⟨⟨(R u16 Z781 16),Z5292,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1824,Z6596,Z1824,Z1824⟩,⟨Z2778,(R Z7807 u64 64),Z2778,Z2778⟩,Z4203⟩,⟨⟨Z1114,Z5527,Z1114,Z1114⟩,⟨(R (R Z2051 u39 39) u56 56),(R Z6847 u64 64),(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,(R u60 Z3062 60),(R (R Z4560 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4651,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u120 (R u88 Z1242 88) 120),Z5592,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨(R u74 Z2180 74),Z6946,(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3207⟩,⟨⟨Z247,(R (R Z5034 u39 39) u103 103),Z247,Z247⟩,⟨Z1440,(R (R Z5794 u39 39) u103 103),Z1440,Z1440⟩,⟨(R u45 Z2338 45),Z7312,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3618⟩,⟨⟨Z539,(R Z5197 u84 84),Z539,Z539⟩,⟨(R u88 Z1637 88),Z6349,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2558 113),Z7710,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3879⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5368 u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1848,Z6664,Z1848,Z1848⟩,(R u120 Z2883 120),(R Z4280 u84 84)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4915,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u74 Z1343 74),Z5632,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R Z2237 u108 108),(R Z7002 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3352⟩,⟨⟨Z300,(R (R (R Z5080 u39 39) u84 84) u103 103),Z300,Z300⟩,⟨(R u93 Z1486 93),Z5980,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2395 45),Z7519,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3691⟩,⟨⟨Z565,Z5233,Z565,Z565⟩,⟨Z1735,(R Z6448 u64 64),Z1735,Z1735⟩,⟨(R u113 Z2613 113),Z7742,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4083⟩,⟨⟨Z941,Z5422,Z941,Z941⟩,⟨Z1924,Z6723,Z1924,Z1924⟩,(R u60 Z2962 60),Z4427⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4954,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1385,Z5674,Z1385,Z1385⟩,⟨(R u60 Z2259 60),(R Z7036 u64 64),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3489⟩,⟨⟨(R u8 Z366 8),Z5113,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u29 Z1506 29),Z6032,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2506 113),(R Z7550 u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3759⟩,⟨⟨(R Z721 u80 80),Z5261,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1800,Z6548,Z1800,Z1800⟩,⟨Z2734,(R Z7779 u108 108),Z2734,Z2734⟩,(R (R Z4158 u39 39) u103 103)⟩,⟨⟨Z1003,Z5476,Z1003,Z1003⟩,⟨Z1968,(R Z6811 u108 108),Z1968,Z1968⟩,Z3045,(R (R Z4523 u39 39) u103 103)⟩⟩,⟨⟨⟨Z161,Z4992,Z161,Z161⟩,⟨Z1414,(R (R Z5730 u39 39) u103 103),Z1414,Z1414⟩,⟨(R u109 Z2318 109),Z7135,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3559⟩,⟨⟨(R u74 Z500 74),Z5152,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u29 Z1555 29),Z6128,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2526 49),Z7618,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3830⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z5305,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1828,Z6606,Z1828,Z1828⟩,⟨(R u120 Z2817 120),(R Z7820 u108 108),(R u120 Z2817 120),(R u120 Z2817 120)⟩,Z4212⟩,⟨⟨Z1131,Z5540,Z1131,Z1131⟩,⟨(R u120 Z2073 120),(R Z6855 u64 64),(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u60 Z3072 60),Z4584⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4668,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1281 93),(R (R Z5600 u39 39) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2198,Z6957,Z2198,Z2198⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z267,Z5049,Z267,Z267⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5817 u39 39) u103 103),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2358 109),(R Z7363 u108 108),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3635⟩,⟨⟨Z544,(R Z5203 u84 84),Z544,Z544⟩,⟨(R Z1655 u80 80),Z6380,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2578 49),(R Z7716 u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3883⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5377 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1857,(R Z6688 u64 64),Z1857,Z1857⟩,(R u120 Z2887 120),(R Z4292 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4924,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u74 Z1349 74),Z5645,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2241,Z7014,Z2241,Z2241⟩,Z3427⟩,⟨⟨(R Z347 u72 72),(R Z5086 u84 84),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 Z1492 93),Z5996,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2421 109),Z7531,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3712⟩,⟨⟨(R u74 Z593 74),Z5238,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1751,(R Z6508 u108 108),Z1751,Z1751⟩,⟨(R u113 Z2617 113),(R Z7752 u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4099⟩,⟨⟨Z962,Z5438,Z962,Z962⟩,⟨Z1940,(R Z6730 u64 64),Z1940,Z1940⟩,(R Z2994 u124 124),Z4444⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4961,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1395,(R (R Z5682 u39 39) u103 103),Z1395,Z1395⟩,⟨(R u45 Z2298 45),Z7087,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3503⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z5127,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u29 Z1510 29),Z6064,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2510 113),Z7580,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3765⟩,⟨⟨(R Z771 u80 80),(R (R Z5277 u39 39) u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1815,Z6564,Z1815,Z1815⟩,⟨(R u120 Z2762 120),(R Z7786 u64 64),(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z4167⟩,⟨⟨(R Z1010 u24 24),Z5488,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1973,Z6829,Z1973,Z1973⟩,(R Z3049 u124 124),Z4528⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z5000,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R u60 Z1420 60),Z5745,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2323 109),(R Z7145 u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3569⟩,⟨⟨(R u74 Z504 74),Z5160,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u29 Z1565 29),Z6148,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2530 49),(R Z7632 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3860⟩,⟨⟨(R u16 Z789 16),(R Z5330 u84 84),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1832,Z6620,Z1832,Z1832⟩,⟨(R u120 Z2868 120),(R Z7830 u108 108),(R u120 Z2868 120),(R u120 Z2868 120)⟩,(R (R Z4223 u39 39) u103 103)⟩,⟨⟨Z1140,Z5552,Z1140,Z1140⟩,⟨(R u109 Z2110 109),(R Z6862 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u109 (R u93 Z3150 93) 109),Z4596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4630 u39 39) u103 103),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 Z1180 88),(R (R Z5564 u39 39) u103 103),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2157,Z6869,Z2157,Z2157⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z5016,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R u60 Z1426 60),Z5769,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2331 45),(R Z7155 u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3589⟩,⟨⟨(R u74 Z510 74),(R (R Z5170 u39 39) u103 103),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u93 Z1580 93),Z6256,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2551 113),(R Z7698 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3868⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R Z5347 u84 84),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1837,(R Z6636 u108 108),Z1837,Z1837⟩,⟨(R u120 (R u88 Z2875 88) 120),(R Z7852 u64 64),(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩,Z4231⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4906,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1309,Z5612,Z1309,Z1309⟩,⟨Z2215,Z6969,Z2215,Z2215⟩,(R u120 Z3310 120)⟩,⟨⟨Z293,Z5062,Z293,Z293⟩,⟨(R u29 Z1473 29),(R (R Z5830 u39 39) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2363 109),Z7493,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3651⟩,⟨⟨Z550,Z5216,Z550,Z550⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6416,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2590 49),(R Z7731 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z4054⟩,⟨⟨Z906,(R Z5388 u84 84),Z906,Z906⟩,⟨Z1867,(R Z6709 u64 64),Z1867,Z1867⟩,(R u113 Z2928 113),(R (R Z4340 u39 39) u103 103)⟩⟩,⟨⟨⟨Z88,Z4930,Z88,Z88⟩,⟨Z1368,Z5661,Z1368,Z1368⟩,⟨(R u60 Z2248 60),(R (R Z7021 u64 64) u108 108),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3456⟩,⟨⟨(R u8 Z354 8),Z5097,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u93 Z1498 93),Z6006,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2482 u108 108),Z7540,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3722⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5245,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1761,Z6528,Z1761,Z1761⟩,⟨(R Z2651 u56 56),(R Z7758 u64 64),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z4135⟩,⟨⟨(R Z986 u84 84),Z5449,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1956,Z6797,Z1956,Z1956⟩,Z2999,Z4464⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4974,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1407,Z5712,Z1407,Z1407⟩,⟨(R u45 Z2308 45),(R Z7106 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3530⟩,⟨⟨(R u74 Z489 74),Z5136,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u93 Z1532 93),Z6080,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2516 113),Z7591,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3794⟩,⟨⟨(R u16 Z778 16),(R (R Z5286 u39 39) u103 103),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1821,Z6584,Z1821,Z1821⟩,⟨(R u120 Z2774 120),Z7803,(R u120 Z2774 120),(R u120 Z2774 120)⟩,Z4196⟩,⟨⟨Z1091,Z5516,Z1091,Z1091⟩,⟨Z2041,Z6840,Z2041,Z2041⟩,(R u60 Z3056 60),Z4555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4643 u39 39) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1229 88),Z5579,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R Z2161 u10 10),Z6888,(R Z2161 u10 10),(R Z2161 u10 10)⟩,Z3197⟩,⟨⟨(R u65 Z232 65),(R (R Z5029 u39 39) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u60 Z1432 60),Z5781,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2335 45),(R Z7171 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3613⟩,⟨⟨Z531,(R Z5194 u84 84),Z531,Z531⟩,⟨(R u93 Z1593 93),Z6272,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2555 113),Z7706,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3876⟩,⟨⟨(R u16 Z800 16),(R Z5357 u84 84),(R u16 Z800 16),(R u16 Z800 16)⟩,⟨Z1844,(R (R Z6652 u64 64) u108 108),Z1844,Z1844⟩,(R u120 (R u88 Z2879 88) 120),Z4248⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4912,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1330 u10 10),(R (R Z5626 u39 39) u103 103),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2233,Z6989,Z2233,Z2233⟩,Z3337⟩,⟨⟨(R Z297 u72 72),Z5068,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5968,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2383 45),Z7513,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3672⟩,⟨⟨Z557,(R (R Z5227 u39 39) u103 103),Z557,Z557⟩,⟨Z1712,Z6432,Z1712,Z1712⟩,⟨(R u113 Z2604 113),Z7739,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z4078⟩,⟨⟨(R Z932 u84 84),(R Z5398 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u109 Z1905 109),Z6720,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u60 Z2949 60),(R (R Z4390 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4942 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1382,Z5670,Z1382,Z1382⟩,⟨(R u60 Z2254 60),(R Z7026 u64 64),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3465⟩,⟨⟨(R u8 Z360 8),Z5106,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u29 Z1503 29),Z6020,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z7545 u64 64),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3739⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5256,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1788 u39 39),(R Z6542 u108 108),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2713 113),Z7771,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4148⟩,⟨⟨Z997,Z5468,Z997,Z997⟩,⟨Z1963,Z6803,Z1963,Z1963⟩,(R u60 Z3009 60),Z4492⟩⟩,⟨⟨⟨(R u8 Z158 8),(R (R Z4983 u39 39) u103 103),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1411,(R (R Z5725 u39 39) u103 103),Z1411,Z1411⟩,⟨(R u109 Z2315 109),Z7128,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3538⟩,⟨⟨(R u74 Z497 74),Z5143,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u93 Z1536 93),Z6096,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2521 113),(R Z7611 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3813⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z5293,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1825,(R Z6600 u64 64),Z1825,Z1825⟩,⟨Z2785,(R Z7811 u64 64),Z2785,Z2785⟩,Z4207⟩,⟨⟨(R Z1116 u24 24),Z5530,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2067,Z6848,Z2067,Z2067⟩,(R u60 Z3066 60),Z4563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4652,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1254,Z5593,Z1254,Z1254⟩,⟨(R u74 Z2182 74),(R Z6952 u108 108),(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3208⟩,⟨⟨(R u8 Z261 8),Z5036,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1442,Z5796,Z1442,Z1442⟩,⟨(R u45 Z2339 45),Z7318,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3619⟩,⟨⟨Z541,(R Z5199 u84 84),Z541,Z541⟩,⟨(R u88 Z1641 88),Z6352,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2574,(R Z7711 u64 64),Z2574,Z2574⟩,Z3880⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5373 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1851,Z6668,Z1851,Z1851⟩,(R u120 (R u88 Z2884 88) 120),(R (R (R Z4282 u39 39) u84 84) u103 103)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4916,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1344,Z5633,Z1344,Z1344⟩,⟨(R Z2238 u108 108),(R Z7009 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3357⟩,⟨⟨(R u8 Z308 8),(R Z5081 u84 84),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u93 Z1488 93),Z5988,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z7521 u64 64),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3707⟩,⟨⟨Z574,Z5235,Z574,Z574⟩,⟨Z1736,Z6496,Z1736,Z1736⟩,⟨(R u113 Z2614 113),Z7743,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4084⟩,⟨⟨Z957,(R (R Z5423 u39 39) u103 103),Z957,Z957⟩,⟨Z1925,Z6725,Z1925,Z1925⟩,Z2965,(R (R Z4439 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4956,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1386,Z5675,Z1386,Z1386⟩,⟨(R u60 Z2261 60),Z7066,(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3495⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z5116,(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨(R u29 Z1507 29),Z6049,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2507 113),Z7554,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3760⟩,⟨⟨Z724,Z5263,Z724,Z724⟩,⟨(R Z1812 u103 103),Z6552,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2754,(R Z7780 u108 108),Z2754,Z2754⟩,(R (R Z4159 u39 39) u103 103)⟩,⟨⟨Z1004,(R (R Z5481 u39 39) u103 103),Z1004,Z1004⟩,⟨Z1969,Z6812,Z1969,Z1969⟩,(R (R Z3046 u124 124) u127 127),(R (R Z4524 u39 39) u103 103)⟩⟩,⟨⟨⟨Z165,(R (R Z4994 u39 39) u103 103),Z165,Z165⟩,⟨Z1415,Z5732,Z1415,Z1415⟩,⟨(R u109 Z2319 109),Z7137,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3563⟩,⟨⟨(R u74 Z501 74),(R (R Z5157 u39 39) u103 103),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u29 Z1556 29),Z6132,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2527 49),Z7620,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3854⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R Z5317 u84 84),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1829,Z6608,Z1829,Z1829⟩,⟨(R u120 Z2820 120),(R Z7821 u108 108),(R u120 Z2820 120),(R u120 Z2820 120)⟩,Z4215⟩,⟨⟨(R u88 Z1133 88),(R (R Z5543 u39 39) u103 103),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6856 u108 108),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,(R (R u60 Z3075 60) u64 64),(R (R Z4591 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4687,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1292 93),Z5601,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2199,(R Z6958 u64 64),Z2199,Z2199⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z281,(R Z5057 u84 84),Z281,Z281⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z5818 u39 39) u103 103),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2359 109),Z7364,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3639⟩,⟨⟨Z545,(R Z5206 u84 84),Z545,Z545⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6389,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2579 49),Z7718,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3884⟩,⟨⟨Z883,(R Z5380 u84 84),Z883,Z883⟩,⟨Z1860,Z6692,Z1860,Z1860⟩,(R u49 Z2895 49),(R Z4308 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4926,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u74 Z1352 74),Z5654,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2243,(R Z7015 u64 64),Z2243,Z2243⟩,Z3451⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z5088,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1493 93),Z5998,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2435,(R Z7532 u108 108),Z2435,Z2435⟩,Z3713⟩,⟨⟨(R u74 Z594 74),(R (R Z5239 u39 39) u103 103),(R u74 Z594 74),(R u74 Z594 74)⟩,⟨Z1755,Z6512,Z1755,Z1755⟩,⟨Z2626,(R (R Z7753 u64 64) u108 108),Z2626,Z2626⟩,Z4122⟩,⟨⟨Z979,Z5441,Z979,Z979⟩,⟨Z1943,Z6746,Z1943,Z1943⟩,(R Z2995 u124 124),Z4447⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4967,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1396,(R (R Z5685 u39 39) u103 103),Z1396,Z1396⟩,⟨(R u45 Z2301 45),Z7092,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3505⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z5129,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R u93 Z1527 93),Z6068,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2512 113),Z7582,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3767⟩,⟨⟨(R Z772 u80 80),Z5278,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1817 u103 103),(R Z6568 u64 64),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 Z2764 120),(R Z7797 u108 108),(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z4168⟩,⟨⟨(R u29 Z1044 29),Z5489,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1974,Z6830,Z1974,Z1974⟩,(R (R Z3050 u124 124) u127 127),Z4531⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z5004 u39 39) u103 103),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1421,(R (R Z5753 u39 39) u103 103),Z1421,Z1421⟩,⟨(R u109 Z2325 109),Z7146,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3570⟩,⟨⟨(R u74 Z506 74),Z5163,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6152,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2531 49),Z7688,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3861⟩,⟨⟨(R u16 Z790 16),(R (R (R Z5332 u39 39) u84 84) u103 103),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1833,Z6624,Z1833,Z1833⟩,⟨(R u120 (R u88 Z2870 88) 120),(R (R Z7831 u64 64) u108 108),(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩,(R (R Z4224 u39 39) u103 103)⟩,⟨⟨Z1148,Z5554,Z1148,Z1148⟩,⟨(R u109 Z2121 109),(R Z6863 u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u109 (R u93 Z3151 93) 109),(R (R Z4623 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4631 u39 39) u103 103),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u88 Z1181 88),Z5566,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R Z2158 u10 10),Z6871,(R Z2158 u10 10),(R Z2158 u10 10)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u65 Z221 65),Z5019,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u60 Z1428 60),Z5772,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2332 45),(R Z7156 u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3591⟩,⟨⟨(R u74 Z511 74),Z5173,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u93 Z1582 93),Z6260,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2552 113),Z7699,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3873⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R Z5353 u84 84),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1838,(R Z6640 u108 108),Z1838,Z1838⟩,(R u120 (R u88 Z2876 88) 120),Z4234⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4907,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1322,Z5615,Z1322,Z1322⟩,⟨Z2229,(R Z6970 u64 64),Z2229,Z2229⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨(R Z294 u72 72),Z5064,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u29 Z1474 29),Z5845,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2364 109),(R Z7494 u108 108),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3653⟩,⟨⟨Z551,Z5217,Z551,Z551⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6420,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2591 49),Z7733,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z4055⟩,⟨⟨Z907,(R (R (R Z5392 u39 39) u84 84) u103 103),Z907,Z907⟩,⟨(R Z1868 u108 108),(R Z6712 u64 64),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u113 Z2933 113),Z4348⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4931,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1369,(R (R Z5664 u39 39) u103 103),Z1369,Z1369⟩,⟨(R u60 Z2250 60),Z7022,(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3462⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z5100,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨(R u93 Z1499 93),Z6008,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z7542,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3733⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5249,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1762,(R Z6532 u64 64),Z1762,Z1762⟩,⟨(R u120 Z2660 120),(R Z7767 u64 64),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z4143⟩,⟨⟨Z991,Z5457,Z991,Z991⟩,⟨Z1957,Z6798,Z1957,Z1957⟩,(R u60 Z3002 60),Z4471⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4979,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1408,(R (R Z5717 u39 39) u103 103),Z1408,Z1408⟩,⟨(R (R u45 Z2312 45) u61 61),Z7119,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3531⟩,⟨⟨(R u74 Z491 74),Z5139,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u93 Z1533 93),Z6084,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2517 113),(R Z7598 u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3799⟩,⟨⟨(R u16 (R u8 Z779 8) 16),(R (R Z5287 u39 39) u103 103),(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨Z1822,Z6588,Z1822,Z1822⟩,⟨(R u120 Z2775 120),Z7805,(R u120 Z2775 120),(R u120 Z2775 120)⟩,Z4198⟩,⟨⟨Z1095,(R (R Z5524 u39 39) u103 103),Z1095,Z1095⟩,⟨(R u8 Z2045 8),(R Z6841 u108 108),(R u8 Z2045 8),(R u8 Z2045 8)⟩,(R u60 Z3060 60),Z4556⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4644 u39 39) u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u120 (R u88 Z1231 88) 120),Z5587,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨(R Z2162 u10 10),Z6890,(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3205⟩,⟨⟨(R u65 Z233 65),(R (R Z5030 u39 39) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u60 Z1433 60),(R (R Z5789 u39 39) u103 103),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2336 45),Z7309,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3614⟩,⟨⟨Z535,(R Z5195 u84 84),Z535,Z535⟩,⟨Z1606,Z6280,Z1606,Z1606⟩,⟨(R u113 Z2556 113),Z7707,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3877⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5358 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1845,Z6656,Z1845,Z1845⟩,(R u120 (R u88 Z2881 88) 120),(R Z4256 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4913 u39 39) u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1333 u10 10),(R (R Z5627 u39 39) u103 103),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2235,Z6990,Z2235,Z2235⟩,Z3339⟩,⟨⟨Z298,Z5071,Z298,Z298⟩,⟨(R u93 Z1484 93),Z5976,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z7514,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3674⟩,⟨⟨Z562,Z5229,Z562,Z562⟩,⟨Z1723,Z6440,Z1723,Z1723⟩,⟨(R u113 Z2605 113),(R Z7740 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z4079⟩,⟨⟨(R Z933 u84 84),(R Z5403 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u109 Z1906 109),Z6721,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u60 Z2958 60),(R (R Z4392 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4947 u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1383,(R (R Z5672 u39 39) u103 103),Z1383,Z1383⟩,⟨(R u60 Z2256 60),(R Z7030 u64 64),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3469⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(R (R Z5107 u39 39) u103 103),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨(R u29 Z1504 29),Z6024,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z7546 u108 108),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3756⟩,⟨⟨Z671,Z5259,Z671,Z671⟩,⟨Z1789,(R Z6544 u108 108),Z1789,Z1789⟩,⟨(R u113 Z2714 113),(R Z7775 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4151⟩,⟨⟨Z998,(R (R Z5473 u39 39) u103 103),Z998,Z998⟩,⟨Z1966,(R Z6805 u64 64),Z1966,Z1966⟩,(R u63 Z3018 63),Z4515⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4986,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1412,(R (R Z5726 u39 39) u103 103),Z1412,Z1412⟩,⟨(R u109 Z2316 109),(R Z7130 u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3540⟩,⟨⟨(R u74 Z498 74),Z5146,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1553,(R Z6100 u64 64),Z1553,Z1553⟩,⟨(R u49 Z2523 49),(R Z7612 u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3816⟩,⟨⟨(R u16 Z783 16),Z5296,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1826,(R Z6602 u108 108),Z1826,Z1826⟩,⟨Z2787,(R Z7816 u64 64),Z2787,Z2787⟩,Z4210⟩,⟨⟨(R Z1119 u24 24),(R (R Z5534 u39 39) u103 103),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u120 Z2068 120),(R Z6849 u108 108),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u60 Z3067 60),Z4567⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4655,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1255 29),Z5596,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2183 u108 108),Z6953,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3209⟩,⟨⟨(R u8 Z262 8),Z5040,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1445,Z5797,Z1445,Z1445⟩,⟨(R u109 Z2356 109),Z7353,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3632⟩,⟨⟨Z542,(R (R (R Z5200 u39 39) u84 84) u103 103),Z542,Z542⟩,⟨(R u88 Z1647 88),Z6360,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2575,(R Z7712 u108 108),Z2575,Z2575⟩,Z3881⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5374 u39 39) u84 84) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1854,(R Z6672 u64 64),Z1854,Z1854⟩,(R u120 (R u88 Z2885 88) 120),(R (R (R Z4284 u39 39) u84 84) u103 103)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4919,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u74 Z1347 74),Z5636,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2239 u108 108),Z7010,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3359⟩,⟨⟨Z340,(R Z5082 u84 84),Z340,Z340⟩,⟨(R u93 Z1489 93),Z5990,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2409 109),Z7523,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3708⟩,⟨⟨(R u16 Z582 16),Z5236,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1749,Z6500,Z1749,Z1749⟩,⟨(R u113 Z2615 113),(R Z7747 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,(R (R Z4091 u39 39) u103 103)⟩,⟨⟨Z959,Z5426,Z959,Z959⟩,⟨Z1936,Z6726,Z1936,Z1936⟩,Z2991,(R (R Z4440 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4958 u39 39) u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1389,(R (R Z5680 u39 39) u103 103),Z1389,Z1389⟩,⟨(R u60 Z2262 60),Z7084,(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3498⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(R (R Z5119 u39 39) u103 103),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨(R u29 Z1508 29),Z6052,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2508 113),Z7564,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3762⟩,⟨⟨(R u16 Z729 16),Z5266,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R Z1813 u103 103),Z6556,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2755 u56 56),(R (R Z7781 u64 64) u108 108),(R Z2755 u56 56),(R Z2755 u56 56)⟩,(R (R Z4160 u39 39) u103 103)⟩,⟨⟨Z1005,(R (R Z5483 u39 39) u103 103),Z1005,Z1005⟩,⟨Z1971,Z6813,Z1971,Z1971⟩,(R (R Z3047 u124 124) u127 127),Z4526⟩⟩,⟨⟨⟨Z176,Z4995,Z176,Z176⟩,⟨Z1416,Z5733,Z1416,Z1416⟩,⟨(R u109 Z2320 109),(R Z7138 u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3564⟩,⟨⟨(R u74 Z502 74),Z5158,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6136,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2528 49),(R Z7622 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3858⟩,⟨⟨(R u16 Z787 16),(R (R (R Z5319 u39 39) u84 84) u103 103),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1830,Z6612,Z1830,Z1830⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z7822 u64 64) u108 108),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,Z4219⟩,⟨⟨(R u88 Z1134 88),Z5546,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2083,Z6857,Z2083,Z2083⟩,(R (R u60 Z3078 60) u64 64),(R (R Z4592 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4703,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1293 93),Z5603,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2210,Z6960,Z2210,Z2210⟩,(R u120 Z3304 120)⟩,⟨⟨Z282,Z5059,Z282,Z282⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z5821 u39 39) u103 103),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2360 109),Z7395,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3642⟩,⟨⟨Z546,Z5208,Z546,Z546⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6400 u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2586 49),Z7720,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3885⟩,⟨⟨Z894,(R (R (R Z5382 u39 39) u84 84) u103 103),Z894,Z894⟩,⟨Z1863,Z6696,Z1863,Z1863⟩,(R u49 Z2908 49),Z4314⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4927,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u74 Z1353 74),(R (R Z5655 u39 39) u103 103),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2244,(R Z7016 u108 108),Z2244,Z2244⟩,Z3452⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5090,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1495 93),Z6000,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u16 Z2448 16),Z7533,(R u16 Z2448 16),(R u16 Z2448 16)⟩,Z3716⟩,⟨⟨(R u74 Z605 74),Z5240,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1756,Z6516,Z1756,Z1756⟩,⟨Z2628,Z7754,Z2628,Z2628⟩,Z4123⟩,⟨⟨(R Z983 u84 84),Z5445,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1946,(R Z6747 u64 64),Z1946,Z1946⟩,(R Z2996 u124 124),Z4448⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4968,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1400,Z5688,Z1400,Z1400⟩,⟨(R u45 Z2302 45),Z7093,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3508⟩,⟨⟨(R u65 Z446 65),(R (R Z5130 u39 39) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1529 93),Z6072,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2513 113),Z7583,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3769⟩,⟨⟨(R Z773 u80 80),Z5279,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1818,Z6572,Z1818,Z1818⟩,⟨Z2769,(R Z7800 u108 108),Z2769,Z2769⟩,Z4170⟩,⟨⟨(R u93 Z1070 93),Z5494,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1975,Z6833,Z1975,Z1975⟩,(R Z3051 u127 127),Z4532⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z5007,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u60 Z1422 60),Z5756,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2326 109),Z7150,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3574⟩,⟨⟨(R u74 Z507 74),(R (R Z5165 u39 39) u103 103),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u29 Z1567 29),Z6156,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2532 49),(R Z7690 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3863⟩,⟨⟨(R u16 (R u8 Z791 8) 16),(R Z5335 u84 84),(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨Z1834,(R Z6628 u64 64),Z1834,Z1834⟩,⟨(R u120 Z2871 120),(R (R Z7832 u64 64) u108 108),(R u120 Z2871 120),(R u120 Z2871 120)⟩,Z4227⟩,⟨⟨Z1161,(R (R Z5559 u39 39) u103 103),Z1161,Z1161⟩,⟨Z2133,(R Z6866 u108 108),Z2133,Z2133⟩,Z3158,(R (R Z4624 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4632 u39 39) u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1186,Z5567,Z1186,Z1186⟩,⟨(R Z2159 u10 10),(R Z6873 u64 64),(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R Z3183 u61 61)⟩,⟨⟨(R u65 Z226 65),(R (R Z5021 u39 39) u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u60 Z1429 60),Z5774,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2333 45),(R (R Z7157 u64 64) u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3593⟩,⟨⟨Z512,Z5176,Z512,Z512⟩,⟨(R u93 Z1590 93),Z6264,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2553 113),Z7702,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3874⟩,⟨⟨(R u16 Z796 16),(R Z5354 u84 84),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1840,(R Z6644 u108 108),Z1840,Z1840⟩,(R u120 Z2877 120),Z4246⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4909,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1328 u10 10),(R (R Z5617 u39 39) u103 103),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2230,Z6983,Z2230,Z2230⟩,Z3318⟩,⟨⟨(R Z295 u72 72),(R (R Z5065 u39 39) u103 103),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u29 Z1475 29),Z5956,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2365 109),Z7495,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3656⟩,⟨⟨Z555,Z5223,Z555,Z555⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6424 u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2602 113),(R Z7734 u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z4056⟩,⟨⟨(R Z930 u84 84),(R (R (R Z5395 u39 39) u84 84) u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1869 u108 108),Z6717,(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2946,Z4370⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4932,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1380,Z5666,Z1380,Z1380⟩,⟨(R u60 Z2252 60),Z7024,(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3463⟩,⟨⟨(R u8 Z357 8),Z5103,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u29 Z1501 29),Z6012,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2484 u80 80) u108 108),Z7543,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3735⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5252,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1763,Z6536,Z1763,Z1763⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z7769 u108 108),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z4144⟩,⟨⟨Z992,Z5459,Z992,Z992⟩,⟨Z1960,(R Z6799 u108 108),Z1960,Z1960⟩,(R u63 (R u60 Z3005 60) 63),Z4475⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4980,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1409,Z5718,Z1409,Z1409⟩,⟨(R u109 Z2313 109),Z7125,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3533⟩,⟨⟨(R u74 Z492 74),(R (R Z5140 u39 39) u103 103),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u93 Z1534 93),Z6088,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2518 113),Z7599,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3800⟩,⟨⟨(R u16 Z780 16),(R (R Z5290 u39 39) u103 103),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1823,Z6592,Z1823,Z1823⟩,⟨(R u120 Z2776 120),Z7806,(R u120 Z2776 120),(R u120 Z2776 120)⟩,Z4202⟩,⟨⟨Z1102,Z5526,Z1102,Z1102⟩,⟨(R u8 Z2048 8),Z6842,(R u8 Z2048 8),(R u8 Z2048 8)⟩,(R u60 Z3061 60),(R (R Z4559 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4650,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u120 (R u88 Z1236 88) 120),Z5591,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨(R u74 Z2171 74),(R Z6900 u64 64),(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3206⟩,⟨⟨Z244,(R (R Z5031 u39 39) u103 103),Z244,Z244⟩,⟨Z1434,(R (R Z5791 u39 39) u103 103),Z1434,Z1434⟩,⟨(R u45 Z2337 45),Z7311,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3615⟩,⟨⟨Z537,(R Z5196 u84 84),Z537,Z537⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z6292 u64 64),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2557 113),Z7709,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3878⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5365 u39 39) u84 84) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1847,Z6660,Z1847,Z1847⟩,(R u120 (R u88 Z2882 88) 120),(R Z4276 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4914,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1335,(R (R Z5630 u39 39) u103 103),Z1335,Z1335⟩,⟨(R Z2236 u108 108),Z6995,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3351⟩,⟨⟨(R Z299 u72 72),(R Z5077 u84 84),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1485 93),Z5977,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z7516,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3677⟩,⟨⟨Z564,Z5230,Z564,Z564⟩,⟨Z1733,Z6444,Z1733,Z1733⟩,⟨(R u113 Z2612 113),(R Z7741 u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z4080⟩,⟨⟨Z934,(R Z5410 u84 84),Z934,Z934⟩,⟨(R Z1920 u103 103),Z6722,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u60 Z2959 60),Z4395⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4953,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1384,Z5673,Z1384,Z1384⟩,⟨(R u60 Z2258 60),(R Z7035 u64 64),(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3488⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z5110,(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨(R u29 Z1505 29),(R Z6028 u64 64),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2505 49),(R Z7549 u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3758⟩,⟨⟨(R Z696 u10 10),(R (R Z5260 u39 39) u103 103),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨Z1799,Z6546,Z1799,Z1799⟩,⟨Z2731,(R Z7776 u108 108),Z2731,Z2731⟩,Z4152⟩,⟨⟨Z999,Z5475,Z999,Z999⟩,⟨Z1967,Z6807,Z1967,Z1967⟩,Z3041,(R (R Z4522 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4991,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1413,(R (R Z5727 u39 39) u103 103),Z1413,Z1413⟩,⟨(R u109 Z2317 109),Z7131,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3542⟩,⟨⟨(R u74 Z499 74),(R (R Z5149 u39 39) u103 103),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u29 Z1554 29),Z6120,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2525 49),(R Z7616 u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3823⟩,⟨⟨(R u16 Z784 16),Z5298,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1827,(R Z6604 u108 108),Z1827,Z1827⟩,⟨(R u63 Z2802 63),(R Z7817 u64 64),(R u63 Z2802 63),(R u63 Z2802 63)⟩,Z4211⟩,⟨⟨(R Z1121 u24 24),Z5537,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u120 Z2070 120),Z6850,(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u60 Z3068 60),Z4583⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4666,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1278,Z5599,Z1278,Z1278⟩,⟨Z2189,Z6956,Z2189,Z2189⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u8 Z263 8),Z5042,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1451,Z5800,Z1451,Z1451⟩,⟨(R u109 Z2357 109),Z7356,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3633⟩,⟨⟨Z543,(R Z5202 u84 84),Z543,Z543⟩,⟨(R u88 Z1650 88),(R Z6376 u108 108),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2576 49),(R Z7715 u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3882⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5375 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1856,Z6680,Z1856,Z1856⟩,(R u120 (R u88 Z2886 88) 120),(R Z4291 u84 84)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4923,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1348,Z5638,Z1348,Z1348⟩,⟨(R Z2240 u108 108),Z7011,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3422⟩,⟨⟨Z343,(R Z5083 u84 84),Z343,Z343⟩,⟨(R u93 Z1490 93),Z5992,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2412 109),Z7525,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3710⟩,⟨⟨Z585,Z5237,Z585,Z585⟩,⟨Z1750,Z6504,Z1750,Z1750⟩,⟨(R u113 Z2616 113),(R Z7748 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R (R Z4092 u39 39) u103 103)⟩,⟨⟨Z960,Z5432,Z960,Z960⟩,⟨Z1937,Z6729,Z1937,Z1937⟩,(R Z2993 u124 124),Z4442⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4959,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1394,(R (R Z5681 u39 39) u103 103),Z1394,Z1394⟩,⟨(R u45 Z2297 45),Z7086,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3500⟩,⟨⟨(R u1 Z420 1),Z5122,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1509 29),Z6060,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2509 113),(R Z7565 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3763⟩,⟨⟨Z750,(R (R Z5269 u39 39) u103 103),Z750,Z750⟩,⟨(R Z1814 u103 103),Z6560,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2757 u56 56),Z7785,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z4163⟩,⟨⟨Z1009,(R (R Z5486 u39 39) u103 103),Z1009,Z1009⟩,⟨Z1972,Z6815,Z1972,Z1972⟩,(R (R Z3048 u124 124) u127 127),Z4527⟩⟩,⟨⟨⟨Z182,Z4997,Z182,Z182⟩,⟨(R u60 Z1417 60),Z5736,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2322 109),Z7139,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3566⟩,⟨⟨(R u74 Z503 74),Z5159,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u29 Z1564 29),Z6140,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2529 49),Z7630,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3859⟩,⟨⟨(R u16 (R u8 Z788 8) 16),(R Z5322 u84 84),(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨Z1831,Z6616,Z1831,Z1831⟩,⟨(R u120 Z2867 120),(R Z7824 u108 108),(R u120 Z2867 120),(R u120 Z2867 120)⟩,(R (R Z4222 u39 39) u103 103)⟩,⟨⟨(R u88 Z1137 88),(R (R Z5551 u39 39) u103 103),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u45 Z2084 45),Z6861,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u109 (R u93 Z3141 93) 109),Z4593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4904,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1304,Z5606,Z1304,Z1304⟩,⟨Z2211,Z6963,Z2211,Z2211⟩,(R u120 Z3305 120)⟩,⟨⟨Z290,Z5060,Z290,Z290⟩,⟨(R u29 Z1468 29),(R (R Z5823 u39 39) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2361 109),Z7490,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3644⟩,⟨⟨Z547,Z5209,Z547,Z547⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6408,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2587 49),Z7721,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3886⟩,⟨⟨Z896,(R Z5383 u84 84),Z896,Z896⟩,⟨(R Z1865 u108 108),Z6704,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u113 Z2921 113),Z4332⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4928,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1355,Z5656,Z1355,Z1355⟩,⟨(R u60 Z2245 60),(R Z7019 u108 108),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3454⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z5094 u39 39) u103 103),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 Z1496 93),(R Z6002 u108 108),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u16 Z2453 16),Z7536,(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3718⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5241,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1759,Z6520,Z1759,Z1759⟩,⟨(R u60 Z2642 60),Z7756,(R u60 Z2642 60),(R u60 Z2642 60)⟩,Z4124⟩,⟨⟨(R Z984 u84 84),(R (R Z5446 u39 39) u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1948,Z6793,Z1948,Z1948⟩,Z2997,Z4451⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4971 u39 39) u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1403,Z5693,Z1403,Z1403⟩,⟨(R u45 Z2303 45),(R Z7094 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3527⟩,⟨⟨(R u74 Z486 74),Z5132,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u93 Z1530 93),(R Z6074 u108 108),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2514 113),Z7586,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3771⟩,⟨⟨(R Z774 u80 80),Z5280,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1819,(R Z6576 u108 108),Z1819,Z1819⟩,⟨(R u120 Z2771 120),(R Z7801 u108 108),(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z4183⟩,⟨⟨(R u93 Z1082 93),Z5501,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1976,Z6834,Z1976,Z1976⟩,(R u60 Z3054 60),Z4547⟩⟩,⟨⟨⟨(R Z191 u84 84),Z5010,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u60 Z1423 60),Z5759,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2328 109),(R Z7151 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3575⟩,⟨⟨(R u74 Z508 74),(R (R Z5166 u39 39) u103 103),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6160,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2549 113),Z7691,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3864⟩,⟨⟨(R u16 (R u8 Z792 8) 16),(R Z5340 u84 84),(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨Z1835,(R Z6630 u108 108),Z1835,Z1835⟩,⟨(R u120 Z2872 120),Z7840,(R u120 Z2872 120),(R u120 Z2872 120)⟩,Z4228⟩,⟨⟨Z1167,(R (R Z5560 u39 39) u103 103),Z1167,Z1167⟩,⟨Z2136,(R Z6867 u108 108),Z2136,Z2136⟩,(R (R Z3179 u61 61) u64 64),(R (R Z4627 u39 39) u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20124 ok20124)
