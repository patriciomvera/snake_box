import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s21866 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139646432641040) (lf 57349) (lf 57349)) (node (lf 3154485291) (lf 8264961095818015064110) (lf 3154485291) (lf 3154485291)) (lf 182526178574348) (lf 16577880243)) (node (node (lf 79791760605869320014209028) (lf 756691601501437976) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 64325255864371) (lf 76974940848136) (lf 64325255864371) (lf 64325255864371)) (lf 135804116164807) (lf 3522833)) (node (node (lf 99516339626117) (lf 7379454319987958022172) (lf 99516339626117) (lf 99516339626117)) (node (lf 105565532897448) (lf 108861583835156) (lf 105565532897448) (lf 105565532897448)) (lf 23623114840) (lf 3473749)) (node (node (lf 303139) (lf 123155906297886) (lf 303139) (lf 303139)) (node (lf 565315) (lf 1998964) (lf 565315) (lf 565315)) (lf 108807456308923179341512744) (lf 548880))) (node (node (node (lf 2483101701) (lf 1144001175226662928) (lf 2483101701) (lf 2483101701)) (node (lf 11611234445) (lf 7822284277342989189172) (lf 11611234445) (lf 11611234445)) (lf 14295916691) (lf 140204310421719)) (node (node (lf 909820592747806859) (lf 783720896249823256) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 134702859460757) (lf 129751499767816) (lf 134702859460757) (lf 134702859460757)) (lf 48933972287513) (lf 3178789)) (node (node (lf 100615985488019) (lf 8264952078723155656732) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362575925) (lf 134150485868566) (lf 4362575925) (lf 4362575925)) (lf 1990851) (lf 3490145)) (node (node (lf 99517413499013) (lf 105564391079976) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026930679425286276) (lf 9003056033251550101540) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16040943819) (lf 1144021518340046878))) (node (node (node (lf 7231862348606289805445) (lf 963865983540641808) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12819226791) (lf 109963377180726) (lf 12819226791) (lf 12819226791)) (lf 134704470319301) (lf 1720444884563509310)) (node (node (lf 17043571204103) (lf 864790088797028376) (lf 17043571204103) (lf 17043571204103)) (node (lf 135802102669491) (lf 8707691939896383438856) (lf 135802102669491) (lf 135802102669491)) (lf 1810643) (lf 3391797)) (node (node (lf 48929945346057) (lf 131951865233436) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564735) (lf 134151425392676) (lf 1564735) (lf 1564735)) (lf 15638241445) (lf 3375473)) (node (node (lf 100617059360903) (lf 8855220876281263800364) (lf 100617059360903) (lf 100617059360903)) (node (lf 1646665) (lf 127555697705016) (lf 1646665) (lf 1646665)) (lf 130307833233580) (lf 1144014369366499382))) (node (node (node (lf 11208351879) (lf 15033171984) (lf 11208351879) (lf 11208351879)) (node (lf 16174817449) (lf 116561655005256) (lf 16174817449) (lf 16174817449)) (lf 9003002018649834291348) (lf 3227907)) (node (node (lf 1543675923) (lf 963886874261880856) (lf 1543675923) (lf 1543675923)) (node (lf 31339772813353) (lf 108861046964236) (lf 31339772813353) (lf 31339772813353)) (lf 8523603999) (lf 3547567)) (node (node (lf 103364630315148) (lf 7895990176750040891422) (lf 103364630315148) (lf 103364630315148)) (node (lf 12819292319) (lf 134152767569976) (lf 12819292319) (lf 12819292319)) (lf 7986798663) (lf 3416479)) (node (node (lf 57728185999369) (lf 116559775957036) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595147913) (lf 129755660517446) (lf 128106595147913) (lf 128106595147913)) (lf 9372026984762366017710) (lf 1144031966183538774)))) (node (node (node (node (lf 1138821) (lf 783712100156669968) (lf 1138821) (lf 1138821)) (node (lf 11745452171) (lf 105564793733166) (lf 11745452171) (lf 11745452171)) (lf 14966907023) (lf 7852564533)) (node (node (lf 109960357789828) (lf 819741997224149016) (lf 109960357789828) (lf 109960357789828)) (node (lf 64325255864341) (lf 82472499068936) (lf 64325255864341) (lf 64325255864341)) (lf 9076798002144061571222) (lf 3375389)) (node (node (lf 810733704834072708) (lf 6420241642551826022428) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 516147) (lf 130851816718356) (lf 516147) (lf 516147)) (lf 106994141370981130044981282) (lf 3424599)) (node (node (lf 1351843) (lf 8264916056523206393896) (lf 1351843) (lf 1351843)) (node (lf 1614019) (lf 130856380121176) (lf 1614019) (lf 1614019)) (lf 132506789388457) (lf 116553870237720))) (node (node (node (lf 4630683653) (lf 1008898681950502928) (lf 4630683653) (lf 4630683653)) (node (lf 15906218149) (lf 109963242962996) (lf 15906218149) (lf 15906218149)) (lf 8929188018558074372242) (lf 140204310192311)) (node (node (lf 3020038157) (lf 963864884028997656) (lf 3020038157) (lf 3020038157)) (node (lf 9002857885867424759956) (lf 7969732104954111623176) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 123709622509769) (lf 3326245)) (node (node (lf 118208171532423) (lf 7822284264148849655836) (lf 118208171532423) (lf 118208171532423)) (node (lf 4094074925) (lf 108861718052886) (lf 4094074925) (lf 4094074925)) (lf 7315726437) (lf 3195235)) (node (node (lf 8412526040113757855906) (lf 9371846801737359360040) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12027736550504451858498) (lf 107763280150566) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 893035) (lf 963864884028997667))) (node (node (node (lf 2617319431) (lf 1144009971319816208) (lf 2617319431) (lf 2617319431)) (node (lf 131403384971407) (lf 123157516910646) (lf 131403384971407) (lf 131403384971407)) (lf 134704738771141) (lf 1148553160883421374)) (node (node (lf 10671480971) (lf 12080021528) (lf 10671480971) (lf 10671480971)) (node (lf 135801968418983) (lf 7969885227341442498568) (lf 135801968418983) (lf 135801968418983)) (lf 1728715) (lf 3211577)) (node (node (lf 48932092846101) (lf 7084306415907579953182) (lf 48932092846101) (lf 48932092846101)) (node (lf 8523358271) (lf 118758396592166) (lf 8523358271) (lf 8523358271)) (lf 16443547845) (lf 3277173)) (node (node (lf 8486322021408760414342) (lf 8264952087519248678956) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57730333745223) (lf 9003074058645175894072) (lf 57730333745223) (lf 57730333745223)) (lf 69826438291503) (lf 13087801408))) (node (node (node (lf 13356032135) (lf 756690501989793816) (lf 13356032135) (lf 13356032135)) (node (lf 131954281660584) (lf 139651399532616) (lf 131954281660584) (lf 131954281660584)) (lf 52232641372183) (lf 3416479)) (node (node (lf 12013723795) (lf 1080981565829988376) (lf 12013723795) (lf 12013723795)) (node (lf 31339772715033) (lf 107761535320076) (lf 31339772715033) (lf 31339772715033)) (lf 15101321375) (lf 3162439)) (node (node (lf 990895282651824268) (lf 98966650126366) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 17114325151) (lf 127556503011396) (lf 17114325151) (lf 17114325151)) (lf 16577798375) (lf 3539325)) (node (node (lf 11342766217) (lf 8855446056262632734764) (lf 11342766217) (lf 11342766217)) (node (lf 972888033719779464) (lf 8560262136579375169606) (lf 972888033719779464) (lf 972888033719779464)) (lf 202317723697256) (lf 16107044931)))) (node (node (node (node (lf 1204359) (lf 1080949679992307728) (lf 1204359) (lf 1204359)) (node (lf 24741897609229) (lf 8855401021365870575662) (lf 24741897609229) (lf 24741897609229)) (lf 130855441318030) (lf 134705544077493)) (node (node (lf 109962438189188) (lf 10603446296) (lf 109962438189188) (lf 109962438189188)) (node (lf 101716973740197) (lf 90169080578056) (lf 101716973740197) (lf 101716973740197)) (lf 1777753) (lf 3490077)) (node (node (lf 954862087519248516) (lf 9371720694350722990108) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1564861) (lf 8781532965983954173972) (lf 1564861) (lf 1564861)) (lf 1876163) (lf 3391835)) (node (node (lf 1351717) (lf 95668786282536) (lf 1351717) (lf 1351717)) (node (lf 5704851525) (lf 134156257230956) (lf 5704851525) (lf 5704851525)) (lf 1080992019110461608) (lf 783715955829489692))) (node (node (node (lf 11074084997) (lf 810742494416699408) (lf 11074084997) (lf 11074084997)) (node (lf 1433647) (lf 117659824472116) (lf 1433647) (lf 1433647)) (lf 64327403610133) (lf 1144050111280234678)) (node (node (lf 95118293049477) (lf 1144008871808172056) (lf 95118293049477) (lf 95118293049477)) (node (lf 1499191) (lf 91268592222216) (lf 1499191) (lf 1499191)) (lf 119311374647496) (lf 3326247)) (node (node (lf 963857191810515078) (lf 7822320292945868685340) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 499757) (lf 101166076067876) (lf 499757) (lf 499757)) (lf 7852630117) (lf 3211625)) (node (node (lf 30239724216359) (lf 117659019165736) (lf 30239724216359) (lf 30239724216359)) (node (lf 12027736550504384708614) (lf 135251071254566) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 7584194605) (lf 1144008871808360492))) (node (node (node (lf 2617434119) (lf 1080963973643681808) (lf 2617434119) (lf 2617434119)) (node (lf 12953444525) (lf 8265096213702441074752) (lf 12953444525) (lf 12953444525)) (lf 121510330671253) (lf 16175079617)) (node (node (lf 11745222791) (lf 963875879145439256) (lf 11745222791) (lf 11745222791)) (node (lf 7010591510958326464662) (lf 134149546344456) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14832803997) (lf 3522875)) (node (node (lf 10330573028832560988180) (lf 92369580261406) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4228243487) (lf 134151559610406) (lf 4228243487) (lf 4228243487)) (lf 1892455) (lf 3277175)) (node (node (lf 22542605918217) (lf 8264961094718503436332) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166948361) (lf 118760409858116) (lf 48933166948361) (lf 48933166948361)) (lf 16175194347) (lf 13423370312))) (node (node (node (lf 40133315338247) (lf 819740897712504856) (lf 40133315338247) (lf 40133315338247)) (node (lf 12282405043) (lf 139652204838996) (lf 12282405043) (lf 12282405043)) (lf 103367511432038939215151126) (lf 3547567)) (node (node (lf 29139004497941) (lf 16107044888) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953443865) (lf 118756785979406) (lf 35737953443865) (lf 35737953443865)) (lf 2089183) (lf 3408201)) (node (node (lf 1288081174635470870) (lf 7896071241543333707806) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1441187619047702584) (lf 127556637229126) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16040911047) (lf 3441023)) (node (node (lf 128104447402121) (lf 9372026947921477763116) (lf 128104447402121) (lf 128104447402121)) (node (lf 1044953874296242312) (lf 134156257230956) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 16175177961) (lf 85763786211344)))) (node (node (node (node (lf 1335435) (lf 783713199668314128) (lf 1335435) (lf 1335435)) (node (lf 11068532857727317475340) (lf 131953073193006) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 1728595) (lf 134705476960436)) (node (node (lf 11476770955) (lf 900812289282998296) (lf 11476770955) (lf 11476770955)) (node (lf 103916265447589) (lf 108860778528776) (lf 103916265447589) (lf 103916265447589)) (lf 53332287348761) (lf 3440927)) (node (node (lf 30238650343447) (lf 95667980976156) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564843) (lf 1228822) (lf 1564843) (lf 1564843)) (lf 1892547) (lf 3375457)) (node (node (lf 88255274414894044026257412) (lf 8264961092519480180776) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125907571875973) (lf 8560036937906308562980) (lf 125907571875973) (lf 125907571875973)) (lf 1925227) (lf 10469531676))) (node (node (node (lf 13221601413) (lf 1080958476085461008) (lf 13221601413) (lf 13221601413)) (node (lf 11142328850567594852366) (lf 139650057355316) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 12544308436063486623764) (lf 25502318652)) (node (node (lf 94568470126730) (lf 1008901980485435416) (lf 94568470126730) (lf 94568470126730)) (node (lf 65424633159703) (lf 9002758780282980319240) (lf 65424633159703) (lf 65424633159703)) (lf 778315) (lf 3457325)) (node (node (lf 13745439023113) (lf 8855401011470265925660) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559197) (lf 118758262374436) (lf 12953559197) (lf 12953559197)) (lf 6778560549) (lf 3244399)) (node (node (lf 88859811120682653817520134) (lf 131952670539816) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 118210990497927) (lf 107764488110136) (lf 118210990497927) (lf 118210990497927)) (lf 132507057823917) (lf 1144009971319988270))) (node (node (node (lf 10134560903) (lf 12885426192) (lf 10134560903) (lf 10134560903)) (node (lf 16174817455) (lf 9371909865326282195008) (lf 16174817455) (lf 16174817455)) (lf 8117540287063797563540) (lf 139654084690112)) (node (node (lf 1224988445433233416) (lf 1144019866924613656) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9076653869361651826838) (lf 9003056017858387312648) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 8523620447) (lf 3440961)) (node (node (lf 1279055281468375052) (lf 8855211861385427648542) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 12953575599) (lf 118759604551736) (lf 12953575599) (lf 12953575599)) (lf 7047274535) (lf 3187075)) (node (node (lf 57727112241161) (lf 105564659515436) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502125765) (lf 135253084520516) (lf 119310502125765) (lf 119310502125765)) (lf 16175194287) (lf 1080981565829988387))) (node (node (node (lf 40134926016521) (lf 1008892084880637976) (lf 40134926016521) (lf 40134926016521)) (node (lf 16308953267) (lf 139652339056726) (lf 16308953267) (lf 16308953267)) (lf 122610110881991) (lf 3375377)) (node (node (lf 46732801187861) (lf 7084261378811794538524) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107974313) (lf 90169885884436) (lf 101717107974313) (lf 101717107974313)) (lf 193520556818520) (lf 3490125)) (node (node (lf 122056462221454) (lf 8265105202209998159902) (lf 122056462221454) (lf 122056462221454)) (node (lf 1581247) (lf 1769560) (lf 1581247) (lf 1581247)) (lf 15503777959) (lf 105564055535632)) (node (node (lf 15637881001) (lf 8855247898978539700270) (lf 15637881001) (lf 15637881001)) (lf 7315480589) (lf 7986896947) (lf 100059182202896))))) (node (node (node (node (node (lf 286727) (lf 711654505045000208) (lf 286727) (lf 286727)) (node (lf 11745468587) (lf 100067235512366) (lf 11745468587) (lf 11745468587)) (lf 182526178525196) (lf 1108019665060905138)) (node (node (lf 110512261111943) (lf 774706000279355416) (lf 110512261111943) (lf 110512261111943)) (node (lf 64324987412517) (lf 81372987424776) (lf 64324987412517) (lf 64324987412517)) (lf 135804116066455) (lf 3408153)) (node (node (lf 117108525670533) (lf 7822176177757792567324) (lf 117108525670533) (lf 117108525670533)) (node (lf 105565532881064) (lf 1212436) (lf 105565532881064) (lf 105565532881064)) (lf 15101321433) (lf 3490133)) (node (node (lf 319523) (lf 131951999451166) (lf 319523) (lf 319523)) (node (lf 581699) (lf 2015350) (lf 581699) (lf 581699)) (lf 13282128667113555558440) (lf 1597456))) (node (node (node (lf 1409392645) (lf 774711497837576208) (lf 1409392645) (lf 1409392645)) (node (lf 15906218155) (lf 8265006135112823734324) (lf 15906218155) (lf 15906218155)) (lf 16309215443) (lf 140204310421687)) (node (node (lf 1155085) (lf 810742494416699416) (lf 1155085) (lf 1155085)) (node (lf 134702322458773) (lf 134149546344456) (lf 134702322458773) (lf 134702322458773)) (lf 53332287234073) (lf 3195173)) (node (node (lf 118208171532435) (lf 98966515908636) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362575917) (lf 91269531746326) (lf 4362575917) (lf 4362575917)) (lf 1990819) (lf 3514795)) (node (node (lf 125906229502117) (lf 8265042157312772997160) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670170696942895236) (lf 101166210285606) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16040943787) (lf 11275624488))) (node (node (node (lf 1105927) (lf 1008901980485435408) (lf 1105927) (lf 1105927)) (node (lf 11745419407) (lf 116560447045686) (lf 11745419407) (lf 11745419407)) (lf 117112149942421) (lf 1720444884026638398)) (node (node (lf 25840603766799) (lf 900818886352863256) (lf 25840603766799) (lf 25840603766799)) (node (lf 135802505339063) (lf 107761266884616) (lf 135802505339063) (lf 135802505339063)) (lf 1810635) (lf 3424565)) (node (node (lf 48932092846103) (lf 139648446742556) (lf 48932092846103) (lf 48932092846103)) (node (lf 4362592311) (lf 101166210285606) (lf 4362592311) (lf 4362592311)) (lf 16443613413) (lf 3408241)) (node (node (lf 6715398561535624495238) (lf 95669054717996) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 48933166964805) (lf 129754720993336) (lf 48933166964805) (lf 48933166964805)) (lf 131957302001836) (lf 954868679756505152))) (node (node (node (lf 13355835527) (lf 16107044880) (lf 13355835527) (lf 13355835527)) (node (lf 105564794618024) (lf 117661166649416) (lf 105564794618024) (lf 105564794618024)) (lf 1761367) (lf 3293443)) (node (node (lf 10134659219) (lf 1008922871206674456) (lf 10134659219) (lf 10134659219)) (node (lf 31339772813337) (lf 1146892) (lf 31339772813337) (lf 31339772813337)) (lf 15101321431) (lf 3178821)) (node (node (lf 120956816359564) (lf 95668115193886) (lf 120956816359564) (lf 120956816359564)) (node (lf 17114325175) (lf 108864805060676) (lf 17114325175) (lf 17114325175)) (lf 7986798631) (lf 3441021)) (node (node (lf 10920940896786378440712) (lf 8855401020266358947884) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 119310502109321) (lf 130855172161606) (lf 119310502109321) (lf 119310502109321)) (lf 1974385) (lf 15033172035)))) (node (node (node (node (lf 1204357) (lf 819740897712504848) (lf 1204357) (lf 1204357)) (node (lf 15772016811) (lf 109962840309806) (lf 15772016811) (lf 15772016811)) (lf 16040648847) (lf 7852433461)) (node (node (lf 900812293645844612) (lf 963857187447488536) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 64324987297813) (lf 6789077433839769534472) (lf 64324987297813) (lf 64324987297813)) (lf 9076770979996205891734) (lf 3391773)) (node (node (lf 954848892909928580) (lf 7895981168451274506268) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 516139) (lf 134150351650836) (lf 516139) (lf 516139)) (lf 1892581) (lf 3490135)) (node (node (lf 1368227) (lf 7379481348182792060968) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 134154915053656) (lf 1630403) (lf 1630403)) (lf 128108474212521) (lf 1335320))) (node (node (node (lf 4630814725) (lf 1080956277062172688) (lf 4630814725) (lf 4630814725)) (node (lf 12684992653) (lf 8265096207105371308084) (lf 12684992653) (lf 12684992653)) (lf 1744981) (lf 135805189939383)) (node (node (lf 1946263557) (lf 1008900880973791256) (lf 1946263557) (lf 1946263557)) (node (lf 9002839869819446395028) (lf 8560027915313891016712) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 123709622493385) (lf 3162407)) (node (node (lf 118209782210711) (lf 7896071240443822080028) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094074909) (lf 118757322850326) (lf 4094074909) (lf 4094074909)) (lf 7852597349) (lf 3228003)) (node (node (lf 8412490009117514285188) (lf 8265096200508301541416) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12027664485213765386246) (lf 108862791794726) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 7315742765) (lf 1080958476085649452))) (node (node (node (lf 4764803079) (lf 12080021520) (lf 4764803079) (lf 4764803079)) (node (lf 131403384938639) (lf 131953610063926) (lf 131403384938639) (lf 131403384938639)) (lf 119311307415701) (lf 17114734817)) (node (node (lf 11745222795) (lf 1008906378532012056) (lf 11745222795) (lf 11745222795)) (node (lf 135801968418967) (lf 118756383326216) (lf 135801968418967) (lf 135801968418967)) (lf 122060556353738) (lf 3277113)) (node (node (lf 48932092846089) (lf 7379454321087469649950) (lf 48932092846089) (lf 48932092846089)) (node (lf 4228309039) (lf 127554489745446) (lf 4228309039) (lf 4228309039)) (lf 16443547813) (lf 3162487)) (node (node (lf 8486322024707295297670) (lf 98967589650476) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964745) (lf 9003083065844430651448) (lf 48933166964745) (lf 48933166964745)) (lf 13503584177088541573222) (lf 1144019866924638272))) (node (node (node (lf 1122313) (lf 774704900767711256) (lf 1122313) (lf 1122313)) (node (lf 131954281644200) (lf 117661971955796) (lf 131954281644200) (lf 131954281644200)) (lf 65426780905495) (lf 3449251)) (node (node (lf 14161207443) (lf 14362001432) (lf 14161207443) (lf 14161207443)) (node (lf 35737953542185) (lf 82472901722126) (lf 35737953542185) (lf 35737953542185)) (lf 1827031) (lf 3211591)) (node (node (lf 1302559) (lf 8264961087021922041886) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 134153572876356) (lf 1581121) (lf 1581121)) (lf 15638257863) (lf 3359103)) (node (node (lf 15637749927) (lf 123156845821996) (lf 15637749927) (lf 15637749927)) (node (lf 1044945627757707400) (lf 127557845188696) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16175194349) (lf 16107724912)))) (node (node (node (node (lf 1335431) (lf 10469212176) (lf 1335431) (lf 1335431)) (node (lf 59926403915789) (lf 117659421818926) (lf 59926403915789) (lf 59926403915789)) (lf 130856783528078) (lf 134706416615636)) (node (node (lf 1006739467) (lf 1144001175226662936) (lf 1006739467) (lf 1006739467)) (node (lf 101716973740181) (lf 91268592222216) (lf 101716973740181) (lf 101716973740181)) (lf 53332287348821) (lf 3522845)) (node (node (lf 1237015) (lf 6715398554930970476572) (lf 1237015) (lf 1237015)) (node (lf 1548467) (lf 9002983966861419020308) (lf 1548467) (lf 1548467)) (lf 1876131) (lf 3440987)) (node (node (lf 29140078370853) (lf 7822230227550390878248) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115941660810297348) (lf 134156391448686) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1049465172316979368) (lf 954848888547205148))) (node (node (node (lf 13221568645) (lf 819749693805658128) (lf 13221568645) (lf 13221568645)) (node (lf 61026049777679) (lf 123157382692916) (lf 61026049777679) (lf 61026049777679)) (lf 64327135043605) (lf 1112522164304265398)) (node (node (lf 774704907278172292) (lf 819750793317302296) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 31339772698647) (lf 7969741112153366380552) (lf 31339772698647) (lf 31339772698647)) (lf 123159866687688) (lf 3457321)) (node (node (lf 963870386419851410) (lf 109961632350236) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 499741) (lf 107763145932836) (lf 499741) (lf 499741)) (lf 7315693605) (lf 3228009)) (node (node (lf 30239321546759) (lf 8855446054063609479208) (lf 30239321546759) (lf 30239321546759)) (node (lf 14430052551) (lf 8560262118987189125158) (lf 14430052551) (lf 14430052551)) (lf 893029) (lf 1080959575597277230))) (node (node (node (lf 4764917767) (lf 12214255632) (lf 4764917767) (lf 4764917767)) (node (lf 16174669997) (lf 116561118134336) (lf 16174669997) (lf 16174669997)) (lf 134705007206549) (lf 17047617760)) (node (node (lf 11745353871) (lf 1008911876090232856) (lf 11745353871) (lf 11745353871)) (node (lf 9076653869361651925158) (lf 135249057988616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 123160135106716) (lf 3350935)) (node (node (lf 10330573028832560988168) (lf 7084324430306089467934) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 8523341871) (lf 107764488110136) (lf 8523341871) (lf 8523341871)) (lf 7449944167) (lf 3309943)) (node (node (lf 57727112241189) (lf 100067101294636) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259970569) (lf 127556503011396) (lf 57729259970569) (lf 57729259970569)) (lf 16175194343) (lf 14227767331))) (node (node (node (lf 13745036271621) (lf 864776894657298456) (lf 13745036271621) (lf 13745036271621)) (node (lf 12148170899) (lf 123159664394326) (lf 12148170899) (lf 12148170899)) (lf 103367511405016791359471638) (lf 3293449)) (node (node (lf 46731190542357) (lf 1144046255204073496) (lf 46731190542357) (lf 46731190542357)) (node (lf 94298575369917379513745432) (lf 129751902421006) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (lf 1826975) (lf 3457353)) (node (node (lf 1288081174635470862) (lf 105563719991326) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 175926223028284) (lf 129755660517446) (lf 175926223028284) (lf 175926223028284)) (lf 16040911015) (lf 3506559)) (node (node (lf 12416524453) (lf 139649520484396) (lf 12416524453) (lf 12416524453)) (lf 1663051) (lf 1974509) (lf 94560952975376)))) (node (node (node (node (lf 1597579) (lf 864777994168942608) (lf 1597579) (lf 1597579)) (node (lf 11068532865973856059404) (lf 139649654702126) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 5839167571) (lf 2023543)) (node (node (lf 13624254603) (lf 1008898681950502936) (lf 13624254603) (lf 13624254603)) (node (lf 103916265447573) (lf 1114120) (lf 103916265447573) (lf 103916265447573)) (lf 48934106505241) (lf 3473695)) (node (node (lf 47830836387863) (lf 9371729701549977747484) (lf 47830836387863) (lf 47830836387863)) (node (lf 1466539) (lf 118757322850326) (lf 1466539) (lf 1466539)) (lf 1990891) (lf 3408225)) (node (node (lf 99517413531813) (lf 100066832859176) (lf 99517413531813) (lf 99517413531813)) (node (lf 125908377182341) (lf 9002758795676143108132) (lf 125908377182341) (lf 125908377182341)) (lf 7449976939) (lf 13087506460))) (node (node (node (lf 11074183301) (lf 11543085072) (lf 11074183301) (lf 11074183301)) (node (lf 11142328850567594819598) (lf 8265006136212335362102) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 119311307530437) (lf 25502253116)) (node (node (lf 94568470126724) (lf 1080959575597105176) (lf 94568470126724) (lf 94568470126724)) (node (lf 93694038668630720082395158) (lf 101164197019656) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 680011) (lf 3359023)) (node (node (lf 31337759301653) (lf 117658213859356) (lf 31337759301653) (lf 31337759301653)) (node (lf 12685058221) (lf 127554355527716) (lf 12685058221) (lf 12685058221)) (lf 15906709733) (lf 3285391)) (node (node (lf 88859811120685952352403462) (lf 139649252048936) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503909063) (lf 108863999754296) (lf 15503909063) (lf 15503909063)) (lf 131957302051044) (lf 12080144436))) (node (node (node (lf 11208302727) (lf 13422362640) (lf 11208302727) (lf 11208302727)) (node (lf 12953428137) (lf 123158187999296) (lf 12953428137) (lf 12953428137)) (lf 9003002018649834406036) (lf 16107962560)) (node (node (lf 149534722342924) (lf 954873077803057176) (lf 149534722342924) (lf 149534722342924)) (node (lf 9076653868811560468630) (lf 81373255860236) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6510338079) (lf 3473729)) (node (node (lf 156132597465100) (lf 94568603549726) (lf 156132597465100) (lf 156132597465100)) (node (lf 12953575583) (lf 127555697705016) (lf 12953575583) (lf 12953575583)) (lf 7986864231) (lf 3219847)) (node (node (lf 31338833158153) (lf 109962706092076) (lf 31338833158153) (lf 31338833158153)) (node (lf 110514274869385) (lf 8560262135479863541828) (lf 110514274869385) (lf 110514274869385)) (lf 17114718443) (lf 1080981565829988419))) (node (node (node (lf 40134926082057) (lf 1080949679992307736) (lf 40134926082057) (lf 40134926082057)) (node (lf 8929043885775664726162) (lf 131956428636256) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 135804250415303) (lf 3408145)) (node (node (lf 99516339626131) (lf 86871887822876) (lf 99516339626131) (lf 99516339626131)) (node (lf 106115288719529) (lf 91269397528596) (lf 106115288719529) (lf 106115288719529)) (lf 193520556818520) (lf 3375445)) (node (node (lf 122058542669974) (lf 8855401012569777553438) (lf 122058542669974) (lf 122058542669974)) (node (lf 12953559225) (lf 1900648) (lf 12953559225) (lf 12953559225)) (lf 1908841) (lf 116553870237712)) (node (node (lf 15637749897) (lf 98967723868206) (lf 15637749897) (lf 15637749897)) (lf 7315431437) (lf 16577896691) (lf 105557411430416))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 756690501989793808) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611234443) (lf 7896071250339426730030) (lf 11611234443) (lf 11611234443)) (lf 16040681671) (lf 2007157)) (node (node (lf 110512261111941) (lf 783713199668314136) (lf 110512261111941) (lf 110512261111941)) (node (lf 31339638464533) (lf 6124985639985762959368) (lf 31339638464533) (lf 31339638464533)) (lf 9076798002144061571270) (lf 3424537)) (node (node (lf 117110136348821) (lf 8264898035527627112476) (lf 117110136348821) (lf 117110136348821)) (node (lf 516157) (lf 118757188632596) (lf 516157) (lf 516157)) (lf 15101305049) (lf 3359063)) (node (node (lf 352291) (lf 139648580960286) (lf 352291) (lf 352291)) (node (lf 614467) (lf 127557845188696) (lf 614467) (lf 614467)) (lf 132506789404873) (lf 85766403489816))) (node (node (node (lf 2483134469) (lf 864783491727163408) (lf 2483134469) (lf 2483134469)) (node (lf 95119232770189) (lf 105565196386356) (lf 95119232770189) (lf 95119232770189)) (lf 14430134419) (lf 140204310323415)) (node (node (lf 24740957921293) (lf 819749693805658136) (lf 24740957921293) (lf 24740957921293)) (node (lf 6936804533563976614036) (lf 6125057697579801018376) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 123709622509781) (lf 3260709)) (node (node (lf 118209782145171) (lf 7379517370382741323804) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362575901) (lf 101165136543766) (lf 4362575901) (lf 4362575901)) (lf 8929278100447367282850) (lf 3539297)) (node (node (lf 125906229436549) (lf 8855337967672552390696) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026937276495052932) (lf 8560118003799113007142) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 15772246187) (lf 11274838056))) (node (node (node (lf 1006706695) (lf 1080959575597105168) (lf 1006706695) (lf 1006706695)) (node (lf 16040452263) (lf 8265105215404137693238) (lf 16040452263) (lf 16040452263)) (lf 134705007239381) (lf 17114783983)) (node (node (lf 9961448974183116652550) (lf 1008905279020367896) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 101717107859607) (lf 7969876220142187741192) (lf 101717107859607) (lf 101717107859607)) (lf 1827027) (lf 3359031)) (node (node (lf 31337759285257) (lf 6346436652957855711262) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362592303) (lf 108862791794726) (lf 4362592303) (lf 4362592303)) (lf 15906676933) (lf 3457393)) (node (node (lf 8486322024707362447522) (lf 6715425585324827770924) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57729259987013) (lf 9002983986652628320312) (lf 57729259987013) (lf 57729259987013)) (lf 1957999) (lf 963875879145463872))) (node (node (node (lf 11208417415) (lf 17046683664) (lf 11208417415) (lf 11208417415)) (node (lf 131953073684648) (lf 123158724870216) (lf 131953073684648) (lf 131953073684648)) (lf 65426915254343) (lf 3326211)) (node (node (lf 12013707411) (lf 14227767320) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558569) (lf 118756651761676) (lf 35737953558569) (lf 35737953558569)) (lf 1843423) (lf 3195205)) (node (node (lf 120958896808084) (lf 9371729702649489375262) (lf 120958896808084) (lf 120958896808084)) (node (lf 12819226783) (lf 1605700) (lf 12819226783) (lf 12819226783)) (lf 6912794663) (lf 3473789)) (node (node (lf 11342766245) (lf 117659287601196) (lf 11342766245) (lf 11342766245)) (node (lf 128107668906121) (lf 134153707094086) (lf 128107668906121) (lf 128107668906121)) (lf 62129856946281) (lf 15033983072)))) (node (node (node (node (lf 1335429) (lf 864776894657298448) (lf 1335429) (lf 1335429)) (node (lf 8633859947400709554314) (lf 8265096203806836424750) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 130856783528134) (lf 13724904574675183108148)) (node (node (lf 900812293645844612) (lf 1008893184392282136) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 93089501971846011145191444) (lf 82472499068936) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 9076798002144061472918) (lf 3440925)) (node (node (lf 954862087519248530) (lf 8855211860285916020764) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 417835) (lf 8707691946493453205524) (lf 417835) (lf 417835)) (lf 1925349) (lf 3539287)) (node (node (lf 1400995) (lf 8264925063722461151272) (lf 1400995) (lf 1400995)) (node (lf 1663171) (lf 135254426697816) (lf 1663171) (lf 1663171)) (lf 132506789159081) (lf 548888))) (node (node (node (lf 9463472261) (lf 11274616848) (lf 9463472261) (lf 9463472261)) (node (lf 15906218125) (lf 116560312827956) (lf 15906218125) (lf 15906218125)) (lf 64327403610181) (lf 1144050111280365782)) (node (node (lf 3020136461) (lf 1080958476085461016) (lf 3020136461) (lf 3020136461)) (node (lf 9002857884217955877012) (lf 9002749773083725561864) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1008925627905638600) (lf 3211559)) (node (node (lf 118209782145159) (lf 8265006121918684200988) (lf 118209782145159) (lf 118209782145159)) (node (lf 499765) (lf 129752439291926) (lf 499765) (lf 499765)) (lf 7047258181) (lf 3260771)) (node (node (lf 8412526040113556504708) (lf 116559507521576) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736542807803314182) (lf 129753513033766) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 925805) (lf 11544059948))) (node (node (node (lf 1543626759) (lf 864791188308672528) (lf 1543626759) (lf 1543626759)) (node (lf 8781505959233624260750) (lf 139650191573046) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 134704738771093) (lf 17114734785)) (node (node (lf 96217938911367) (lf 12214255640) (lf 96217938911367) (lf 96217938911367)) (node (lf 135802505322663) (lf 127552476479496) (lf 135802505322663) (lf 135802505322663)) (lf 15101305045) (lf 3359035)) (node (node (lf 10330428896601853558792) (lf 8264898036627138740254) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4228309023) (lf 129753513033766) (lf 4228309023) (lf 4228309023)) (lf 15369543845) (lf 3211639)) (node (node (lf 1384489) (lf 7084369473998944649260) (lf 1384489) (lf 1384489)) (node (lf 57729259986953) (lf 108864805060676) (lf 57729259986953) (lf 57729259986953)) (lf 13503521126143666995246) (lf 13422362659))) (node (node (node (lf 13745036271623) (lf 783712100156669976) (lf 13745036271623) (lf 13745036271623)) (node (lf 1466419) (lf 123159530176596) (lf 1466419) (lf 1466419)) (lf 103367511432038939215151174) (lf 3482023)) (node (node (lf 945853788350218387) (lf 15033171992) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 35737953542169) (lf 101164599672846) (lf 35737953542169) (lf 35737953542169)) (lf 17114587351) (lf 3293511)) (node (node (lf 1288063580368977934) (lf 100066161770526) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1441187619047702584) (lf 1622086) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15638257831) (lf 3383707)) (node (node (lf 101716168335497) (lf 9371954890327439704108) (lf 101716168335497) (lf 101716168335497)) (node (lf 8560262138234951729288) (lf 129756868477016) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16175194345) (lf 17046683715)))) (node (node (node (node (lf 1597575) (lf 756691601501437968) (lf 1597575) (lf 1597575)) (node (lf 11068316684945203691532) (lf 9371909855430677545006) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 130856783495310) (lf 134706416615604)) (node (node (lf 9814001136676590682123) (lf 783718697226534936) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 134702591025331) (lf 101164197019656) (lf 134702591025331) (lf 134702591025331)) (lf 48934106603545) (lf 3359007)) (node (node (lf 17044108140563) (lf 7084333436405832597532) (lf 17044108140563) (lf 17044108140563)) (node (lf 1548459) (lf 91269531746326) (lf 1548459) (lf 1548459)) (lf 1925351) (lf 3539291)) (node (node (lf 88255274378863047984037892) (lf 8264952085320225423400) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377215173) (lf 6789149506826970382372) (lf 125908377215173) (lf 125908377215173)) (lf 1080992019110232232) (lf 1080949679992627228))) (node (node (node (lf 10000375941) (lf 864785690750451728) (lf 10000375941) (lf 10000375941)) (node (lf 11142112669538808283150) (lf 9371954894725486215220) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 12544308436063486623812) (lf 1144050110474928310)) (node (node (lf 85771370446980) (lf 864786790262095896) (lf 85771370446980) (lf 85771370446980)) (node (lf 65424767508519) (lf 8560036922513145774088) (lf 65424767508519) (lf 65424767508519)) (lf 123159866671304) (lf 3375405)) (node (node (lf 963870385950048390) (lf 8265096193911231774748) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953559221) (lf 108862657576996) (lf 12953559221) (lf 12953559221)) (lf 7852564549) (lf 3309929)) (node (node (lf 56628540153895) (lf 123156577386536) (lf 56628540153895) (lf 56628540153895)) (node (lf 15503794375) (lf 8707908129171172032550) (lf 15503794375) (lf 15503794375)) (lf 892973) (lf 11677491246))) (node (node (node (lf 4765048839) (lf 963875879145439248) (lf 4765048839) (lf 4765048839)) (node (lf 12953444521) (lf 8855401031261475225664) (lf 12953444521) (lf 12953444521)) (lf 134704470204565) (lf 17047617728)) (node (node (lf 783713206178758790) (lf 1080969471201902616) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076653869361651925142) (lf 8560262102494514708488) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1826911) (lf 3375425)) (node (node (lf 10330573028832560971784) (lf 7379472335485979164702) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 8523341855) (lf 108863999754296) (lf 8523341855) (lf 8523341855)) (lf 7986815079) (lf 3342711)) (node (node (lf 31338833174537) (lf 7896071249239915102252) (lf 31338833174537) (lf 31338833174537)) (node (lf 57730333745161) (lf 129755526299716) (lf 57730333745161) (lf 57730333745161)) (lf 17114734831) (lf 14227767363))) (node (node (node (lf 22541666230281) (lf 900805692213133336) (lf 22541666230281) (lf 22541666230281)) (node (lf 16308936883) (lf 131955757547606) (lf 16308936883) (lf 16308936883)) (lf 103367511432038939215052822) (lf 3490059)) (node (node (lf 29138736029701) (lf 17046683672) (lf 29138736029701) (lf 29138736029701)) (node (lf 11511025036863824265240) (lf 134149948997646) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 17114587295) (lf 3391821)) (node (node (lf 105014031999119) (lf 109961766567966) (lf 105014031999119) (lf 105014031999119)) (node (lf 175926223028280) (lf 130855172161606) (lf 175926223028280) (lf 175926223028280)) (lf 16577781959) (lf 3539327)) (node (node (lf 11342749833) (lf 7896017207143898185774) (lf 11342749833) (lf 11342749833)) (lf 1925323) (lf 1974505) (lf 95660598820880)))) (node (node (node (node (lf 7158066364012550996100) (lf 1080950779503951888) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532865973856010252) (lf 8264961099116549947444) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 14430150867) (lf 69826975031351)) (node (node (lf 11476787339) (lf 1080956277062172696) (lf 11476787339) (lf 11476787339)) (node (lf 101716973625493) (lf 118756383326216) (lf 101716973625493) (lf 101716973625493)) (lf 53332287332425) (lf 3490079)) (node (node (lf 47832447000599) (lf 7084360458003596869660) (lf 47832447000599) (lf 47832447000599)) (node (lf 104466222563498) (lf 127553416003606) (lf 104466222563498) (lf 104466222563498)) (lf 1925315) (lf 3440993)) (node (node (lf 99517145063557) (lf 7822284270745919422504) (lf 99517145063557) (lf 99517145063557)) (node (lf 1026937276696404162) (lf 8560118002699601379364) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 16040960235) (lf 10603749406))) (node (node (node (lf 13221666949) (lf 819750793317302288) (lf 13221666949) (lf 13221666949)) (node (lf 11745452199) (lf 105565330604086) (lf 11745452199) (lf 11745452199)) (lf 134704738771155) (lf 208914994790460)) (node (node (lf 1171471) (lf 11677319192) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407855638) (lf 7969822176946659196936) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 190221820510282) (lf 3457327)) (node (node (lf 48929945346069) (lf 9371909845535072895004) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685058205) (lf 129753378816036) (lf 12685058205) (lf 12685058205)) (lf 16443580645) (lf 3309935)) (node (node (lf 100617059377319) (lf 7895990184446622285868) (lf 100617059377319) (lf 100617059377319)) (node (lf 14430036103) (lf 9002902921859335503928) (lf 14430036103) (lf 14430036103)) (lf 1080994218402152620) (lf 1144013269854871604))) (node (node (node (lf 13355786375) (lf 14227767312) (lf 13355786375) (lf 13355786375)) (node (lf 16174653609) (lf 131954281152576) (lf 16174653609) (lf 16174653609)) (lf 9002984002601856041108) (lf 3187075)) (node (node (lf 149534722342920) (lf 1008916274136809496) (lf 149534722342920) (lf 149534722342920)) (node (lf 1515577) (lf 82472767504396) (lf 1515577) (lf 1515577)) (lf 8523604055) (lf 3506497)) (node (node (lf 156134677913620) (lf 6715398556030482104350) (lf 156134677913620) (lf 156134677913620)) (node (lf 17114341567) (lf 129754720993336) (lf 17114341567) (lf 17114341567)) (lf 7449927751) (lf 3375485)) (node (node (lf 57728185999397) (lf 8265096202707324796972) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107668906183) (lf 118760544075846) (lf 128107668906183) (lf 128107668906183)) (lf 17114718439) (lf 14362632278))) (node (node (node (lf 79791760605869319544422404) (lf 10469212184) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1482805) (lf 139653010145376) (lf 1482805) (lf 1482805)) (lf 119311441649815) (lf 3457297)) (node (node (lf 117108525670547) (lf 6346436651858344083484) (lf 117108525670547) (lf 117108525670547)) (node (lf 105565532897460) (lf 101165002326036) (lf 105565532897460) (lf 105565532897460)) (lf 193520556818520) (lf 3391829)) (node (node (lf 122058542669966) (lf 117658348077086) (lf 122058542669966) (lf 122058542669966)) (node (lf 1581245) (lf 1933420) (lf 1581245) (lf 1581245)) (lf 13282160193960349040712) (lf 131948912074768)) (node (node (lf 8560118005452542083208) (lf 7084369475098456277038) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 182526178574404) (lf 16443662547) (lf 131948911722512))))) (node (node (node (node (node (lf 1106053) (lf 774704900767711248) (lf 1106053) (lf 1106053)) (node (lf 15772000427) (lf 8265006131814288850990) (lf 15772000427) (lf 15772000427)) (lf 13624729743) (lf 7852679221)) (node (node (lf 92368171745412) (lf 810734797835190296) (lf 92368171745412) (lf 92368171745412)) (node (lf 64325255864357) (lf 8707529810309797806088) (lf 64325255864357) (lf 64325255864357)) (lf 8191327264458147414166) (lf 3490073)) (node (node (lf 117110136283269) (lf 92369446043676) (lf 117110136283269) (lf 117110136283269)) (node (lf 499755) (lf 129752305074196) (lf 499755) (lf 499755)) (lf 123709958095064) (lf 3408215)) (node (node (lf 417827) (lf 7895981175048344272936) (lf 417827) (lf 417827)) (node (lf 680003) (lf 129756868477016) (lf 680003) (lf 680003)) (lf 132506789388489) (lf 95660598911000))) (node (node (node (lf 2483200005) (lf 900812289282998288) (lf 2483200005) (lf 2483200005)) (node (lf 11611185293) (lf 7822320306140008218676) (lf 11611185293) (lf 11611185293)) (lf 16309182611) (lf 140204310323383)) (node (node (lf 1946296333) (lf 864785690750451736) (lf 1946296333) (lf 1946296333)) (node (lf 9002857885867424759972) (lf 6789140484234552836104) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 119311441764553) (lf 3309861)) (node (node (lf 100615985488007) (lf 100066027552796) (lf 100615985488007) (lf 100615985488007)) (node (lf 532541) (lf 107762206408726) (lf 532541) (lf 532541)) (lf 1876069) (lf 3162467)) (node (node (lf 6641602578041397330052) (lf 109962437656616) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630279) (lf 8707691956389057855526) (lf 1630279) (lf 1630279)) (lf 1071986469458493610) (lf 783720904101576748))) (node (node (node (lf 1543577607) (lf 11677319184) (lf 1543577607) (lf 1543577607)) (node (lf 96218744414351) (lf 117659958689846) (lf 96218744414351) (lf 96218744414351)) (lf 121510599237781) (lf 17114783935)) (node (node (lf 96217938911371) (lf 1080962874132037656) (lf 96217938911371) (lf 96217938911371)) (node (lf 135802102669463) (lf 108860778528776) (lf 135802102669463) (lf 135802102669463)) (lf 1827019) (lf 3424567)) (node (node (lf 48929945329673) (lf 6420223629252828135454) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362592287) (lf 1359910) (lf 4362592287) (lf 4362592287)) (lf 15906676901) (lf 3482023)) (node (node (lf 8486285992611741450374) (lf 7896017206044386557996) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 40136939708425) (lf 8707908139066776682552) (lf 40136939708425) (lf 40136939708425)) (lf 69826572574767) (lf 12885450816))) (node (node (node (lf 13355901063) (lf 711654505045000216) (lf 13355901063) (lf 13355901063)) (node (lf 131954281660588) (lf 131954818023496) (lf 131954281660588) (lf 131954281660588)) (lf 65426915254295) (lf 3350935)) (node (node (lf 14161191059) (lf 1008923970718318616) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558553) (lf 129751768203276) (lf 35737953558553) (lf 35737953558553)) (lf 17114603743) (lf 3342661)) (node (node (lf 120958896808076) (lf 8264952079822667284510) (lf 120958896808076) (lf 120958896808076)) (node (lf 17114325167) (lf 118760409858116) (lf 17114325167) (lf 17114325167)) (lf 16040927463) (lf 3506557)) (node (node (lf 12416524455) (lf 9371909854331165917228) (lf 12416524455) (lf 12416524455)) (node (lf 1044953874296258756) (lf 135253218738246) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 202317723713644) (lf 16107462768)))) (node (node (node (node (lf 1138823) (lf 900805692213133328) (lf 1138823) (lf 1138823)) (node (lf 1417261) (lf 116559910174766) (lf 1417261) (lf 1417261)) (lf 122059348295822) (lf 134706483601589)) (node (node (lf 109962438189190) (lf 1080950779503951896) (lf 109962438189190) (lf 109962438189190)) (node (lf 93091568025198314593337364) (lf 9076473698983914684424) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 9076798001593970114710) (lf 3473693)) (node (node (lf 954862087049461892) (lf 94568469331996) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1414164371881738282) (lf 8560172037099036901396) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 1990885) (lf 3359067)) (node (node (lf 1466531) (lf 8855220874082240544808) (lf 1466531) (lf 1466531)) (node (lf 1728707) (lf 129757942218856) (lf 1728707) (lf 1728707)) (lf 1080992019110461640) (lf 1597464))) (node (node (node (lf 10000343173) (lf 1144006672784883728) (lf 10000343173) (lf 10000343173)) (node (lf 8707709974640019669132) (lf 8265105214304626065460) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 48933972254741) (lf 1144050111280365750)) (node (node (lf 95118293049483) (lf 11543085080) (lf 95118293049483) (lf 95118293049483)) (node (lf 9002857885867424645268) (lf 6789149491433807593480) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 123159866687700) (lf 3309863)) (node (node (lf 819742003734659206) (lf 105563585773596) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4094009373) (lf 91270471270436) (lf 4094009373) (lf 4094009373)) (lf 7047258149) (lf 3178857)) (node (node (lf 1368103) (lf 9371900844932887904296) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 134151559610406) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7584194605) (lf 11543273516))) (node (node (node (lf 2617368583) (lf 1008906378532012048) (lf 2617368583) (lf 2617368583)) (node (lf 11745468585) (lf 109964048269376) (lf 11745468585) (lf 11745468585)) (lf 134705007206597) (lf 17114603713)) (node (node (lf 10671480967) (lf 954868679756480536) (lf 10671480967) (lf 10671480967)) (node (lf 135801968320663) (lf 129751499767816) (lf 135801968320663) (lf 135801968320663)) (lf 15101304989) (lf 3391803)) (node (node (lf 10330573011789929414664) (lf 8855193846986918133790) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8523341879) (lf 130853024677926) (lf 8523341879) (lf 8523341879)) (lf 9003074085041038983332) (lf 3252619)) (node (node (lf 31338833174565) (lf 7896026213243641315372) (lf 31338833174565) (lf 31338833174565)) (node (lf 57730333745221) (lf 7969885260326791331908) (lf 57730333745221) (lf 57730333745221)) (lf 13503584176538450182190) (lf 13422362691))) (node (node (node (lf 22541129293831) (lf 810733698323546136) (lf 22541129293831) (lf 22541129293831)) (node (lf 3691421747) (lf 131955623329876) (lf 3691421747) (lf 3691421747)) (lf 103366625961301253300994070) (lf 3514795)) (node (node (lf 1220629) (lf 1144037459110920216) (lf 1220629) (lf 1220629)) (node (lf 31339638497305) (lf 1163278) (lf 31339638497305) (lf 31339638497305)) (lf 14967038111) (lf 3342663)) (node (node (lf 1288081172555022350) (lf 7379562407478526738462) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1441187619047702584) (lf 118760544075846) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16577847527) (lf 3408255)) (node (node (lf 128105521160359) (lf 131952938975276) (lf 128105521160359) (lf 128105521160359)) (node (lf 1044953874296258696) (lf 135255500439656) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 1974511) (lf 17047249022)))) (node (node (node (node (lf 1204363) (lf 774706000279355408) (lf 1204363) (lf 1204363)) (node (lf 11068532865973856059428) (lf 123156980039726) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 1071978770662473870) (lf 134706416484532)) (node (node (lf 9597722763) (lf 810740295393411096) (lf 9597722763) (lf 9597722763)) (node (lf 99517816152213) (lf 107761266884616) (lf 99517816152213) (lf 99517816152213)) (lf 53332287348809) (lf 3408159)) (node (node (lf 47830433718291) (lf 7895990175650529263644) (lf 47830433718291) (lf 47830433718291)) (node (lf 1564851) (lf 101165136543766) (lf 1564851) (lf 1564851)) (lf 1990887) (lf 3318163)) (node (node (lf 88255274414891845003001860) (lf 98967321215016) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 117111478853765) (lf 7969741127546529169444) (lf 117111478853765) (lf 117111478853765)) (lf 1080992018976014504) (lf 1080971123422527516))) (node (node (node (lf 11074117765) (lf 900814488306286608) (lf 11074117765) (lf 11074117765)) (node (lf 11142328842320922066958) (lf 131953475846196) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 12544182333624451366932) (lf 25502318700)) (node (node (lf 94567463469188) (lf 963865983540641816) (lf 94567463469188) (lf 94567463469188)) (node (lf 65424767508503) (lf 8707610875103090622472) (lf 65424767508503) (lf 65424767508503)) (lf 778323) (lf 3391789)) (node (node (lf 963870386419851398) (lf 116558702215196) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12953559213) (lf 1343524) (lf 12953559213) (lf 12953559213)) (lf 7852564517) (lf 3342697)) (node (node (lf 88859811084653856798556166) (lf 9371954888128416448552) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512007) (lf 9003056034351061729318) (lf 13490512007) (lf 13490512007)) (lf 132507057873069) (lf 13087653934))) (node (node (node (lf 9597689991) (lf 1008911876090232848) (lf 9597689991) (lf 9597689991)) (node (lf 16174669993) (lf 117660629778496) (lf 16174669993) (lf 16174669993)) (lf 9003002018649834406084) (lf 17047486656)) (node (node (lf 9346855575561) (lf 12885426200) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076626847213796245654) (lf 8707908112678497615880) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6510338135) (lf 3408193)) (node (node (lf 1286173) (lf 7895981169550786134046) (lf 1286173) (lf 1286173)) (node (lf 12953575607) (lf 1507384) (lf 12953575607) (lf 12953575607)) (lf 7047274567) (lf 3449251)) (node (node (lf 57728185999399) (lf 8265006130714777223212) (lf 57728185999399) (lf 57728185999399)) (node (lf 12101460469257547055112) (lf 134153572876356) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 140203907735727) (lf 14228676692))) (node (node (node (lf 40133852274697) (lf 963856087935844376) (lf 40133852274697) (lf 40133852274697)) (node (lf 12282388627) (lf 9372026971011221946454) (lf 12282388627) (lf 12282388627)) (lf 119311441748167) (lf 3244303)) (node (node (lf 46732801155093) (lf 6346391615862070296604) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115288719541) (lf 82473304375316) (lf 106115288719541) (lf 106115288719541)) (lf 1843297) (lf 3457357)) (node (node (lf 104464276177038) (lf 116558836432926) (lf 104464276177038) (lf 104464276177038)) (node (lf 175926223011896) (lf 134153707094086) (lf 175926223011896) (lf 175926223011896)) (lf 16577781927) (lf 89620801110032)) (node (node (lf 12416524425) (lf 8264952088618760306734) (lf 12416524425) (lf 12416524425)) (lf 1663115) (lf 7986913395) (lf 98959536357392)))) (node (node (node (node (lf 1089541) (lf 10603446288) (lf 1089541) (lf 1089541)) (node (lf 11611234469) (lf 100067638165556) (lf 11611234469) (lf 11611234469)) (lf 16309199059) (lf 13798700558169410289718)) (node (node (lf 13624270987) (lf 11274616856) (lf 13624270987) (lf 13624270987)) (node (lf 103915996881045) (lf 127552476479496) (lf 103915996881045) (lf 103915996881045)) (lf 53332287332377) (lf 3522847)) (node (node (lf 47832447049751) (lf 7379508363183486566428) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548349) (lf 129752439291926) (lf 1548349) (lf 1548349)) (lf 1925283) (lf 3473761)) (node (node (lf 125906229469349) (lf 8265006128515753967656) (lf 125906229469349) (lf 125906229469349)) (node (lf 954873085387358340) (lf 8560262117887677497380) (lf 954873085387358340) (lf 954873085387358340)) (lf 15906726091) (lf 13087522846))) (node (node (node (lf 13221798021) (lf 864786790262095888) (lf 13221798021) (lf 13221798021)) (node (lf 11745452175) (lf 7822320307239519846454) (lf 11745452175) (lf 11745452175)) (lf 119311307530389) (lf 2089087)) (node (node (lf 17043571204107) (lf 1144009971319816216) (lf 17043571204107) (lf 17043571204107)) (node (lf 101717107957911) (lf 8560117987306438590472) (lf 101717107957911) (lf 101717107957911)) (lf 1827037) (lf 3375413)) (node (node (lf 31337759301641) (lf 123155772080156) (lf 31337759301641) (lf 31337759301641)) (node (lf 12684992669) (lf 130852890460196) (lf 12684992669) (lf 12684992669)) (lf 15638241477) (lf 3342703)) (node (node (lf 100616656707719) (lf 8264925065921484406828) (lf 100616656707719) (lf 100616656707719)) (node (lf 8486466154191170060422) (lf 118759604551736) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 131957302050988) (lf 12214362166))) (node (node (node (lf 10134610055) (lf 14362001424) (lf 10134610055) (lf 10134610055)) (node (lf 16174817453) (lf 139650862661696) (lf 16174817453) (lf 16174817453)) (lf 9003002017000365523092) (lf 3219847)) (node (node (lf 149534722326536) (lf 13422362648) (lf 149534722326536) (lf 149534722326536)) (node (lf 35737953558581) (lf 101164465455116) (lf 35737953558581) (lf 35737953558581)) (lf 6376054815) (lf 3522881)) (node (node (lf 156134677913612) (lf 7084333437505344225310) (lf 156134677913612) (lf 156134677913612)) (node (lf 12819292335) (lf 130854232637496) (lf 12819292335) (lf 12819292335)) (lf 7449927719) (lf 3391869)) (node (node (lf 57727112224777) (lf 8855392013067104190508) (lf 57727112224777) (lf 57727112224777)) (node (lf 119310502125705) (lf 127556637229126) (lf 119310502125705) (lf 119310502125705)) (lf 17114718383) (lf 14362001475))) (node (node (node (lf 79791760605869320014209030) (lf 1144000075715018776) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 31339638579237) (lf 76974940848136) (lf 31339638579237) (lf 31339638579237)) (lf 135804250415255) (lf 3490065)) (node (node (lf 117110136283283) (lf 6641584557038233780252) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717040857256) (lf 107762072190996) (lf 101717040857256) (lf 101717040857256)) (lf 23623114846) (lf 3424597)) (node (node (lf 999903581552427150) (lf 9371909846634584522782) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1581241) (lf 1949806) (lf 1581241) (lf 1581241)) (lf 13282160193960349040680) (lf 1335312)) (node (node (lf 1400875) (lf 7896026214343152943150) (lf 1400875) (lf 1400875)) (lf 182523896823820) (lf 16577880275) (lf 196624))))))
set_option maxRecDepth 524288 in
private def p21866 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x33f6264848e8dfb1d8437e445198520db2221c45108850e4e1c0839299f7060c0dc4c9b80ca062c1678c9a99f3026c265474f8bbe011a1eec06707b910fe21f84ca88131024265473f8716019c24183be8b9f060c2af82330b3606e439f85ce83df13640f74415893a2392208c411098e105239cc74f0e710236017808c8e7f1ac4369873e8d9b1db4366830e87570e0c1d54cf7856633aa67ac02f011130de0c58c3688c300bc043445d88ba130423043a387120e8a679c4d102c50b0e26484c709090a6e14d830285270a6c149831c8103060c04042c185820b0c1154cd98a7e16423adc757193d0f762b5838b07ba33623acc4f10c910b3616482cd06391ca63ad87290a1107260c581c88e971d643a54c8583060124040c563190901fe03f8001010133c6345869699df060c2b182b9037133b62b681eb0bea1642675c1830aca06e2021c56d008533a60fb808e99cf0da427a817a845708ac110831c992715bc3228c9319cb146c2f0448d8a36184a245c48b098a1232671c5fb0a921492670c4b5076612ba339c7170ce5337e02c808c85b315d402e83be85af0b5c18b82d899bb00b431a4cdb8c2609d42e146778e9e19da66cc47d077d335e0058007025d0abe003813085570abc18982aa99ab13641aa8cd38c82334634e8170999f13ac1d98484999b13342718506986f01a461b4ccb805a021c00780b6826f04dc57e814716b104de0a2814b160904ce09b8011026533261758cbe998b33146638b3b03b62d6a663c1df03c22cc2662ca9f152a07745484cc3831200dc0d34cc1868e136c3424cbf91920bc45124cbd997a2c145ac813b163532f665e8afd02862bda65ec149027a2c5a65dc0e30211186630589368c2f133425585068b87186428786168b7f170c28685be997302a462f85b5043632de3b286b98e8e1ae265ac16301c63072659c415081a027c06a45578aae160a0d6c54d0359110e22184ca8167025c0594cb18bf61852657c5fb0a921852656c311195713a40be4ca9819200720e5c36106ca072a653c35f05a1329607181309947142c28685e0832b0604012821303293286071810e993f025c06a4c9d89d6132a31ac097016d18c631885170c6903ae07584ca991f03f46474c9b8aee072a64bc4bf192d32662728507192f130c2064c95871213341d2475789e605ea368c30f0dc21b42363c2bd0ee21d5c3634c938ade19143174c91871215241d284d108aa0592647c4d102c930f61b28c3c991b13a42834c8b812e02d220fc41f0c0532260c682050039321e32285e0990b0ad40dc4c8380261492640c565075b0e0c1d647498e761d2263fc271063931f608582ac98f700f40854c798d561cba37fc7570dfd31de2ef80d5081d31d629285ff099531ce27b865a98e3159c2c8475f868a0dba334c75f0cd21c6c27e4c6f864a0dc21d4c383075131b635086e98eb21ba2635c181032931a6272850698cf17f42654c658406027406a40bb81c6042a05cc0b9001202ea342c68509f9318e1a6811902e131861a28c5698bf0cc42da863a987f0c9c26b86a389fe1a161b986678e421c8c36e41118b5a3052086c66b0d310246086800b0221023e0488007011d197e02c808e858b00f41cf41ef89fe07963218071980e1c62037c7570d09011e1b38648808b14fc1ce404383160b140f781c88007012c5b680471632012c022800315de30fc5bf400380de01c402480450086000c0008aef168e090c0c5857918be30ec0e38b7b058a07942a98b57166e14bc333858316ca1cc432f86a3032e09f4142828716062e0422a85490c31317e0c5856d03d6071a123c09d048e035262ec53d0b2109e613c831c98b709c41694c59807a043a62bc32706e51b2639b86c898ab0ddc054890e98a7038c09a46cb8e761b2a628c389031200fc00e4c4f8a8a0e72621c54d007e0e8239bc75b0d451aa6072831c8ccf154c29680030002160c0548737032a090633386a8847b090411e831c8ce31a7c27f86710e491a566218694989b072c2b985770c91312e2bb81c89893062c0e54c4781d204ba622c4cf1805310e3b687189883040c07e801c987f102c5b6470b8e1613fa61ec4f301a605f261dc18b0af2072a61cc5fb0c251b963ad86e4986f15e40e447058eda1c1261ac68b0e351ade3b086b68e17304438d47098e461c2a335c66b0e1130ce19c81668e8b1d142f346c38d861d5c3b14c318ad2163a2cbc50b0c5d16562ca850b0b2d1dae34887668e8b1dac3b687408cdb19b43a24c2f865e308a616cc070eb930ae0c6818f063930a636b868b8ec21a2a33fcc1f06dd19be337867e81d703ac0bd46c18ec21b02613c38d071e132a609c41b08e117a660985e8984b03bc302845a984716bc31d4c2184e2080c19d831c983f304436b4c1d82ce058c19e810e8eeb1a84355c7590d551c9e3ba836f0dbf19c436f465d8cba1c9c28446bd8e8e1af260dc2390e821aee3b686ba9833038c00e4c17883a116a60ac5e70c76304e3a18c118ec21d7a607c34706e630360b98c0b8daa30263b686948d3b1dcc391869c980f1db43b54c058ed61db436a4c03867e059a600c34517ff0c941b980a50dba057c348c66f0d212ff606d8bfb8d161d8433d4377815a029c41d437586ee0c141ba4bf9864a05725fbc4db068e05c25fac2e706860dd25f9c3f50819) (q (ReplayFast.packedGroup 6 0x204a411c38b0819203e40780ad106d1abe40280ad10451a9e2b685908b7b14ec2de86738a2a163a0cac6af0dda0ec2001c1950d4e19cc0014ddf8dda1cf26eec4db1b85376e1c584169bb30d1c1b84dd7823605ba6eac0ad02bd374e24e885a9ba30e3c1c584868b4316842654dcf89a2027c2654dcd824604a400e4dcb8916123c20e84b49b93107425384589b8f0d84277812b02f5371628080db0d031a043924dc382e6087634a84fc8433087418382189b83301c60483551b5605cc2e280bd082d33f62758cfd082d335620e84eb0766129c66784870c36044c66a4dbf865e02940af4cdb99b60a926dec063091d36ee3348c5e9b7330143204db78d7608d20e2c577038936d610087209b6710940764db180c2070a6d7c2010b6202b410d47638e7e1cac169443988721d8a6d6c5c71b570d5427086429b530fdc0504da78a8e06aa6c0c0ef1b01339628b8ce49b4b133c6344d598402356235ac6cd0d6a085a0d4c5470351368e2da863c88731bfc21c41c18382329a6d0c6230c4e16de2dc85b70a4935f61a486408e130cb4305863888e31c2423847438e8a179c25c8d7d0e85367e0cd82a49b3b171c3214d9b84e20aa26cccc1f0c71365e33f86389b2b186c08982d69b2706fc1684d9186de363e60f863a87fb1b4c1fe4d8d8b5a0ff2361c32d0d8618e26c5c1c5187617742084d898ae607126c3c19b054d361620e84869b070eec2924d818c0a0aa26bfc5ad0c6d358e2878d628e8b1d143214d7d8dea10026bdc3550c821a740b94d7981e20572361c6c3051d35de25c84009aeb04140b24d7394ce12845374d71887a132a6b7c4cf1a2d35b630e8640898b131422b4d6b84de1b323b9c77307fd35a62b681c48ee71bdc34747098e121dca369c6d30ecd359e3b286f70801359634586829ac7146c2dd444d889a170a0d3c03b034d3586089861b05a9357e2a081a89abb133c6194d5b899e059a684c0a9018605cc06d8c198cfa1a6a1f0c3e11a110bd66a7828705e9092e02f8c1880ff0184125407d89de05ea001c07d000601fa219c7350b010ebe21983ae8ea301843a842f3827e0acc1794d598d9a1ad410d454d806e06aa1d1c54d0745355e277817c9aab00e41cf4d538a9a00fc1d245a3831a0c7223cc5a303190e8e01f83a288ef11e423b84ca9aa3112c1624409880e10226a7c2870a6e065a364c27105a90bd636482f49a9b15e40e34d4b843e0c726a4c051056633ea367c6ff0d9d155e01583c50aae065a6a3c27106be0b522abc7370e62155a64ec41d193935162628506850b00ac29c8d45050a09063738241032d351621783928cef159c33b4d438a9a06aa6a0c059010d34fe01881a69a7b016c0f480869a771cdc0cb4d3990be2184249885c8497092c2b98c488ea3092c3a84601803a048406a4447884e1804076443f888e10fa69bc4fd0cc21c6a69ac271054934ce2bb81c69a63126442f4d2f84161492676c53d19d9115622a83a49a5b14542dd4d2b81320632694c35b0e59349e11882649a4b0d8c18e4d238d162fe215fc2bf026934860168086989f1ba46274d1f89ea05f268ec0ff01d90ebe29a8392818b04741d74005800a031268dc271054d34662b485929a2f0ce40b24d1586b605da689c36102ed344613980ec8cef17b42c740058cee0012263c4c70a0d343e0f4805b0489343627481789a1717d42ca4d0980ba1c8a681c53f074133ae27a817e8dcb13cc0bc452d99d614b401487310dca0e4a67bc3f7082533ae2968580836f06dc6274ce38a8a0e82664c4c50992103a65cc059011131361b08caa8edb133c0b141b78dde1ac40db476198d213946824245848a1d462b981c68e8f13cc1b4817c8e7704c409a83610e5b13cc0be472b8af20efa391c56b077d160e03285828b9f0f6c681404f809e173a390c33119711c5e0c58c4c8e2b0e24671471380aa33da370c36b199106660c08198832f06040cb41bb830606ea1d7c383075d06de0c181b687630e0c1d8469f8dc21a7a349c6e10d251a063708680812b1c8c04a47038e461c8237cc7230e051b4e39186f88d0f1c8c34346658da61992331c7170cc51bb638b86ec8def1d1c37b46f38e8e1bca359c7470d6519f63a3867c8cc31d84330430f8ec20c3a37ac7610de919d63b686748d8b1db436247118e761d42284c72d0a111c3e3958508897b1c5425e46cf8e2612f233ac70f0979198638884bc861f1b3c18740958cea0252002c6610009198e33180048ccb19940024c8d899e3232666c4a51999320602a8cea85b30e2c16c41cb8316072a0d6c189035906562998194989f015464042c587120b12123c389189d01161c48044841b0184123418d831a08320e3c18b038d07160c581c4835306240d441ab831206aa0e1c18b03850e7e1c4839e874b0e241d243bf87160efa13dc18f04f510a61c78428834f06240d34d07866618e21d0c38907410e761c4839c98970194625474f89e21d3a39fc5750e7d010e0328042987701a461d4c438712310a2c1c18b038604ac06a42ff85fe0cd418041b98ab2060c2c181b89a0b130c2094d0380660e2c2a483a08afb17942be4d0187be0e2c23d82d8984312fc261840e86f70d7c610429b86f60a6a358c6d30d6133fe06a8263193e09a404e8cdf8be608ba63cc03307c6337a2c1cc790b05312e0c582cf1895) (ReplayFast.packedGroup 6 0x3b2c4da4eb78676016475b80869da307745974eb783423ada767c33b034204041524ecd8afa296a765c57d04b6296a764c05902693b1e00581348d3b171c721869d1b55364e0938d928afb0dac2be46738a7619cc2dd4ec589ba36722bec65b04a615f2609c49518253b0e09582d49d83054c75dc11302f515f612e8ebb0af938ce53284a114d91c5e2688e328afb09f42be808f136a1c5c476807514ca3b0453e8ea789d60d8c3148ea69d8312cc539849b1539232e6c488ca9d7f13846314cfd80ca33f275ec00703851c5e75d8716933333242434717860209f42be808f064e1ccc54a89990e2e01d44da48dd80ea01dc4d148cb987636c42084717811e22e4465889b11de23740d8871700f22aba75dc63f0cad3ae612e83009d6f00bc1524eb59d5e04d24ccc08f13322a54759c07500f22372758c4f506d2347a757c27301c60a9211cc0bd04713ab619386389d57195c2f784ed1d5318a432442c786c213d40bd82c71d4f17543244ea58d721a6a751c31704e632a40be4ea1864a3a6a70bc33b1c2e0a92105c20b0b4d397e72f84869d3f0ecc1f44e9d833a0a9274dc4511bd51c5e1b484f51b121c5c3a44e99931a030c4a64e978766104274ac7651b4535867018d6102e13a4e0c78e629d231dac1d74c4b8bbe312a6cccd9906e53a2e7458372840f081c18e4e4389c2390a747c66f01b93a3630282aa9d171b5c3458dea9d13015c0454e739ce60572743c605057d32a60678ca89d0b0b9473a45cf8b9e1162741c6d70d16399e1938dea888f0d440b94421866638fc0ae40cd819a399a076c33d04e603ec07682a9088e10843094e8185d239d2716c0c306a238b273fc57d14b5362e6d88d8a9cfb2bb46d88b429ceb06c45a14e3f8ed6341a5afc6b90d1d1cce4da82e51491161e10f82a68afb29f45198e3f0cb6161c2f183c10baa39d45af85f30bea2d745ad859b0aa6172c39c87330af939ee64f80070c6939c65f98411019206322dcc33b0b72068c1174e5580ca071a6dbc34518c208046db86d48b0f0d8c19385d50b0e13c432486291cdd368624a8a6c8b0f13d43a488231caa18a4313836304e20cec615831d1b42081c7188587034639241528e69095e097438a83f11ce20f9a73cc613055139de07d8101003939d652482e711d939ce61483729ce30edc2304e6f930229cc47683471bea302c1b94e6d86e639ae36b8c111c3d1c5e64d871700c233aa68fc71700c2347a473c8e7023e2232734c31b062a0a9a733c0c70039376e1c68dda948b232c522811b12d5399613a860280770a9c154803b03551a1e34386dc98970d9c3a4820301a6350c1278c4b0499169e1fa85a69cc709cc00e4e3f9c7e296a730c3311b7e1dac31d4e318c4e38c2337c66f0db938fe53e8a330cb638fc72a4e5f8992103272ec5750c65011e02384cb0aea17fc24086329a5f0d9c31386231a5d396e5bd8b3703a62d1a72cc03907e1395e0b28e5102cd34be6158d2f0639392e1a28e4a9cab389c4f54e5380c20722728c035016d393e0b38165006a18d2726cc2906e936862ea84f106c636843244e4b86862802723c275063938fe2fa825d1c7e0d8c1804e43818605ca71fc5d51c86094c71f8e4715dd39261ca86110a9d391e50b80c3130138fe278864904ba0cec1488cff00ae0edc5f983eb1c7e0fba722c50f0a1618ca71fc3010c52188c3138e3f18d9390e278825d06d219240bd82c70601390670b82ac9c7f0e542574e3d863a30ac103852490470e344114e299bc6318a4ccc98d113626644a683451bc638a2148c33b0522352a71dc017026938e602b8cea9c6f02740c64e3585220c723a4c4f506d21922306c60d0e921422719c10502d138c631185249c1713447054e158b6a3852717c2c702f538b626f81729c570d1c0b94e29818604640b64e27864e317c390876906161b7c1b94e2586c20c72711c33d1ae9388608f84df02e117a62d685e91c3f16b431d4e1d8e5606ac01883f09c3730bc3b58dbe9c330bc41ba4e17863608ba70ac0a9043517462e885d30a49384e19e81649b2302f4684c4eb082516061a88d088ab315642c04025864e3642001c02500050bce0ea82f28aaf14e42ab4ded8a920e726cec3531b39375e26b8dec8afb154c2be428b8a6e0a2a6c3c4df1bad35ee2708d7a9af30cac6bc42bf8676361a074c0e9057d38461978dd49c0713847014d6d869e35b21d7c33302bd00a601483ae9c1f01646524da38662368a6bac4d11ae937e61ad8caa9a8713cc6fc44558a921152395c03f1a8501a6034872a835b00fc0d64e0d88461492705c16502ce025c6204e09820605a2703c7691c0b1b7c6304e0386aa19026c0c3330d1630440ae8d811a0d38060798dff866605726fec1bd194d35b626e8d6c9bf70c8c1b64df986ca034c0bf4df789ae13f2689c12b1a2537d626f811b02e137ce24c85009be313f46f7c0710c8137b62498c129bd7029c0af4ceb86d233aa0e5c1cb02f5115601e84548afb14a42be4da7823604744b6428b8516065a641c1f3055106e615981b8848314e40158240836f01540db4241875e0a2c1204c6d802a320a0dbc565036d0eb663683ac8e171c2c31d4c6b8452369a3bac77518d537a627081728b0314a40ec85809bcf0c946604de5866618ea6f1cc0b06e135360348d4c9bc31ae436d483786ee))) (q (ReplayFast.packedGroup 6 0x36767088c291e0d30b66ce8c2d1c3d3d3e616863a9d6f330c0d3816085930b2411e4a4582363ada473c8e71489303e1938c0e9e9b0c9c2f44f4b89a2059a636c01318da149262ec05718ba02224bccf3f025d239e4bc88e69e9330ac6544f4789a211627a2c22b02c13d0e7918ec89e8300c40434f3f802e004406a4f3d839e2cda636cc6d0036035276fc40b07cd3aee5768edf15291d7e19382df0e12307c3af4e7589e63aea704c4d1067e02c47044a6d8c1629b2721c35b0ead24d61a98e4285c303c449a423b85c239d2108c32904220a1c13f823a9e770c8419189c89e7300e431a4ef99cde08e263ac57518e937f60048017021d334e1af81bd06aa13846fe8cd305a509b634b869b061e1af41368ef904693cde61e82669e6b16b42da89e89e6717543a440138032004c06a42bd85c60af26b5c34b1ad53c9627885251c6217743244f1f86663c9278ac3551e3d341625f8d048c070d2478a4427884e180a781cf0314913cc600b80b48d87182c07b86c29d170c947454f2f87660fba49ac0f712693cb61968e1e9e573c9c3b587089e530bb42288d789e0b00b405a4ea98b5a1d0a1a7c50b0bc10b5608e834e84ef09dc16a46d18c521d3a363c3631d5118f61a38f0688f33c14346428986660a22124c24908f10d3e1a7861d0d8e35b211dc6d10c7908de11d830b046d0a263458c1102ba0a246834f27865603e40ae4f259da61dac70f4e21869a3882084c02f00220422791c00b0022021a770cee116b53c861c7838908ad3c7601b803505493c0e30e8a729d8f0c8c10b4c8399060ab2755ce6f1d8e02da10dc323043539be0078007016d37a6270835502e11cce1aa8de88e4316141da83ea83333c0c61e81988da73c4401882a483331b4c0cc865a8da7066478186d306be3aac52d83271cdd066678186d306be09c40cc8335063a07fc39089ea8da71b4c399865a8da71ccc3698f0304ae0c02719ce3311d939fe6148dfa91bb30a477b473386fe1b4e790865b1e423c7431f8f0304fa39fc12b8733011e237454a440388061b4c62f4f219e0609547908259033227ac53d85af0b7e2d72790ced513693c7e1b88c0b1d7d3c7632b8f1d1e052c7e08c8b1e9e3b09643294f1b80ba022a1b6c34306d9266627589989e3303ec6d94979823a04644bc4c19983205b278bc51b0a2a18ca78ac7270c8532761fa8c9c9e2713b4324454d867a1c5c082854c9e230a942a581aa9e1f049c090801c9e1b00d401b82aa95270be41314a91953e2a4c0e98a909d673acc64b4f0b89860fdc72b4eb3890604d246eceb311ba226a23cc09d08f138e671c80889e1317ec2cb86129d3b0cf40808e9c9e0f0c8c1b94f0580de05426c1c41308220fd46c1447189ba18746b6849508360474238454d8a9615341524d6189c20d546b04f03833227ac6da8a169ac330246038d608a970a942a582a89e03186c2474ea389e63a8a77fc3f7016d364e1b08d929c4b09c47124efd9812361a77dcc1901b12d7e5af821a9df306bc1694ef786920dca097c05f025d3bd607f8ca89de7080410a4ef182f603246e64aaf829e044c5578176993f015c043414d80ea0532059cc9f000e02ca777c73f08193b0e60f8d069c7f09c47614da386b605f265bc3311b4632dc70a4ab59c7e36fa3a2c0a50e892abe1388ecb04460b522d1c09f07ea168a552caaf154a077455a4e7d875a2d6c73e81d915293bb61d68a95168607645ad4eeb89ea309a167c567059d3ba623f86488e870d4c2e387429dcf2fec06f4d659aca05524cfcc9f000e322a399c7331daa267a772c3251dc703cc0ae4ee183a62d0a76aced514913b7e06b8ade9dbb003c0e14cd38c36044c6694edb814e056a050c0af01413b4e1998dea9d6f3adc34c4ecd99521b922bec3b5082106662be819914b516de2db85a70a4906661bc819899a30d542708cd11b550666766825103313b2e13882d09d6f01bc0a94e3980b238e231ec7690c793a662798e5f82f6017c0be4d4b86760404058816099db021c690802f02c131c66548176936712fc26184169173184c153475998e21644167c5690c9109161d984eb081908e60168088841b184c15641b389d6397a0ccc1990afa0dfc52d41999d963b340cc81b3041a09c412f833b0ca608e416a8577038e016c12282a719da3312122c2710676352a11cc065059e09143ac42238aee01840e3420d84e2263411c8e9904be26cc19d831d044608342d68af28473097c4d98239136e13d40bd817d059e1d443a4423986a608e20d9cecb1d9a097c0cc8d89038a1d6432941999d9a3b2c0d981991d963b4c45c8a48988f015c62e808691733b544c08b43036222e403a8119152a2c5c02c8c471d6d3b5e02b808b18bb002406a4745875e2fec06c474186a21a72229c45303b6075459744539526073c54843ad875a075c0ea8a9e875b2d2c0f08a9283333b347658199036709c41688eb7036506d6309852508a6309a0d9c33b04e20b4c12f86530c4e0c7410f82a7136a317466241999d96083c13e874111722634500807505d22a545a1808f0eae06d40d983c11d6e016413980871d92007c0d0803316622d4c1d9853903320eb45aa47419da63b5c52442398b8e16b43a281110bce1354183874102fa1aec11c4297852e0c7276ccca904e60c7276bc1b116863b5617488ec9da7) (q (ReplayFast.packedGroup 6 0x6e618085d5048a0f042fd8e2b16722e145ac8b1b169214bc0ee805103712576031827106c6257419d8c65063925762ea84f719c2101c12280bd12ba2de22fdc72b1e820fc2075c5f50be6013c32684f701d617ec553825d15552ace68f8b56955713dc25a8dd316f1189e27b84b50c4d2a9e27885d510460da406982631cf213dc2fd8e5d1ed92a966e2882683b7076c5558aa703a6077c5524aab83b607840eb8aa4954f2a9c0ec8b9483b72aac55981cf03b62a92559cba503a22afa555cb9d173207545554aa9973e2aa40e981df15652aa655481d9172d2e7e5cf8ad503a22eca7b6c4f7096a3bc6180808f198a3b665bc8eb3913e128c4d34e79867630ac10f81a11db1397627b8ea71cf2189e7598b788bf717542788bf3019e0324069874906d2208c2fd8f6f0c4e39741d285131de2391272ec0851eda0fba313cd5306d213c43118e2f0c4e3dc415585491cb93dc606780c901a600f41d285130c0205ea7b7c3e71edb12bc7b5c47f02f517ee2ea84f117e61d24131833b1ed6354c38a8f6d0bf615243094f6d9aa60cec72080b5045e0c047344e41867600e401e8e408e2b0da461582711c5e189c38a82a69ed70f9c1f58f051cf2021c0d0802f0602385a73ccea7095d03ae2ea874906d2013c27880ea9c5731c4475849311c903ae20384f709a6102471585ff01d610a2731c5d509e23a9c1b183bf0c4e1922160c2c114ad145e1df851708513976292861303120aaa715c4810811374e7ae8f631b33127c2518a609aeb101c63a4d3980be0184765495d92ba25bc1a38f6c809f0cf46ba804e841b14346e18f65171903b618b8c0e809f175427880ed08260cf4027825d1e15013e2ea84f101da104c20885f50be6376c106864d0c7e013a607c6491c8e39725c6c3750dae0ace6088eac809f30dc1fb84c3067a13dc67083011c263c2c0b3818f044e39dc02e8067057233145a48b5916360acc0274b89867a30ac731831c92bf254c73c895e928f251c1d98dd310b9251e27b8d388a4722e45c442b9876e0ef4759418f8312063c29140ed85720834076864d04a6097405e894712ba2e344b74947817a22e44b980bd128e1b743818500971b136c60749fd8c0a25e61938d9892df224424f89769293140438f87250cfa1b7c45c8947129122e645c8ddc9293206c4a4896f00f203724a3cdc306ea31844a348b99b860d441a689fc8a47148c28988b8857338ac3238367068202f410680ed067a19342ea84f109ee3c2c4bc840d187633847b58b8d163637745a482b912d93dae4ae8f6b1a3e0dd27b6cc711ed63c1c4574f519bba14045c487250dbe3c1c4ad4c579ea205b460486d518ad3d464ad8f55183e3c1a5c4cf511712257a7b5c6d50dae30246088f5509b605ca715c20d01da0cf432685d509e219247158e47047e3da2715c33d0baa13c47858af10baa13c4785840d00c615d41df847b017a2de47158f5c9ce313fc34a81729c5738ac7388f629ed30cf428d8e371c8d3d9678c89449ebb294c24e8a4e9c570dd436a86d7181230447158f5598be256a4a2c8151c4e251278cc2e512d9143678c8ddd069a213428689cc9e33254c286881a9d5f2bc420383ee9cf336d440d495d91ae127c5294947928e0b944ae4b898696377440d8db512a52bc61228e5d081914360548dc48583124c529420d867a35d42ea84f106c60cf4138820d0582104c2618e570456059a027caf117122d240278b8685830fdc757420d8baa13c41b186491cf2188c19e8c2b04e20c7404e823f1046083407d801d00be018c0308bf3081a0b4471b84c305823072106c271067a0b1c17c820d05820582106c18d0a1a083275cc5d509e2015c411801c9d6731c4549420d8356083273cc1011cf23abc2618e129d5f175427884129cf30d8c19e8271063a03b40038009047e0352715c4db1c55370e26d83471b8503b60768746952723ac24b88de858f0aa42fd854a81db2a4c7ae82c71cf213c41b485d50e920cf461580ed1d5e208c6544eaf867a09cc07d8eaf063a08940b040ed81da208c78c40ed9c8a03b47aa8ca89cf3193475c42c79eba2a4c19e8369185617543a484f104e2188c3138eb3063a081c0678f65058e152c07d88231911152e2a58e789ecf1b7438184ff09ae23aa7b2c33d020a1c5c2688225184e0ab47afc6110a493d766a58a929ce30b9c4e98e2710a531c624c849f14d52a4e61e833d06d230ac2ea87490c9a13c46388271063a2a4c7598e2f1ce13ace2ea84f11bb63d7a738c0c91c6e14742868ca91e1e03b2549c2710baa1d243118a931eb9347e7b182e713a6280c6da885298e313c41b4817d09e20da468f85d50e920cf4615864d01923acc6388f651ce238e413185f503fa208c0cf8dcd01da32a27b2c33d18563c5c71b8e47063a18cc139851919513d8e7b087fe98e30cf406484f106d230ac2ea874918e2208c6e68f19995209cc78c4e71867a0da461585d509e20ecc73888231db13d8671388ae98e3033c19e8c2b1e2e38dc723831d0c6609cc074851918e13ace27883691d6605ea747ce8f06e93ace00580cf019217543a4833d1d66395a7afcceb19ee3c3a7aec33d02023a742a582a90a9a184a7adc49914ad3d6632689d910b23d5e6da8a089c77003c71d4f558a4214643194f53914e22d46da87fa9ea327f44268db51399) (ReplayFast.packedGroup 6 0x11640198086850b3b8459841b796da2d1c72d81b6811716e427885d5104615d404582851d120b6400680330c423d7c22e42858aea16e441183db1c9211743078525001a021a0d2cb03166e2d941428b568117022c70e850f034916e608380868547088c06580d10e9e193402780470baa13c42fa85f304a6090c1058715081a132426180b90b721cac22c82a308ad1c5627885d5104615d43238e63077e188477881a583121cac2928611034a117407f801c8c8f0fc439580b90b732b8c2db8e5b105916de72d86228633183c01d42238356205c64f81ab009e267c2fa80130c9a011c2ea84f10446192418b831106320d8c6c5826316f216e405e83011cfa3acc1f7840710460fc41da84430b6e183c1544223835617d479f864d008e13c4323822304c62de438a895d00be018c1f78d851d662a4c39f807515211c5619d8223017a17542788291043e1c547238e7d1d5e3aca40bc009000e035239fcd310ffd1c567538d3902623b2a222c4451ae11b4e6e28623814e02a447e4593954a2404053882683570da4278817d0356023c27b85d50c9a011c0d58593019e034c1d680bd0e920da4278862317e605ec3698c4304c60cec38a8695060239f476c46d382f6103441184f70c4e1a5623f84b28c4f130c264845908ae041c07f82a11e91188e2ea84f104eb1d241b482748b2713c4411874906d20b3c2c985130c2214fc13a840d0992130c22f81071de909d639f817a8357175406780d309e21d241b480470c9a06ac3118c97010e041c1cb8dc904e9188e06780d3076609d60bd8f41010e3d0c08382711c5e206c15241ab86d213c4023817b019e03242ea87490c9a17d413a83eb07de11241ca8397094e112c2ff8301026a0aac13981aa8bff38bc0908c51055509d61d984070bea0da4278804702f6033c2ea87490c9a17fc5788e45060204d413a860f001603fc15581ab85520cec0d545ff8baa1d242ba80d309e2208c1b4864d04e2188c2f982631cf2392419d8e3c8bf72764708892e8a2f254466089a089a72f745f583cd15950eb62788d8b1a660d8c32442c188aa0a9a15cc9731e322542075c0eb186d02366ef85ca808f013c2ea84f1008e10443a3808d04ba095c05c82b901ae07d40fb805d05820f7c6808cf50c920c5c18882a48583011c2ea804f08221d1c046825d0172095c15c80d703ee2d5c5bc8f591a3e3a9c71542b9928e3d64159c327198220644018817068a3672046c04709ee17542088ce10119067e4a2864708f6303a046c5d5008e193402785f5033e0eb419d84f108260fdc04680b51e0a088401c894507e23bc2046c5d5008e1044326804f033e0eb419d84f119be2de418d8319128e192406b805d011a1184163408d80ba0b7415c83b31eba02341ba82ad0dae181415942b998e20ae416043ad89ee17542088263017233842ea8411075a30dc75384279c562de21d6c5d508220d9c126831b062a2de44a380d7011e01741d98c7105820ae423086d285730b747b3837481af2b8c57780d71535067e326804f008e13dc2ea84110bea067c12980b919c21754208842716f2251c04583ad0572398c61b408b80ba00c404543ad85723acc73183ad06023aea213c3b70bf5067e27b85d5008e1044670819e83731a540b8419f8c9a098c0d085d5008e10446a685f5033e2de44a38f1b044e06e475d83ad1d6506e619d821f128a0c020cfc5d509e2011c209864d04c60cec10f89450342068c208818907ee208c2be83b3076e16dc607801d04ea0d0432384270c0a2de44bc82c081d73a9c03440b389b608740b84047809e19342ea84f1017a17cc2fa80eb008e097412b80b3033e06e4659805700c22b8c0fe84d305f20fbc24888b9095b256c0548b848373175412e82571e7e018c06a8009095a06e2269c4f703fa0b7425a8b791eba25bc240c37509b60d1c60641b980c6035404e85a70012101c0cf8f3f09ee13c4269839f081206e41dd848108ee108c3248b7918da0d047ae89fd0a9d12b620384f7048a134c0dcc40709e21024214827518ce17fc32483110216320a0cfc4f709e207d40cf81b9081a2fcc65984c900be354c1f58627095a123c312862118d906e60cf8f3f09ee018c06a809d0b4e06e426984090a2e0eec2118c6c8373018c06a809d0b4e067c00980bd09e2208c27b84d31aa635d41f8864909220d041b18f50808f193402780eb0bea17cc02381b9157e094c05e8aaa970b02b44014aab8baa13c420684c915552afe0dc85d509e210341fb84c901aa017c27b84b50c4f121c3134aab89ee12d4313848702262de47ae896f068e315a553c2991c6925161388d2483731754278840d07ee02f40dc8aa704a6034427b8945010e00cc01783e7092212bc753850d0602370c7b28e8d1719251627b83ef092212bc753850d0602370c6628944954f3cfc06a8263133e001c02b833b045e0fac18d83a50a9231f20dccd5307d6015c7a040478c9a013c07584f70bea17cc03181b91cc6011c4ae874f0aea0efc23d8ef0808f018c731840709e21754023818900c6208c79f80d504c602740d184d30b4e102428b83bb1c19011e269804692bb33fc40dc33b04c514be40d88f9014e37120dcc5d5080e0914031864d009e03ac27b85f519c2257461b8133060206e419d82531e7e33fc0d08f41021632f45ab83ad113d)))) (q (q (ReplayFast.packedGroup 6 0x13640da41b78026022c64b833d0c6a059a009c08b0bea0fac1cc803d007e013c19a837f002506d627e87190e3630243458733059103b626c8df081170ecc27b8ce1084d013e001804789ee195a020c33d1d260aa415381891ced004e66d82aa800713c42ea8003008e13dc009804f08220174044800d020e0102027c5d509e2000c20983f509861324027808b04ba104400981f504ae17d42f980470afa39241ed83df01da115c7ac86050c1e06d419381b6808300cc6ed84130992130c076845f096618443078d82804b0c9c6ec40138c9a013c00185d5008e1044278841309921d1c1fb8ddb0116004c12e82570172035c012804109ee124425982b308fa0ef43bc820a808302e45bc8ae3053a203a012c4f10baa02e406b8413099210446ed84f7001a01041cd8ae3101e0a745bc84b3089211ec7328d828027175420887470766097412b80b901ae1cfc1598f5312be20fc42a811b06a202ca001c08b04ae011c2ea84f70006004c02b84f10112317401983ad0571004e001808b009e097412b80470c9a004c27b84f10baa10341fb8bf3017a009406a805f041a12442598ea71172148c68f82910a0108361118b78804b13c441184f706d21d24067817b05fe2de414c82b88027018c0018e630116095c27885d50c9a013c13a825d017202f47ac8d1f06ea1b5436b8c090d162b8c22e82c901522a6c4aa80771105000e045825d09e2175441182570bea07340018057010a07d40fb8013081a32cc1fb836902f62d5c0128b7907c609f45bd8b6516da155c59b40259eb2347c75380250c0106de75689790ece0d1434887911baa1e9a009c08b000607dc12e8257010a011c69e8057078217d40e683df07660f6c7ac80131e7e04c41068ab28027178c2ea8b790192004c07f8eb9004b1e2c24c87dc802710ac22040038c9a013c04580470782097427885d51046095c2fa85f3017a178c0018bf307d60fbc22483950922129c12681b7002614bc012841f1a3d06de27883690e9205ec64d8a9b16f62d1c5be8b6d189e1cbc2ac4003880e0f0404585f5039a011c21585d509e2178c1ec85d50be6022c12b80630006035404e85a709e2004c02783b304ba02e441185f5017a011c1f88395036e107c5bc8f590e7e347c240895b01522b8a001c08b080e011c1e084f10baa17d40e6842b0bc6000c1ecc3d9087e11065bf8b7b16ca2c0c2a9852c8007022c12b804f06d213c40bd85d50e9203241d98063080e0f0412e80b90bea17cc0e6804707e22de40db84430bfe3d6439f8d1f088207cc5718a9b16062cdc0a3800316f9110657e8a95028e3d820e5c5771936072a1d6c3690e920bfe7b584b285b3310c15542c990763844401416f89b619c40b742239b0a088a15cc4f110460da43a4817b0c4e3bba14ec4a30ffd0106083819d00810a6611181230c42189414c85130736007214cc3a1001a1492126c4db1bba370c1a884fd140a22d477e8718804b0a4427e84d712c225c4126834500490a4638d87250d161b7c1ba89531c2223e2126c5b512ad0836138836305a1082e00e82731a3906de2278441081106ae193834706e503ae41e8e211081022e04580470baa13c420984110992130c075805d0b7203b40cfc3df011d03b62e7845a81d71754045841109ee067c07680eb0e9e11ec25940eb8c9a013c0d5808b033e17d407682630676175420880eb092213c420983f709ee12cc753847b060219247768317041a035c78e80b481db013c32681ab0116067c2fa84910baa13c420983f5098613242088ddb008e15f41ec83b70be603b40c58d4d03921d3c1648e310c22392414f845e81db10441db83b309e2104c1fb83f5098613246ed80ed04c602e41b3874f049a035c18d8315041a3bb41808d2f0c22392414e845e81db0cec0db8eed0416083406b80b5044203b478e420d902a20946f3880484170cec1388363128a3b2c115821f194a385a0dbc33b06020d8c3248c2b05223924718419f8baa13c4045841307ee1044326804f008e17d40db80eb033e082c7768ed8833f104400383bd033d082e2ea84111cc60c020dbc41107e20ecc1cb819f816a035c39f8b78811719340d580470baa13c405e808b0be617d441182b90e9e03441058253033e340420684c90986023c2dc849107c63d04043845f1c9200343028e310419067e15c8243047e094c2ea85f3041603443a78367046217d40458491017a193402781ab008e067c0db82991dda164c5b68b7b079a2a6a14cc0b9092213dc38a8aa70a1a2b8c6e185b71cb620520dbc3c107d61cac0db419f817a101c2ba847b077e11ec1d3861b09e2208c2488445033e0c7c14c8eed0a2d0a6605c829905fe2b8c72485b7083e0b643bb42b98bea17cc0458491017a19340d580470baa13c400983ad103632cc15c882712920d8c69c482789ee1c5418042b989e22fcc411849107d611241ca841f11720c0415c8b56883f09c41b18e31083e3c9240dc263067613c424880bd080e018c4ae8c650346169c0cf8445128a192418b841f18da0ed44a447159d4e12ca22ec4db02e60c141a38351122a37ac41f43ad80ae205c65983df1d110b6626d8dc309fa1fec42a871902361c1423a42a380c20eb2111ca930932128c531408b808e175427882230e9e034406582a30b7217cc2fa82530416022c20684c90986) (q (ReplayFast.packedGroup 6 0x1e3c0828388802b00543e4851d09ee006c3f7451d8692136434245199a461c6a288c32105da0dc21c5c3250f41006e288865b002b1e0c1c58015128e006c3f5879f0fde0d5434e82510f6d005600a838b8a3a0e2c28c8c971dd514663f789470fd6254c28c85c70f6d14664a985190fca07bc1a987b692a7094400d46c986ae1b224a4c2f718b51c561a98714928f097c00d491589b213fa364c2f70d9120861aa8df48faf030c6ee46698cd218ea00dc82100360ce428e838b192e395a3c7c78f093e1f5a488c5190fc9240e20d80f7051514762f7851c92033d3c6d548ff868a0dca06acb6501aa2df247ec0f31db523e62688f2091730d1c19283728d0b0c9c34248b5890e302c6ec4899864a11e237cc3270df10e361938cc0802b13c41c58015071a006c63b840c912f3b8c0798d648ccf199c1b84821875a1e6a30ac4fb186a35e221cc3510871148607881508a230e2c1c684f110410e3e28885210c290e261c4838f1e8d0aa619a82a890ab2d5454a83cd16b521061e38a9e907f0c9c6cb4827865a19fc384482398520572154c27105ee0aa22ffc27105ee0d5c168445388a617fa3f0c71b18221c223cbc0a915cd0d361ad8d568373136c1a681b88a3b1fac28e85110f2316ec3e84519875a147428885190f22133c2dd87970fa316b45be4791871a0e3c27284ca8a331464413838b07120f9c2f687908a3314643e8479189ca208a1d6c3ad0fc214661c6838f0a32140c28284ca8a330e2c3c883c10a3214442fa858e8ed71dac6ff482f84e20cec6cf448d891a3842323c7731da50c3e0c28187061d17061a88646885b0ff46f243ad875a1f9441385c1105e2de421687d68b831f443f084ab0b811f861d687e487f70cd41d7c27105ee36021d6c82f075a1c6c3458c11075e0fec6f243ad8a0213fc24884d509b6135c26c83ad107e0e2c1c68820875b0eb43f0483f8fd63c7c3c14773814e1dca417c38916c9209e2828503184d209634686ff086d1e861a48370875b37441c583ad02561e823b5c76b1bc920862ea840c8b830e241c784cd0b82116440dc60501de10822e0c389071e1702217ce911bc910b6216842f084120660168e58902b03dc0788902901f264c47f80f3112d031635586e9018a33ea3eec33118451e9e19c8e0a8f232de45bd83c916d91e2e2668506869f16741a785ba8ef30ccc33f8de48eef3c8c087476383aa3212397ca4105ce293a01bc037044e18d22bfc38b18e914ae295857e8e1716b4385472b8672058238bca9103be0764597447981e611e477147158b8e07ba323c0c30c8d1be61a384db0d451b4e19885af0e15191e26d8e708c5f136c385462789d20d6c0bd461180ae0222307c55d0cb9180637483b08bff2cc45a181d11529173e1a484dd1b720a622e0c4cd08ad01c626d84ff00e2380a2dcc3391e9516de26484c308ad168e2da89de8633136418c459382320d340594577899a129460b44399af233c46fa42d584de0b52145c7090c1610e2013c027051515d60108b368ab313846e0455780be1802045c3250115079626c81e509f9152623e84428a5f22bc24c89e48a5b0cbc0af452392b6384447d451794821874531408b88a2057a027c4d909b6135c4bf4013809e004c2f784110bea022c27b825f06fe09641308ce11c4602e46a68eed01ae20b2286c4d909b62082246c76b18bd121e1a38df489030194652447b868e31ba22ecc5f106903ae0758818888f030c22342b99da62442045c08b057111562f68410889f13ac243444588aa39a2221c067077d06e60dc84fe857317bc00982b91c4611145bc84430539111620883b316f21cfc221c0b901ad0ae62f78b79002638ac208894707760ecc06b80b9067a34140b384111e1639bc68483be807f00fc1cf42b385660ae2220c4d90d450ae656282b915a90b6616c845e884f142c1df43d98992130c22d43199bde13fa169cf0b081d09ce1fb840e84170c5c18882a681ff14043338374802f005c00580b6802717bc00940d587f62b8a04ecf0d1915004e045800309ee004c12c8656802717d400980ff0416000c27b865706f2098419a8e2301aa124405e809d04e5035671180bd013a36c432383d8813b09c469c80d5013a0c7207fc0131c46034c279820b017a000c027833506b605ec2fa826104be109c24880ff088209ce6d88e7d0da620b207fc0ff019e129c169813481ff002c13980ff1e210b4e06984f304e2168c2068d4d076a0b4c316850f0631109e06980bd084e11046d883d99cfa0f645bc444189e605ec06780d304e2371c2d187630819109e71180d307de3534323441f867a1c5a14ec29d10b50f6654d8b7b16ae0f540a58898875b0e3c29085190c5e121217fce7702c90ace1598bdb078e2fa215cc3c515910ace1e683d3179d0a661938ef685233c3431a4013800613dc00982610cad004e2fa820b00260a447598b5716f6078454d429189ee12d45bc427598860e7416285490555093661c82a68447150c24685c0841b14f42a082a68417000c27b837f0cad07d626c8dba836f0ddc4a141b5869225e2009c01304c2013a0c7c6f90db900fe01f8e408027004c045c25f009d004e27b80030116004c0db85f507d6195c19a83ef09221cac1c480bd06fe0e940c7850b0a920a9c1388ea31ca6076c0fa81b5105d07d62db8dc4836b) (ReplayFast.packedGroup 6 0x1a1c3ea87b5069212a42488381070e0e143ef878d0f32137400c84cf0f76384c07786cf086d1a1e3da85d1864e1fb432583fd0fd1108e25584910faa1f043c643fd87020e142d683fd1c3d0f6e1ed879d07b61f0c3da878108460dac2168e271cce1a2c36b8c610ba2192c3dc82530f61174632a87b318961eaa211c6870f190e661d9844f0366266421184250bda3b7c2e883990fdd1a1e34387b507b61f0c26e8387070a19d43448e668d0f1f7c3da83490f4a1f140ab87d50d0e1f023e2c3db0f851e963da83db0f4a1f0e3ce8c8d0f311e961a48bff13261f0c16e82f10f4a1ebc3dd819b13bd1f0e1a4832713fa2a4459847c187020e1c07988251c011ef61c08387086e03cc3c647b58f8e1ed4328842d0fd11ed61ed879d12221e62216c381070a10b23b9c381070a1dcc73344bd870e0e1425e869f02e1139e1d982c304890f6e27383db09c21fb21edc78d09ce2fdc5ad8387070a0ccc33a86610d121b543ae86971bfe3b8c6bc863918c603bc30283db0f6a046c09d8dd90f8615dc3e247b59bd205c41a387ca87b703bc1ed8de90f7a0aa43e043db87020e0c09e813916ce2dbc1ed8a9c89cf1e341c383850c96139c1998c0d068e1ed433a86610d121b5434b8dff1bb204ec0b847b5868e2d6c26f87b50faa1f6c17387df0f7e10743148cce8fb70ccc59883710ef2181436b868b1bfe03bc2bb85ad0fb51ed670084510d160b9c3ef86d70f7e318436887b4981b193c3e344e789ce2d6c3cc84cf0a0d1a1e193897906e610c436b86870f31302e1228645199d2fde5ad8c69099e1e625f4c5ad1bc910b62d6842c97b711bc536870696b72d6c3c64b9789be1534386869f10412d6e2548b5b0fbe137c5364b5b89522d6c26f87de96b71c1c24887df0a9b0e1c1c1811b08dd107e2778d84854b0cd463f4225883e041419e854d044a0a9257ac4d10f46117a370c6e107112a9648a8c35172d29b61c283870cc10a2e24f870905161d9c25b870306dd289e5a98b5b078a2d5216fc2df05c60b9c51242df91920b7c46b495f94da28ca498c1cf0101247e01a8f310215230e274881502f521d636e87031229189631288c310ea03e446d48c381e203dc4984625923e230c0798a26801b0034312495d801a25722b8c00d0ae114960068524928f00344af4621801a1882488c00d1549005600680148f4f00343d342ff801a0bfa47cc00d128d15fe006857e902b0034488480f801a23e22e8c00d0ba11fbe0068814819b003406647eb801a203a3f3c00d0fdd1f9600687ea8f4700343f24557801a155a00ec00d003901460288cee8eff12fc0bd451386421102244c3271c3d062e2d78c148313301c60484e1091205c2006c77f001a144c2fa818b0312097472d87a28f230cec4a245b781862bd2289c5130fcd147e0898f008a27147c2898790891336547014093883a1294244404d873616da002c04d01260012201c5b508052f3e00580070269252619286d50dae30243458bf7027a05723c1c3210f050b5617182d48b03136c2c045d7805e35021b3c3670bad115e1ab89488427133422b4211842608425d9ce3b1d5500fe123803e85ff0cf417f4ba586623852531c41d094e298a333c66709f92e7e053842e973b0c9c7358c6097330c9c7364441869211025cbc32b1bd52e562548c68952318145484ad585f22b524efc1b50532181436b89df0555206e153881b05492e361a18e7f1b7d13163c584cd09892e2600c83090d852e1613786c296633b0c1b84451864a11447724a9181de15da1b7c49f09f90c2e3b287690d721b7c10d830b06dd1c5e38b8a911696074459d4af1814a2b9a3d6c34900331c2460f8510801b1eb4571800d003202da3d6c0a90f590af613782bc8baf175c3244ad5837a316a05ac5b50b5a20e2007c00f000e02d237fcde302e1056e079815b07221a3c34686f70dfe12ee1ff84bb086d2b161b28caa957f046c24c80b292bf0d944af4ab3886e03bc7094aab8d020372552c339099e356c55281648c4b13cc310c17d1cbe1fba292c6250c421492337c66f01b12a96313895d1bf12a7e26d844695270c9c6c7837294c70ecc22749fd864a208c1c549df81de1a1e3458dfe82ab05543438370933f30245fb4993869225c61908f2892bf13a4655801502f51dd63458c111bfe309431c402180420744024877519f51d2e6a785f70d421d2c30f495d812e00d400a459d82fa0c440b3415981e20bb472681588ae316742b885248c6703645fd815e8bb713c41fa85db0825092e31989450c59005600a824a8f4f00543d342ff802a0bfa020c0150081255600a8e9292a700545c44947802a39da488c0151e1d23e600a8ecc8ba300542e84815802a32a2066c0150199203e00a8e308fdf005470547eb802a37323f2c0151881155e00a85568c1f00546444525802a149200ec015003915561c1860e8a571554295466989b219a23e4c033073d0db616f836c8f6f170c65784588f430b9c78a479f8dd20ea2300c0270c021a823cdc02f19711e3e285862c890733ac24184108f070bb445a4457883a129422b415b81e6056a34ecc61181624d2342c35d1e25147618d831505490eb60c98218871f2c5c54a813915f90e2644f899705da2682157c815101d006e00582ae802b24441d6879b002a124400d88f90f1d006e00a8491071e))) (q (ReplayFast.packedGroup 6 0x2ad42988689014a0ccc26c829906de0a0c50246bd93aa00944de46b3925619c6713890a8b93172453946438b862e2a2fcc48d13c9172603885c909ea190c1eb85f88c871934317c93b0c1b217c78f8a748497391c12545c980e2217c2e4833906b600342fcce2b0bcb12bc5bc45c994f2136427f871b0d163b4c49d4587865a1c2a141c019180e0d4c10086cd0c86190410a81870bf21724141860c8b0313fc26c8f1f14ed01c6539897d0df201c2154c2e71c5109b60018a3083c7389c4f3407194ae29cc0f1897d00e2193412884db14ea1b4c4f2407192fa136c0f1825900e223a43698251115101c60f1825110be078c4be825909b61dcc12a826d0da60dfc038426d89b6278c11ac4ff0e36304462f41e390be08d40f1897d09b618bc13683390552284435984ff0e321c6c6048c110b5a1c2c6318637065a27fc30289f505ee09c42c389448553136c42f8671153d09b631784db0b82245c19984ff0e321c6c604868b1822318c0ae8d791a0e27fc07782a913e9078e027826d0bca18bc48a87191812301c49a8de903c6380c50881130c361c2c364832d13e909b64b0897b0e2a25fa11ac64d10be25f412f8235142a16044f3423584be09844be83550e12284c49a80c304021a6c35e823504da26c40d88a4684db0cc41ab837f04d91dce26d8a770da609444f346b389b6170436989bc8c5f170445b45e58b8228520f7c60b196d078e49a8ebf13fd01c61aa84d913c6261c03a807109fe07bc30d87190e3e30243598de91d7e044c4e78d4705ae271c0d7832d05de078c2f2862e84db0d5449a80c3040235ec30d826c8e1326f429787d712ad1c066d881c300ca3452240c6c90902115a37dc4cf1ab6059401a86f08def0cf46ad84cf1c2604043788e4f17663432378c3611186025c65546cf8676066c138881a8c8f0cdc4a282f70fd6068c734459d86661102273cc1117d112f63078da8886f09c417c8cd2881721d414c401980321e021dcc3630c520e1200cc64700310e5e3a4841d09ea102c67543678c520d9a012c3451d15006600c80250fc50e1e04d801c870b13c437b438386b613bc37d834c82ff13bc3f2817e804b00943cc43818daa3c1a0bcc4d102521f943d18396804b0e041c18437070a1e342688491094612643f687cf0f8e1f7c012841d09da1e74673874702f2373c3674385886e13442488387070a30cc68b878d094612643f687cf0fbe10740bc84ed09961e7404d84db0f4619841dc86971b0a318c09687be886f10dc3c64025870e0e1426d83470cea12f436a814300490e0e1c083830fbe12643c6438387021e342518383086f127c3ea441f8c82190c30d85c509cd0e0e31f80190f9e33543ce84ef07ae195a0bcc4ef083a03f408181791b9e1f9400e83b9083d05e6277841d09a205e42ce8cf90fc90e061c0838309b210da154c6050551174631486f10d8d0e062e883808817102c24746fb92ba05ea378c405091d0e063ef87ed07061bc41c186fb07020e143e385010c9a1c6c3f486f51b191bee1c1879d0f1a1bec3dd82ed01fd1bee07f82dd05ce1efc1b486291c7d1bde32485d50cb51bce212812301f63442378c4db086d1a1e1b280cd02ed189e1b08e748ba30e0c26b8437870e0e1469b442d86c21d5a1ffc7a319e50f6e0d78db687af0ce41ad862087071f8c00cc0190f8e0e0c32787ec87071a1c1eb83db0f9e1f7c3c685d109ba2e5c3ce862702260e0a1ebc7810f621a1c21684a509220e041c284370f120f5c37886f50de61e4c6ae80a307fd1bce1c08385014e0ffa21bc687085a12441c083870de61c0421b80ef1ade1ef43cc46f38f621a1c216849107020e1437986f707ae0ffc05180a71aba1e12216c6871b4a194437d842d0f311bee3be87950c8f0e041c286468d0f00643e34383870e0e0c5ed446798221a2c6ff8a911a0d024e2718092884f119c70143fd8fca343200cc3fd0fd2192c21384cd003231a22e8c7df09361e3221ac33f188a02bc0b280b1128d109e21a816b0032109c3e14435886a1f541ed87cf09421e3221ac019086a17446d287928cff01dc56545d18ee61dea21ac7ed07020e1c1c2879d09c219d434486fb0eba10d421b860501de174426787091c261eea2e8c01907b60e043cc8f271c221eec5b3803f0f5d006600c85d0884f1dcc3c043d787020e0c03b83d6821b19fc62f40198922043400c84a50f3a13a41c383830fbe137421187bf06c205ec0898bda884718fc1588422863f18c45c1418f873e0e74003842680330f6c258810d069212443ea8381070e1e74343878d0f32006426787bb1c26371c07787bf086e063c5fa410d89c20d242488381070e0e1408687b30f6a133c33a86d50df61e2421b80ef02ca0c7c1b947b5821a13841a48491070e0e1433a8a6d097a1a2436a86fb0ede380c1c083870f321f545fc8e1107163c9c21a80ef0f5e0b7415b87bb0c0a0cec6cd87be8f67043424887b30d0e1e623d9c4e106920e1c1c287b30cea1b5428887ba8f67043427087d5070a0e1c33a86fb099e12441c08ab2821b1244252878d021a1f7a2a6c05d0111043626f854d021a121a3d5c5ad0f551ec61ed87ce8f570d1c54947a5899e0cfc622895d02c90ff619383fc8d9f1f941cbc3971b911a1e3ea878d07020e1c07988251dc9108e318861d17050f6e1ed84ab0846) (q (ReplayFast.packedGroup 6 0x15946a48b8308fe2c622b7c75904be1d641a6816f076610442e882c30ade0f942ee80591e820dfc68782850f9d17761d983f48adf0ecc1a68cc9082213ac27b80d706fe089c32986450bba123c72a84530f9d0fd61fa856e859f0ecc27583ef1d3e0b3c66c44459aa611122cbcd4d0ea2018465942a38ea20a8a0e1c50f0b2d05fe6898ebd02fd05be2e8862b0eb20dfc12f837903863b5c05e859516ae2dec54d81e10f8604fc03b816f1295070e27585951cbe05ec0918dc7011e070c7768eb316f211f43cc89a68c5713ac2e887591b46023c31547cf932217044a8462b86fe097c2ca80d7044e331454d87c300ee269a2e8c25b0eb11166019802f08b1168602c805d1b090fd627583f50822103c664848f0ba218ac2d0456f89d610446648c93091d0fd61d98c20858713ac208840f05860fd42b7460180aa180210ec9fb043a25a22b7c56f190d116e3db845a824713ac0bd81230fdd0a1614287cb8f96075c76847cb9676073c5a547c796f62d5c0eb8b46826f04dc5418a9502922a723e2c50b1a5917865ab8a9b03aa2d1a007c00f0471071661d8db11b12070c0e28cfc843b136c10e8a9e8b4316842f047c3912a170444047c1931e17044a747bf9e7e205c08747bd80b233b235ec41d0d791eee1ea83cf158509ee091827a8f7317146c847b587ce00cc1f7479d8b5a20423acc7590f391ece3f28db28f63246454f88fa8f5f18a416b436789da0d9a3d4c0a7125d1e7627b865718e63a9c3bb479996da2dec1e283cd16ca00cc54d4273819209ca3cac03319c51e4e3c98795078a21023cacb7107a62a623c9cb6316d20f3454b478d90aa00cc513478589d61e12145c85d10960a2c3ff4789867e05923c2ccc9091d1dde16f82fd16ad174627685d085bf1ddc16f8a3c8f0322f424f8a0e8ccb19944bb477785be1dda3bec12d024a00723bdcea705f91dde46682ed143d0b6e3a882da8ee728943058a528eb3011c27b87398006196a394c85d0c16212a388c71110b90b6e13882da8e23127c3ff470f9556140201fcded007d1c2662c802f07d90a2e07b828a8d03140434080de8df30c84351436d86420db22d9c0af0b651bde47a849f14e11af619f84c1084a300c0b280b1021d05f65fa8a02819b13bc1b2817d02f6048c06642bb83620aea338cd89038a1a12332c60b12d1198e30588e48c1f0b8c5c240a18de6352c40787ef02521f9430780a080230044003810e897b00bc3bb40fd81fa12f43d145cd9c5629ca2d9c0b1003916a603a82ef02a5147617c819b04e2389428e8d931d9e081407d801c8a1332ec57e4237836208da0afc32b02bd0dce22983731dd910d625f8e4e86e715043ac4283811e076a0f1c1e311d5099e270834717320c9c549897906e616cc2d486d5180e35f46d5855b0bee17320f1c85f050610d403882670a12078c61e82310cc6178c7138349064e0dcc36a8c070f52255c6d58e03152625e42cd855b0c5f17dc2d985cd8b9a1ce4317466386920c9c42f83730dae304470f8e2713c51426193864b0a1229d4735866506e51426325885f14ea142437b8f1f0ce114261938e1f0ed21b7c1ba82ed146110d6141843500e2099c33182530a120d241a3897e8a130c9c1b986d718221b546038e1f152625e43ec8a7712f616a42d98dab1c061e842ad85f70c3e1c4428446638cc619961a3897c8cc70c9c1b986d71822192c70f8a74886b30f41334019899e10d2002c0190009197600c86648c5f0064387460d80321ca2284c0190a11172600c865c85330064331426780e20a0c133829910be389c4f242998b92217c3258e670d161b5c14c8a788b93284c2e4885f0c9629e434e897c8b93284c42f893b18c21b6403786db0cfa133c19f8c8d188a059424880a301de172403a825d1361172606c814f017a044c686426785060dac03882670c1a172453a8b99068e0d144b045c994ea2e641a28343122e27fc2cec33f0df50a0e1418a570c5e194403845818b8e0c1e2d681110bce0c1c1828c1a8a6308045d2415b814e12840ad449d80ee037a141c0710506295c3288071093a29d42d68b7d04a216fa24ec85f0c9e3574051849d14f229d43a08a12893b25fc4bd8ea912c1111e40c80b70c6a33da162cd55058a1db2220c0c301b619e433d8c090dea35dc22342bd867a1bea141c0711222295a038c07114e5056619f800c80e301c447540dd893a2382038c0dd00e20564141885f1c4e0af412989e4857b0af4193844114f10af600189e5067e0da45098a31068a0bb4413800d14d50a0e2e4865a84db0d2c15e41598b92295a050c3f70141037642f815901ba21dc78f88e881bb01c461e8a1300e2217c2e4815904da1d1c05e82830a620ccc1a28c611ce61b6c36e867d0e0603740a385008a63217c78f8a54850724ac49c8b9d122d09b661e828304da14c42ce8a148a63318436e87030b0109b652c8a050e2a29520acc5c910be01c40ac88d110ee009461e88b682b3172442f807102b214c449d8c4b14ae09b44b8834514251ace1a289708a630a0c61e85310d1e009450a468f86923a2a298ca5906df3b4c345871b12290a0e495840b12790566141893b187a0ccc1b780a514ae30040ac800313e90dbe4ea89bd068a25c400189c685071acc61e86bd050628546008a58850736fc345871b0dae1a3c35c8e610b56) (ReplayFast.packedGroup 6 0x9444b143af8e2a260a1b7c25f093d01fe29484d9093213f438c8c071ada0ebc03f836f09b208d448743fb9b6a243a03fc4fd0e361a2c03f8dbb09460fec40343af8a52136424c84f90e32301c6b6825f075e09442b8836f14961c54489457190a21c5441e43af84a214a412f83af06de246438a8940875f0cdc12884d9093213e438d85e1075e15c22f0c8110e2a20222b8c49909b2204c30a884a8a53004c0f14523957e0c14385451f98be270228cc355157d0e261a88abe86cf0d9c32d42a9868e0aa2059c32509b60d1c1c484fd0cce1464059450d80ea0ba40a9435386a61fe2280c343173113565f48ed3107107d620c86748027004c61e81f48947201c6bc883083eb07d444884db03ea012c219c235115d10064578e1110f90a764008e27116107d620081f500960a744ad4401903e0a76219804b0026136c25184ff0e321c9460486df18c61354286829d0a02136c27f871f0cda19f438d86f50801143626d8c6300260d9c31583470a2218f400189c489ab136c25184ff0e3e19b433e871b0dea10cc00984d50802004c025843309b613fc38c8c0918c6140636889d289ab193414ec4db09fe1b4414e44a389b613fc38c8c0918c610cc00986d110a5100605485b10802036c2f383f30f7110ce219849f89ee194a245c4d91b76256a21fc35f18fd10ce27b84330cad0ae638d8c11057110ce12c8012883f0d244c243f598be272a1c4c325071225246ec86890286267a1c4cbf9064a25240a48dd886a70d0c78343198b6a15c2169c71b0d16148a164c38905de32fa15ccc5f13e50a8e19686690b6a278214ec7191812318c52542459af238444e541b7891a0ccc38589ee8027004c0db81f581521b1a0dbc013009609143ac40138026012c4e140138eb2004c0fa8db503ea06dc02585bf0b820a74151895b09de0f5c457849f13c10a8e151835b09de368c05e817b13e627bc2d68307170e171477442a38b82256a14ec90f1e3e27ba0fac04b03ea091662f82350ece135426d87030a021c4440f83d70fad07d6025883a836f012c26c871509fe1c6c60881b70b821b8427789ef09fe1c7c33e80a90bc106de62f88388027004c3ac86770026012c26c86ee8313317c4e1407f9b7620ca009c04b0eb213ac326801300fe06240fa82450dee0f5c0db424589b20d4c48a8719180e107c6da88af0946276a0fac4eb053a1c4443283b3083a0d4c18c84848313004c5bc407f80261d64326818900fe0a8c2e0841d0a3e26146678353063106263ac864d009606242e08db512b50626025850d1b7620ea03fc29d09161c42009c7590c9a13ac2f1804b08c613dc248801306b6062419c8da307ae393c25a8ce102f6371c26183c108fe09145b68b830bda17ac03f856107522dec5be83f50dda14a421941898a021c6c345804b031207d46da82b883eb36d41b7890e8313012c3eb401383121d6419c84eb009613dc0fa84b519c20b4c7278e7b192e1cac2f587bf01aa0f8c00941f589d613440b28e5707ee10fa0c4c4910a021c6c608804b031217047aa41898a021c6c345871918121d64326804b0a1a0b2443281f518c60624405848d106506261a8826106fe06223ebc83b091a204a370cc5f12b119de3268a1a8a3f25d4251889083131c640c48d4d0a3d15ce62f88ac836f06dc2b94559994619da28fcc07181213ac2ac8de91c06132428f45e181b602f46d1451d839a36c41bf85e0882b366420a451982761462276c33f0a3903161768b8880a7014c062429f99ca13b214bc29f052d124e2498df686370dac370422586360892152c3570549108e23184228fab125448147cf8096078a3e3c0571a411f0e1af8ad486170c8c18546ff868e1bfa062c5650189120e24187488f030d141a4834712c91c3e1a2834910911bbe11a89c281c33814392400581c2001220ac41511bd18ae26d84ff0e32302438d8c110c56318c62f89cc8d8f08d462f85b50972359a315c235114d08ce1198b468bbb0b9c4e940ad815a20d22e8c3451e0d16860798a208b2f1f940bd4593867a04040b0457381722b8a2b8c5ad13e107d640081f50fe513b66518570872f04ac314839680971d64128804a8917219466a881e80971d6412f804a8633186c18c417f9b6205fa1fac37f0f8d0a2e431858710950a163fe88510b262072025c5d109ee0a143298d4d00961d6427b84ed0ce21b1c31485731caa372c24586c9094e0a2a161c09116150a1627b8653058610743ac835d09d61744025837f0b2e0a141b98491053a168466783b3010e18a46498c9708b10b0e3ac85d100961c44416828586ba13ac1bf8373011e0ecc16183e5050a3d0402b805907e90b0e04783b316b22d2416181cf193e00c459c4597809620b20bfcd131dba05fa2b7c0c315dd09e61ad812281830d5c13c40bf818202fc14c404b8eb20944025445b883a116c66743ab90d23c7c44e42cf93723c7c48342a392de17043c041a5827e2caa0b7c4ed0d8d012e3ac825f0ade012c2e8875906fe05bc02b82a31e822d1c79e8b5682df1d641bf856f009617440b7805700d602f41e080871e8200cc01781a50e1d012e2e8856f054613ac3ac84f706fe0de402583730ca50a8e2758db11b8e165a025c75906f20dfc2b7816f0ba213dc5ab86530782118c54d83b316da012c1d586ef0d620a8c1678b470ec6))))) (q (q (q (ReplayFast.packedGroup 6 0x62618d88d682fb170c5c840ab91da05f447880ab0b7e1f42055c8f10b5a094405581891aba244432780a3110a1d0c44941898156094432781890346171c3ff8f1f060e219c05e8df883471fd478f886c815709442d680ab1aba193c05181a30e8622f20d1c8bf08822002055c1a3015621b43a087f081573c7c05541a38346193c43f41a39e3e1ffa0c4c8011e3e21fa055c4e10b5a0ccc5f4842f185a1d743b380ab0f0e30243488de90e6600146ff417d8cb605f40c488d6831b0cfc310418991e20c9c70f87670ed21a4436f8c610f5606247b1818d110a1fd4733859d10d9063610183271c3e1da436f8375049e1e4418d4189864e387c3b486df18c206240d181b7031a140445941b78a0222920d1ce2706a506361938e1f0ece1a442d6801915260d0c3fc8e6710e10626280888882fb06240be88ef11b223cc1938e1f0ed21b7c63088bf17320d1c4498019053905f646b817d11e106260c4887f11e63c7c4004189831a05f40c4418d91aa1ff4347887a83131fec78f887282fb16b41a48a9281ff081c0c640eb802e39bc09840b58ee219ac60940b385da148203fc26f03450106020836b09ee196c059804100fe004c0f1849909ae13f439286df0e36304400183f505da0dd2059c04100fe02d400980b303c6126426b84fd0e4a1b7c625816b18c203ac0be40b5808214a426b849909fa1c6438d8c091822121c7aa836b09ee02d432d40eb9c3203fc27682ed13f502d624c84d709fa1c9436f8e190e323024243825d12a102ce05a804100fe004c05980eb1276135c24c84fd0e361c9460886df036e30f40c441b78ba2243a075c5f909ae37cc38d868b036e000c12240b3816624ec26b849909fa1c6438d8c091822121c07540b3816608141698df2840b02cc24689568313317c48440b5802601fc02080b506d631ca05ac1e30006135c24c84fd0e323024243871b0d1602d462585e0816b135c24c84fd0e4a1b7c05a8919068a144449140b589ae126427e871b0d1635e428689fa80830814009804103c63d6c10e404180fe02d427a801309ee14a424c8285016a30f402082050a52135c24c84fb0e36304434581891da60fea102c205008202d403f801309ee196c3e7849909ae13ec38c86c506d213dc145825300060e1430d82a3141209b43e742a380061f3c24c84f702b21dcc257864284db28f4512811d04d90a2e3e7849909ae13ec38d868b1da624ba102c7cf093201fc05a84f5002613dc102828587ae1792102c07f008202d4142828b040a1f3c24c84d709f61c7403789270546096c48342058c9a1f3c24c84d709f61c6c60882050c0a18dc2d68940851719343e7849909ae13ec38d8c1112823cb4491428580fe193402087cf0932029c340807504b60b3a032c33700ca092617b8d34840b0cdc03282f71a3502d61028041016a14a424c821d89ae122a102c041016a14a463982530bd502d6142801303c602d403f820509ae08d44ad420589e2126426b84fb0e36304434587190e0a30247168abf0236361c18280bd1bd608142ef874f0c3611d41d3841713660fdc10e83391cad087611a870b12190816385851e816b02d43e78499002613dc2b8825104be1f3c24c84d709f61c6c608820513063cb410e42058f9e126426b84fb0e3a01bc38c8c091c5a2afc08d830504b61c2c3e085a913f102d63e782510932135c27d871b0d161c646048ed30f6101060208013040a0a2c020807f0c2a126400984f70492193471185bf0169092603f86150932135c32684fd0e3630443458dbb09aa201a103c249040d0a16326807e840b217c26b849909fa1c6c608845c816b12bc05a8b8681d7317c47b404180820a2c075885883470d2c15d40eb867601fc009835d034603ac27a87471a96339c72f8e3b002a25547a240eb90be126426b84fd0e323024102825101d508161c4881e834701fc00981a31896004c03f864d0346217c24c84d709fa1c6c6088eb109ea0d7412d837f040a339c7a18372840f3c5c3a4420590562fa440241a390be126426b84fd0e36304412f828503462fa440141a389ae148a020c28b06f6010442c406583360cec712820506c609c410381a303421fac40a874905b633aa020c28b04e20cec03f836305ee185412f866d1d9e0c7410280410c0a18ac24c84d709fa1c6c60886671afe2072020c363067609c418e8205040e0bdc767864700821b240328c5a8cdb0a2c30a833b05ee097c24c84d709fa1c6c60882710cce19b4712821f054e18146c0879d0c6d19b66c088028ccf135c55f8389060a1c2c422462b902a339a30ac01310bd0a2e14588588bd725cc1c48a088517004c03f885f09ae193414545e78712211a2f0c8fb1af225a221fc209087d143626b849901c213f2276c37b12c613b44c8430d86920c9c1b8428d8642064c763830d0519122e6dd89d884ef328413b810e875f1aa4087436f8be603520acc36102b10ae60bd8361109901fe023807f0026078c1b7849909ae0ae427d42bb85d20aea151c11d0a1901fe03f801303c60ebc245835b09320ce427b82a30ae3388c2f242a389b2126427e871b18220fd400687d50545128e3648457003601946528f108917004c0f185190932122c1d7c3af00260d6c0f18339093213dc00685e4875f004c0f1825f075d127e364845700ca04c21d7c519075e) (q (ReplayFast.packedGroup 6 0x14a40708519117903b607685288097012c47a40ed8b82179c3ff40e19436012e00180ed01c2047c023804b00821fdc71382531145047e070896901da14a41a380e1157e2322025c04b18e503b60258a2501c30104076832d00961f3c26b88d70712094c27f80e1117903b6145804b808203b4128804a81db004c0f1864d11e2135c36988ae8097010408f804709ea03b4326804b03c6135c20583d71c5613e438d8c111e5a23c2205c0ed0096047c32681e309ae011c43e832b07110aee78f8918823f22f4076804b03c6135c08f864d05761ffc2e08587110d0aee3fe85c1111d03b6205804709ea000c27b80ed00260f5c25785c31c56198c5c540ed8c9a03b445d886d1142386c3fa40ed882a03b44358f1f0fe503b62058047082a000c15d85af0fba08043ae87ff1cc21b4c07684d70b8a35ac43b86850c5221c220ac64d11e1102e3268891081622ec23c88a0881717043ff40ff81fe24ea140c28110c910062328b8282bf2ff40af43ed80b204c21e4c1a30b420eae07880f712510e3625f816686db1e0c4bb433780822242103cd55040d0c6e19a831a861f31c419b42eb882a38ca0efc1df13ed047e13e811e858f129c22d429d8e12043a07ece0901f90a3624883c8846b1bd437e84ba844b0bac14642178ede1a5c38d821709f907d60fa829c842f109c6f442099e3e24ca0f2cc55106d076661e884683831f8424941b9868a0d2448d418b9ada30141b640ff9286187449340ed8662062a06ec5d11bc2085a038cc3d12b5019e71389e0807730e401d404f97fe2782001c04f04fa047c1bd804f0f9e01041d5800309ee196c027827d04a2047a027c0670006004c0388041009e14bc2468e2310f9013e00981b9009e01c427e871b0d16388c020840080e3019c0018067008209f408f82310372178c0098e2b1122013c27e88f50e360d5460881e501da156c45783310cd218e418785ab0c5d019e0dc804100e2135c1c6871b1822019c0ec84890ae5019e02081b900e20e3438d8c110e32302407f8e21091609c413e811f06be135c17b8d61046a01040dc8071071a1c6c6088719181203fc710848b05ee125c19e82710e0a004c13e811f09ee251412a8209044a0c6c20584af058e186c22288f90382044c70780671bae0fb406e88da892f01040dc8071071a1c6c34584008917317c45240ff98be220a038c041002601c407f88a908f3136c369445d875623aa197c32f16be14b2205c271066a128a1fdc32f08f108d6020823511610ace1e98b6681bb0acc24b80dc8757118c3188b8305a70b4c47a405b80b6021a1c4c0410e1623c2108c7b5193d06e613e8c3d023d066e47c8160823f0104108852903be011c08f819b05ee09c41ab889103721c6426b846309fa170439f41b998123584716880083370844326811f0082084429481df008e0bdc1388335071a1c6438d8c09033606e471687fd09ce1fc20dccd8110cd066e1c682f7066a06e44a28105044a34d40cd88910e321c6c6048c111c5a0fec3fe41b987121c6460488911c5a1ffa08fc0410a52011c44888cd023e06e21c6c4d709fd0e2626b84631c5613f2194c37f162d09fe2ea84108423011c0ef852900820ca41a284d704fe388c108887c84ff22442318e2b0719076646a86d3114d041e24689d8812f025c00e40ff808223a2038c0411115011e02381de80cb284c3188b8314361874501404784fe011c03880ff00821ffc02083890e8e0324673804b066a1f3c1d5827105ee01942ab810703b10eae020838904b6339c02580031e861d1c28e83aa87131d1c064836909ea397c6a588f912a6088439541d989ae38ac27e871b1b0221f207fc1d9008e01c407f80410006102a07fc74701920da427a8e5f002623e41c482f701fd102e47888af1c3621f2038c0710653010446b40478652011a1fdc7dd0fe50e261ad833509e6368c0bd8e5f019223e439580371a6a3ad2194c04111ea1ffc38a8db511e2097c45742818c3a214a13fc041119103fe27a83691cbe339c5e789550e8e0cf47118f6901fe152a10bc3231de5084619286a280e301c44fd836b09ee1ce4038840b1435077e02088bc83b301043ff4071868a004c27b8c3f00e103fe07480ff0639075e1948351040216bc0eb827f042235620e8c1d1155a2e840ec8b9a83af1ad410b82810d723a520e3c3c9159501866a681c700c210420e8c1d103a6077c55c41d1976e074456c41d5871207540eb81e1156d07565da81d515ad0f263dd81b687132f1c56081d9174d0dce5828af702822a0a1aecacd09a60f245634353807a0e820fec067026106b60d681fc830f061c539434b81c631ea103c247040d0cde6d085cc86370bdc138820d0b221a9c2b48456860f0cbc6d742e594fa18c47818b82830f126c5324185830a061c36642db895631a2169c61d11990b3e1d98c9717290aee196833310dd0816277859681570814476865101550816055828b04a6081446b429d86661dd2102c8ed01560a2c14e825d117a0aec1028891113e0cfc37d8301119a232c74242bb85761e1c13342bb8d3a1ffa151c2e511990a7632588f485173d8c46b4285862a082472b426d926a3a9429842458e4e35f2117c41308220fdc1db88f8843b1fac32442079aa608ba102c8d710fa00943ff41b797a62fac1e88acc834721cc46780f91181) (ReplayFast.packedGroup 6 0x2f242cd855d011a0ea213cc4b505d62f120efc127002a195a093c279024e077a13cc0411e3e123423c81df04be0a2a074cdeb014e03a20efc041023e30f46e382790976147c0ef85870a260ccc1a282e71d3509e613c84fe851f097448742799b8e30f4213800d0b9a25c2137c0f30a390436191810c848b0c9410ec82311fd071e2cb8dc70ae61d1c1b48123187a148c0e381991c12144c307854a83630be44174005866606c4270800482832c9455d8141177d0816079876a83eb0d7426983d507962f7a0f7c4c11a89078618182c9071d07761b1821c83b70ef41db84b083ab07045a085351665070629c853716d506c62708c2c8327064c4d041a985e20ba451e41a788ca310a0c9c2f105ce266a0a3cc291dc904f61b9813d0272051c58d413d953a04f454441858986131a0bec6d503ea1b5a0b9c3490489058619e8d5b051a1d1c4ae8ce6828b24947728a3e800b16b400240b189ba02d46be40a98222012c020814504a20a2c12c837f016209440cc833102e628dc2d785bf02c202a45ae417384b202c40c9825102c3177c2df8b3c828b04441c4413b842e049e00a842681630dfc12c82510bbe0104128811f198606a41be81a71a7e02c42d88eb71abe049c5788496824f2a845ae81e1171d044612a809b009503a65fd849c8137095412d89c304aa211c12a825b01d20df413085bf024e0cc409d80b91cf6133c72b809b09ca04442e28412827716bc3cb4127802a386c48c40c18a3634ac06040e984c2095450c40af815e2c3409c8ac0815f04fc09d8a8680ff16b44c14015802a24440204015802a244403f84ef07ae371c05085e70b86096c1bf8b610ba20e2203fc07f122202bc0a2864d0bbe16fc00a80ab09de0f5c1ad8e5f069a2444064812301d202c447c8126828b36d423b41278bce05f2058c37f028902be00a834d1222034c025407f802a0d3403f80e904f101fe03f8015015613bc1ad8e5f069a371c48880af06fe02c409385df0b7e051406488f901a6164430781de824f09642fa85f304c2168438084db0b6a0752058c01509de0f5c4888c3d0a5d02be03f8015015613bc1eb8dc7122209442c8852f0c1e02840ef407f8c7e244403f825f0ca501fe00a835b069a048c07480b1122202f42c084f900fe0e0c27783d709ee371c27e80c9046202ac0bd8261015e160c26c852100ea06c407b8a8480ff244400a84ef07ae13dc6e384fd06b605ec08980ab067205842c980ef0a420b8c137832d0c160a3c35f86c504c201fc26c40e9805e00b439540b1802a18fc48880af04020ce41a6835b019208c4277817b07ae0dfc07481dd016103a60e6858304ca3adc2fa81da816312640f784e6815f24440cc4015824e390c71d80af03820ce42798bb3002a0582057c12706b60ce40578bcf01620e340bd40af815630f4093891101d2096c3808e431c7602bc2d585a91d02124a057c339015e038c00a8173071902be48880af0e5503a61ad875706720d6c09381851a52017c074822a8383049c1ad8339179e345421a817a830b059c0e084bf1cbd049e1ad87570242049c39d8121024e02ac48887a7040a1cac2d98cdd030905165ae8aa1028a2c1a0c2c4af026e0bdc0c24205824e1e9c0558911019223e40c241c182c2059c629877e802b0d6c6d1801502f502be057835b0162081468b84d1015606640c2c4af061e179c321417386b63a642d94171804613fa0afc0a702bd008e00682ed038100161998be90ed610bc3ae8023181206140b8800502e5000615a85f70e96187c00087550d6224c2001c00305c1061e00181868157000c05545e78006257a2f0c00311cd177e0018f348333000c0cc45d180063b522e6c0031c951706001888c8b63000c45545ab8006213a2d4c0031085168600189be8b2f000c42b4591800628022c3c003143915ce0018a3a8ae3000c471454b80062942297c003141914b6001896a8a53000c4b345238006234a290c0031391147e00188c48a3b000c5154519800628ba289c003144514360018a348a03000c43c44ff800623b227ec00313a113ee00189d689f3000c4f444f780062772276c0031135139e001899489b7000c4c644d98006262226bc00312991356001892c8977000c49044a3800626da24cc0031355125e00189048927000c414448b8006268a23cc00314f511de00189ec84832ddc5b18241160111962558d5281170d24045445b8f4a339a222c0a70c6510ce1cf8d5500662a02214c05d077d109e001893e8567101c23b428d899e384a0e3c00313ae36d450341b7838e0a3415981b6882b000c79d440b800629921d6ce2713950b9600182e48713000c4da433780062922145c00313d5085e001898083bb098432941c181da047e001819910c103b60018a3281c3000c6da89d0815307742f4404b8006285a023c5fd0851010600188608027000c53e400d94b6000e0208003009613642194003801a094c02584d9000613fc38d8c110026144c24488c68027000c46488f1001a30f43ff801303c6012c0238891001a235c45782550b6202a444f80ed0d6e0eb2023c00d04a2235a006c041117a01043ff800d042e03840238aa510f90036070811f0026078c19c835b008e00340e088e4823f038410b804709b2047c46b42178082012a08fc3450df10386070833681db136c10b40e181da))) (q (ReplayFast.packedGroup 6 0x323461e8a0b1b6a276c0da833f0c0a059437d8d51148205cc10980a114c21d7c51440df8136060c527409b8816026c3288a668137216c04d8975002a082204dc1b314d2216c3a08a0b04a2276c62f840b036629a442d89db1c3624cc6ae80a30b5e0cc43a087650cfa1ae410c85e90322037c1bf809b198e269a0d9c40b038206cc205864b14ce216c5cc8e271e3e0d144ed89330032282a0e0c64f149d06ce4ba840b0c9e293c0c1885a81f304f405540038006140428f80f90ae1000e001826f0975062e745893283070d1c0c1840b0316192c534418b8f9a1a7413341839732299a086c349021905ce3188b830a2e29a208ac335049103d6267876d02ca08e402b8cac817f06cc0bf86630ee60d1c0bf83210bce0bb40e087d30306181c304818b141e192c53884e10552144430181730dfe1b5436b855b022a302435b86c10c3e1ccc3a687530c1a02fc12982570b3603d44f0822500610706305817e83171a743258a708307060c32585e6830705fc2f38a710156060c30c81b30ee61e0c0c58e270cca290c2ce89e0836719442f34183815605fc0ab8993014e03c4048877304be060a0c2c025141d060e05c8ada82ff212c0bf81830cca061412f8c3d139636d44fd41859192179c0bf8a2d0ee60c9c0d98185124603cc10e8bff13f6094c4e541858ee6060c33285e7187a27ec63086d718221ddc37d833f07e9060e2f3817f0ca21dcc0c2869d13f6094c1d6417f946e212c0e0817f0bce0ce42678d6f1bfa395c0bf85e70c9e28e40e28665109628dc3a0825113f505fe3b9817f030619920bfc5e702fe1dcc51b81c7139600645ce89fa838f1dcc713872882ff23240bf8922838b28dc00a89231e3e212a0e0cf1f124506ce1a481858c9628e20c1c347173228da0bfca2d0ee63b9434987690d161b5c51b8e1918c230bc01889fb049e272a0bcca370c1629ba0bacce700be1d1a0b4c1690a260c9425d416986420cac26a415b809a085a0a2c529002a12ea094c15701e21422091cda705a503a6287878e80fb17b4329405381da13fc1778388808714a426b82ef0b8100c64d6860b132d00161aa8004804f02442e180031615007e2088031003e001c013836106d20d6c1b2834106220c5c02680ab09de05d4167804300fa129464b840d02ca132424781cb03860e74074872f025207340918afd15ee2c0457f8afb05fa014c13e819d0d422be429c81968247048c3124129811e0c041c74123833a3c2415640e9992e059405580e90156070c03b8799153607ec68c40e9824e0514409808d88a2217203ec02702ea06ca021c027006200d401e836906b6010a018c027062e023403e8030811b0134277841707ee0ff203ec02706c20d6c3f7807d0de61dda03ec02702ea1fbc2128369009a113c1678d5106b6322c021c36f0ca900c606487b30fdd00a61e483ab1239009e013804d09de371c0bd802900621944021833d0eed010e3bb833b01720794571403186fa1952013c07d0256009c02680ab09de10442068bf30192034c0c28e3700620b3c6668043011a023c0bf80e902461e4c6a883a3007e04a41578b028247087c09489a681d30dfc180408d804e01f42778bf3082200a40698e3704ba096c32a40438822034c71b80ab1a1607ec0fc825b16ae049c39780771535009e02684ef187a371c655817b059e02f406480290062009c021825f199a081c1bf825b1a16023c0e287931dda26a44d285811315010e0268cab09de05ec0648031004e0c741bf804d195613bc0bd80c90062194402682cf199a010c2df80b901a900c626787a51cad009e0268cab09de05ec0148123017a0b3c72f8dc7063a02ac0138ccd008600c43978b5680870e7413a850f011900c632a80e90062010a074c655008608e466f815b00d602ac09381e501d1056e32a85f50f19010e2fa87928003158c0004029809a1d2423f8c98804f0c740268cab0246007c16784ef1cbe05ec6e38c3d08c619546668c9706020bf463481cd033a09f4149829508fe2e0c0138c49008607b4285839d0f2600a2013c1cd02b6009c5ba8b4f17262cfc2b08600804f07342f1855b02d22d145bb8b35030617dc29b80270d421cdc2e487310b3614ac5b985f116e105a62ad81cd0bc605a45a08b2f00aa0ec437687350a5607e459d41698ab605a45a8805507621bac39b81970a4e0e740e041698302156c2f185f70a6e009c35087370dd2155439883b10b3614ac02a8b4d0be22d2a0adcb0916022c2c57d8af90ab601541d885371a761baa0a2c859125e056c529402983aa05145998b35168215841d486e915f21b8c01441458482065c2b0879f0d4104a60e68282824f2164173885281d3036433d868b0bf60c9c173892701d20512046c12b04f50136093808d09a2107400a81df009a101c20284830cad013609380150cae023420e804d09de123c6a18127002a1344020865b02f2077c1fb8c9d015605c40e383970a4a33ac2e680bd019e1e8c1ba86db0cfa04a43f78db3062605a4051863501b2097403a8077091504a61cd8af50c0a20fa026c127002a023420e84d102f2077c1fb8c9d023e04a43d187e50cae0da41c285250d2a1edc02641df89de132a0bcc4ef0766298c1398178811b049c00a8171023e118c0ef863f0772196c2f385c305fa178c2ea8bcb04f20f041d98bbd0be6) (q (ReplayFast.packedGroup 6 0xa6432e873d0dce0a045888b0f0aa6172a009c26706390036329825f002613fc006811f01da03344c98426819b0034020800302b2389c1454003819a099c00180cd02d21962001c11f002a371c00140cd84be008e32b8023019a1792001c5e7095e000c066c30f09fd008e08f864d09fe179c2e180230ef62d8205ac4cd0956112c21d844905b1028613882f7066a0b0408a4099866a0d5c13882a50456026472b409d808235bc082885d0156027405080411ade03ec00a84cf172a078c40f811b0846137c1aa8853093e186c05a8640814301040558d5d014635bc0778015044a060c11a876f103e010404e865110c635740518dad0806211c128883a813b0104327886480af010404782591529006604e811f013a0af400a830109d2027419e8d5b051a03ec00a8101057a028406682630b66397c11380571c4605840558019052a082c09f8605192201dc15a899d036a26ba050c015014104fe267864b172a078c136831e803301044168019044e0a52088c33117050276055801505c10206181835a80af015c02c85d71a421db202bc4e91a1a05ec02b831119d901561898426805715042c581f90a7e14f40e6802b074e02740fd834d0d421aac02a81eb0101027601583a70b1614fc0fc82b6805707e40158b568093017467a402b805602742a080490c9e162c0fc853d16da0f7458c80ab027e2a6c0f883dd07c201743d78cf505560b7a04ec58b0a7a14fc2c4853b009200ac04e8bd1098a04440c18a6e822316b45f6409d8c9e15ec04e84c501563d34149409d813a084c0f18275015502766b980aa8137030c10b402b8b12196c015858904b6177a015c36b0a822cdc0fc853f0a7614f42c5850b039a2f0c5ea8bf100560a1c6a786a50d96026a024c53b00922df204dc1fb03d62b3c5d6826b01360bcc19540518172079457340498b12195412d858b0b120c6432a8049022209542e381bb16fd012602481f916ad01262a0853d06c616240f581fb0b1607e42a0853f0a7a149c0e68a370caa096c12a820d0376070c04e8b37068201240cb83dd0d422e0c15786ab00a21d8c546409d946e11e443184e518d21e2c3b084cf0b46027462a818315d10d8e59b828717010bd61ae8b64856f2ee45dd81fb06cd0abe5d18baf15622c8c5d8813f056e0bd2024c54103f214fc29e858b039a0124356873703f60d32024c1f90a7e162c0e681fb010201241b7408186c62ac2024c26f00aa2b1c5f180490ec6157c67d82af1a920ac41b98b2880ab09bc02a87131902020415882af1c8a11fc546826b164d0dce23f8e44869b2cdc1a0834d1a9e0dbe5dc8bbb06cf09ac55d436596b22a5404d8b5284df0d945e88ac304de2f321b2c365013609ac5ee4365958e073c5654363975209ac5d5435d953609ac5b642ef823a0bba1adcbb9157609ec5e0435383062d921a6cbe515a209ac5eb434b8bde10421a0cb370aea00ac561433b836e0d2c103433785f20aaa198c26d13610cbe1398a9a855b0ab454d432b97da2f842a48b2c841b0bdc19a8271041a097c2ca8c3103d6115a191c07706433b4c0538ee683bf077c497427984f22dea18ec041062f05c4213800d1d060dd20b4c317187a047c0b8821706ce05a4213800d015611ec36b868b116a35e428c43178156109c02081cb001a1acc025431381e2072a177c27500ee054a175c119066d000e2e1800301222c4a134cb6d16ca09a45bd420384060d7c1bd83ae85c71cac2dc810e819b094c34380cd176502fe33280bf0e510b8618182d385922d5a15ac183152d0abe5ec8be704d62b4a156cb7b04f62d92136c99b0c3a26ea01dc0e90075097e10086510081096603c807709d90806328825904be02a462a828b040216d4197842684b302ac328811f0152097c12c8261055a030c15782b300ea1364326826d09450ace00a80d901461cac2dc84bd0f7e035a157c0a904be19e433d8c090d6e24d4326853108ed0ab6328813a8553030c31942a38b6a20ea14ac4531ad23312149c22514a509e65b2827916f10a162f7876085073c7c52e428187820e4a04dc3d1013509ee1e9809a84f30f3c04d407980f2026a13ac49b013509ce1e6809a84df0f2c04d426b878e026a134c3c50135073e1e1809a829b0bc40a64001839e0002133c0150cb506ee2f685588347080c14240298052068a0cac565032901f6322807c83370cf40cd419580aa06540dd4249899e1db40178c1c848314fc1a941d783ae11e20eac1d502810896250809a843f06cc0c584a9094a0e7202fc05f1b79087604d808f094219fa03bc077013504ee0ab813a84330acc1df420985da212a098c0591d9231340984207826e02aa0eac1d5034b052c0d241f58af215b40c541b7836e0fc404d41c7838e295a023c409056610f402341ed94de03cc4a041df81e6294a0eacacb02862a32013c5e7004d072e0cc80ec8213042467a41c7892a294a0e2c28110bd07066bc80f11ac906a619b84ff05c603b20c9c19303520a8c46b41938326227a093c1270ffd01ee03d809a83670fbc0fa809a83170fac3c9809a83070e4404d417388ea12dc2394165887e37f206fc2f90d9d024e1a485110daa301c17684e10f06380c04986fe814309a400c826a8127044c30d809303c5026e42d81b314d2026c5278349031606cc534809b149e102c26780df12ea) (ReplayFast.packedGroup 6 0x3c8c026804303c50136231841d094e11640438c9f00b6017402c8aed16862d5458b80c302320652025c19902e2012c1818b568097009c27f8a9b00ee1634001831704ba012c12b8817004613440cc81710cae17bc2f984f10c6a393c67983150b4e2d5c17e81f303ba0e542a7844d036d012e0b8802704ae012c0268aef16ae2dfc0f38232809b17bc0134003833213fc0b8800305fa013432b8ce7179e014c21381290395014e02a80270006013432b8ce70baa1d240ba813501c61d1c1b484f50046188419f805280ab000c026817103320bf432b8ce7179e13fc0c384b300ee38e455e40538332009c001804d1c8a32c478b82fd0cae008c26884f5187a014c00c858d09a213d475885d5081a13241ec845f07c606b2029c4070afd010e1f6811b162d009e27f865b00a6066402181cb084e009c1bf8055042e000c67381a9179e04a202ac053004e0b94001821680a7010c01381e30396109c21c80a8804f056c329802700a6072c21386d10096030c0af40538086196a013c65b0086194c0b5819900aa072c013805300ee2a6c0848b0280a7107453184a719ae302c65d84c3058d010e01d8043011e014a021c25b008600ec6ae8ef900a700c454d403b8086133c5ca825f008600ec12d8d5d044e01b4255806500a6088412880ab1ade00d4267864f00620ce400a837906fe140c03e8083019101f60f18da70c62232c05783e5166e01f458a4083890202842ff824b1a7a07d2032cd6f1aba00d400a87a501c604c40998ca103fa0c6c05083ea80a7010c6ae803b044e094405184cf0c9e35bc0188339002a014c7118b9503c60264032848104e20bdc074824c80a7010c01d82511aba028c32780310106014c0f1809900c9020e02180ab1aba00ec12d8d6f099e00c400a8357172a00d40f1811b01062a240718ca103fa08ac2558a990596100454e408385b612f201dc043099e31a400a8339008635746b7864f099e014c041809b09560dfc1ab850301921204138803a81370d5c12a82fb018231a425585030192120413880e90c5a184c28a82a71a560a5a04cc0c31df638b2041c043099e31a4029801503c602ac6d380150086014c04c8255026635bc6ae80350062140c1bc8a8901060f7c3ad8eff081d026602980150266078c02180ab1ade357401a864f04be00c4132835900da12ac318837f1b4e026404d40af95162a3c13682e912d9026e5c18a89162e09b469e83e5097a0a5c3e54099899e068a03ec631163a074c088406d9b4a010a029c043099e2e52021c0150086096c04d80a9046200c40cc80530d3619f406c80a30b721cac3df80ce80a7010c09d80a904be11e43a0819906a2005412d809b04620dfc0b68113015e01b4576847703ae1432021c25f0086014c3294043823e02a4118837f00620ce400a81130f7a2a5402180c306a230641594031806201f405581e3002a026408d8216813300c405580750712005403e80c70036026401882550332033473d80ce819b1cac2dc8ca0818f00c400a80c68133096c070407d8062047c03e8031019a129c04c40cd8b8600c42f380cd015216dc09d40cd806203341c4803100ea13fa066c03104aa096c08f80af802a205c79f8e7b05c501f6018806b06720054066807d0156038412a82fb102e04dc057812d0aae06643f38dfc81c302ac03a8031071101f60558077019a00c40358339002a0dfc09b80af0332049409680cf0d7a16cc07e83b3199e059c14e807d1365033e12f85df0b7e026c57940cd806201ac00a80ab00ee3cbc74f853f019a0e9466b803d027903361d984eb06720054647841d1b0a04bc667807d1d2d026603b84fe806302ac2678077172a193c0188015026618c40f18b8302462c62018c07700ea35746b78035099e0ce400a83571b4a12ac25481e30062140c04c80c9806a043c13b8ca101ce039416882cd099608f411585a51a5500c617d82f70b8600c4650895102362c82057c06b034a050204dc09b0151014e673837f0152010408f805301560ca405782170186046c57681e30f5e1d440b740af82ae08c42f0867105d6135c296823b028901b612d813b00da13fc02080a904be16fc2ef8b1f01c101b602080a90276030c12d8ce706fe08c41be825f01560664063811b03c601b43d781bf0b7e177c0578af30fce1efa063c041033202a409d80c306a208c4575816d1e7e205c34d82e30cfa028c06d409588b61d1a039c5f104f101b612f806d0ca607a43d7406d8152097c69340378b2a00ac6184005800a097c4314005866616b470f875d180e0014480807300da0ccc2d689011c3e1d9435c875d0d7600dc183883b10a6010440f8df9017a096c11b882c80e7217c7628036800b00142e3803680db371c40f403783b2207a009c0c707fd003631881c51705000e0068003008213d400a84270396368c05e815e800730f4006874700060c740258041002636d40ac84fa8027000c006831d002613fc7118019072e078c268806d041e033c06487a3006e058a036c003001a0c7427a8361031a0a2a01bc04102e20dd436d867d0dae1adc36a87050dba02f420a8f330c3617542f184f50c7e10ac05180d900d601dc039806d0b1a17cc14580171e72111c01b818b09220e9c0238409080e05cc2a784190afe04e408b846d0b32169c25c81ff012a085410d81810a66)))) (q (q (ReplayFast.packedGroup 6 0xfc00c8907008a01d402f803f0106006449781b91c320bc436c806f12f218140258113029a054c077843101fa24da025c03f0032012c022805f0732087449b805b00f1017e01f8083008a00640f1805f125e241c4a1806900ea0bc42e7811301fe0d840bb80bd1d1d01a603a8e1905e21b64037816302a5016e01f841d0256344c02d844e80bf012c039803e809700fc00c805f125e017c03d8491008a00fc4d08a5311ae01d419988d701e6057444b868d05ba012c0c9806f06c22aba02fc07b00be0c94034889f132226b40a388fe80d3017c02280ab064a01ec248807505e2225c0c2405f807e011402f81e30136023c00c890710fa01d454d405f80f6124401f8045003201f40418943120e21f449b80751c320bc423886d9124e01bc1b08ec0808b00fc00c80ab0106017c064804500f6026c03481e30226047404588130e1e0232045c07d0571011605580c9007e020c00c804480e701f4082404590b2204c432870f08a20e2c3bc808b10ba1b5c043811103c61374022406980f6124401f80ab003220b405788591026226442e405f807e02ac02f8069007e01cc6e38079811e0c040ea4073811e078c13a8073159501a6047803f00be01a40f1803304ea01cc5648d4d088615ac0db80e9105901a601f805f011e006403e812b0602064c1b2810500d20cea02fc12f1b8e0c040c98b56807f17bc0948099007e017c08f8043018e04c40718057102e3cfc08580f880bf097c01f80830156026c0f1805f13421e044a88df500c3302436a81aa80bf04a42fa805f00c201ec12f813d1dda1c5c1818d53044e068463580d4807f17d409e8129026a0ab403c807b04be02ac6a8803f03c104d60948099036e04d4082839e826b205c071405f8252026428585d3027e017c09a83bb025e04140be4135836604d4097413f8ba6142c094857d0b0a1c841da8817074a01ec0d9405f813215a42b5840d082232cc264881700be340c097813e827b097c13141378132048c19e8e4f045d04a6623808f02520f7c1a54129988e04f207cc1fd01f103a60558c4304ea2aa201cc01700720e1a04bc039012d03760c880dc805b015c19f82030f11002e005802d026d014e23e805280b329146c3403383c60e9c0198157025209a2019c3a702ae00cc308827f074203a45c1846b0112016458c41578bea055a0c4c45504d1061e0f688f08303198433d417d836e063c0d941738f5623ea01bc03704d1009e17a8027055903d648c8581128500be07a802f0f3618443724171844a27841498e2710b905be0258b5682db028402141698bba27620b3c92713a602944294163892a24da0b0c2ed124502b6056880c82bf0d1c20f404587f205f2003cc430f9201146f6839f073a091c5be80070a160a8c01f825d0e5207240e8882c82b7188c35741598e522e020abc32f16f500460088cf4825307ec047403d807200f40704005800a219203cc079025231e454d413981321032094c65f025104be03d84b0825301ec0c5847d0961032641680af85e22162002c005102501e603980790ffd01ee05080ab00e601ea040c08719e61e2426580391dfd01ee050808f153501e603c889e80e701ec03b882c80d30904103406394be20844b9405b810e107420440278ad6009a02ac567004d00860258080800300042f981290042338c02a87c50a9209a2010c5f30002015401087c50a91008602a80010be600843ca805a80432db454d835d04e62d945bd812f048e11242de80270ada2cdc0548b81041e15445a38537179e0ac401040018be60002029c6e50776018a000c055000201a43ca8053163101a6000805b8f8a009c134405386ba2a6c5b28d51160604e405540018f8a16fc029802700aa016c32a80630bb616ec11485450a862cdc1568b810852023c68081f703d2118c5c18b5700022d1a031c0630431014e12d808f004e015402980a9048e0ab2029c25b1ac601b40138055015e078c03483bf0c5a001c0318ce304a2014c14f84130b3e16ec2a3871704da0dfc16b4055819201cc0ab80270ad601520abc0c904f101ce03980c98192091a0a2c919040a283a094c5f10ce50326043804280ab01545bc40c18182019409483e70192070c24241418542170a09fc3e904dd02565cf89368007025400140b5816a000a09ec285000504ee2ce8002826f092400140938126000a09ac21f000504c664c800281eb03d4001412f834e000a096c2bd000504a60f78002824b05840014123851a000a08fc2cf000504661628002822f1bc400141158f4a000a088c4670005043e5ca800282132b1400141058f16000a07ec577000503b66b7800281cf356c00140e59aba000a071c761000503863b68002819f323400140cd999a000a064cc950005031e30b80028183138c00140af8a06000a054c4a5000502862558002813712a4001409989ca000a043c4cd0005020e325800280fb13a4001406d8c9e000a032c5070005016e282800280af133c001405596da073c5b2405397b22b4c13d8bee806b000c01a895d01c604c46668b95099e02ea026c61902fd012e1648188808731a400140419b4a000a015cc450005009e2ca802b0b1d008e72a86c8800701040138201000500260048007005a0ffa001c003009607dc0b88b568007000c013802302e213fc18b84d1009606641818057042e) (q (ReplayFast.packedGroup 6 0x31c0558077006600740b08099003e00340638047015500ce04c80c7020a02a40198087005e00f4081804904d22a642f6861108210126024803f8bea0ab201ec78901c239bc77c82f50e460ab2017c0990876112c040401f81560064006801f1b8e00bc2e1804d021e01dc01e800d003e01340878077003200bc2e18dc7007e1e2407080bf021e3be4551403f805e170c00e803e809b007401785c300ae00fe0268b80807b004405f8aa2805f006400f8dc7003a003401788fb12ee015c19e810f01ce028c02f402f803209c400b82f9003e0074041800d005e015c19e81231d3a043c0738077014600f401f8a1b18c2030c337403f84e2005c17c81bd02ca1df4653403d802e003400c8083003a00bc19e80e70146007c02b810f04e20be4669869d00be283a017c27105f2250c669869d1231007e00e80190106003400b81e3003e00bc4a188fb007e1a744918437123100be04c801f03c6020c02b8065096200bc05f803d007f03141b6403d836a28e2017c04500ae17bc09b401f8032020c00e801f085a044c1b0872d017a078c0068017005e24dc09d8066805f0d843d680b10c3600bc49182f904e21f0c62d8919035e36dc0da8e87121d00be096817f0369007e4a18a71025a031451c401d8106005c12e800d003a007c1a48bff001a00644578993139600bc01289c2805f005c21b8070803f23d44f980770e8a2ffc60080bd02be042450d401d813202ac063801d14e203cc122803f1435007604c80c7001a0d2402783490156003400b80f3048a2ffc12b89c28033005c12e801901720064003816715c5006600c8007119a0dac00e804502d10076713800c8033026400380570106293400688cd06d6006452187ad143e048c07d810101de0d24193806509220dc40aa86d900ee01bc04d815103c6044c4078da68033026402b8065001a031c0548e23006601dc16f82fd16aa2a54004854c801b001c429801704c221643ff800d1d4e2194193801f0032217440988dd1c01003600b808303c6003400c801d10c9007e04c800d002e098400c81050152020c0f1886510b200763ff83491026207c4b88df51096302406f83811075006600b826110b2005c006808310ca0c9c3ff881f00322174062884b05f210dc19e8271108e039c70380a31d5a181415f82a701ba20ea00cce230126212a006c08310ca005c13088590132371c1b0872d017a05ec08981e3001a00741a480170ffe217440980b10c36006200ec00d1b8e078c067812d092202ac42e89031095003604c83491b8e078c26e801706c21cb405e817b0242044c72f8105018e124401987ff001a35f430d8019102604ec151804a803325c442582f901be1f0c62d883b07b6211a006c099010e1dbc3b88c070d163044037866b08de10642658ead013e181400e800d102637fc059838101de212c0d8883a801b00f457a400784be0ac400c800701060032003c0990032216419383430ffe0ac409380cd00b2204c02b80650106043c43287a1103e00bc029801f000e062a00fc09900ae043c03280530bda007a02cc0cd10ba114442c40198562016446b808314be016c21181e3019a294c3d4801900bf01dc0c1806880b701640418a5f11ae015c02d8a251c46294c23881e3021e294c08c835280b70b5430781e3019a294a02cc0ab0106016c02f8057021e0b9c023c07700b1006604d80190766011a02fc05b019a017a034c43316c9017e1738343002e017c0348451021a0a3a034cea1126d017e53884511285016e158801703c6020c318842308ba2e0c173805b01fe2e3412e89f280b702640f182b10106117408e82e70846015c032849117ea1b6403782ef02a2031c0778a7102461f5451c4059953633a45ab40478f6a0302022c25d002d010662a80ac807f095c00b4039807203c401f842104fa16b40bc403f9af21a4c3b4832d0c7500e649b860b01ee09f42e182c28043276434e89c28033163400bc01904a602ac01f807b092200642ec8099007202f406980170172008416e804100d6023c791819f01360fb420681e307e6016440f84ad12ee2b8456e80d9083611a40c04041803217d412f802106020d7c1818039002e01040228717047e2a9a022c2430031010605c8044804300e42fa801701720084020804582b62b8a020c01904863bb2010c03f0032097c01c8017017205bc068807b011e0f8c7a084610556088c06a4017803200e406880cb04be02ac020801703360b4a00bc04100ae006401c80cb01a617d412f80ab007e1f1c31a8f391ca2062c0108017008e0a42020c057003200e406880cb04be0bfc18140398032176401f8411033e006401f8c3d00f6176420881db0132104c1fb85f504be02ac0208e51017202dc01c81230043008402281e08083006401f8c3d00f6176420881db0132104c1fb825f0156010407380e103360a6c0a082c91d760562020c0ab00f6124406b883b0192207c151804b0136078c08d8040809700045be40458136006a020c81307f6217201fc5f50032176404c803f0096332c7378017036e025c01c8412807f00641298041015600fc04c85f504be011404181e5020a2b940b883b303c6071c24a815f126e36744f0404b84a60062022c0190bb206cc2088211011d00fe61e801984be02ac01f8019008a264401289a0807f011403a83210033) (ReplayFast.packedGroup 5 0xc0b68005000e000c004808900ba1844021802f04d201542084005800202ac00180cd03c609d403b8a9d005e009a001c003021e046400280e701c20cf40088026800b001c08c80270016184465c8019006e1e12001c001000a078c055800312ee046c58c813300360084075802d022a15bc507400382d600540014005813200142588064800b010c00280130007001c0008655000601fc0068b7d12b608b40154003800e000c79b401380760002002c0010922078c00280ab0236004c01880ed01ca2c6401a8a9a8027078c055811b09be004c609861b003a0184243401d800e00040f180ab023605ac52e8a5f0e9e2c64504801b004216b405184408027001c383870d18221a7c2438df514ba0c1470f40058156137c20d811b1042334434b86990b8a19ac23783a702720fcc33040018132007431f80130002001402b810f018e007a014c5ad0095007e42f80130156007431f800510ba02743ea884a8003001c00087d110c50076432806d00272164055800710c612243b486df00263864630881f105a211c31e801c8027007c42e800710c612243b486df0b5a004c2178e1906ee00a441640138026388c40940139096001c43184890ece1a442d682ed007a35e443288130ed21b7c00180330e8e05d441d83450616211c0518012807b001c176886309121da436f830c803f001c431801f1dca1a4c3b48488803f204c01e836b003d00f601e8309068e207c092884b04121b0a01ec0071732218a019c003024a20ec1048dfa805337943b486df18c2093c4234027800e009a010c0571969007e0038654801700240054017802e26e200ec24f1075006602e8238801b389c4b940078132003400e80ab000e031c03b8032800f006412f8007147a007c00c825f14a600340418a5f0156007400b81e30faa289409682f904e225cc66980451eae008200fc01d00ae043c08c801f017a00fc005808900ba062200fc00d015601dc00e8a9b15de002c308401d8032097c46b801904be24bc04c80070032097c51e8017003a041401480df05f202e40208adf15ca050c0a4817102962b7401e8a7f010a02ea00ec0070032097c51e801f0032097c00e8028807b37fc34480070032097c0068083147a00a4138801705f206c421086051b360cdc188819d14be27646b080a512e6045c56d4029812200a42e187731615007e04c8491000e006412f800d010628f406380a900ee078c00f8a25038203c414486830d2e053c3138062803f097c00c801d802e037c083401981320064006801f018e02ac03b8033003a00f400080d5001f003c54d403d8132005c17c80b50209007604c801f001a))) (q (q (ReplayFast.packedGroup 3 0x160018057125e3c7c0004003800e00040018005014e002c02180a115c6247c5818f1f030d002e00080ab000a029c0018077001e2b8a002c0070006250400280ab0b5a002c087804301422df403681e3007216fc3e28d631286108c491825b0c5a249c22b82510045002e003800300522502002c00700060014005894102e624ba005c0070002001414180070002399c34586d711723c7c4c140098002399c34586d71d1622e41a1896c800b001c004816d0156000c61e800b12820014497400b86460002004c001001230f400180ab014e2b8c48f8b0301e606140ef4009800e000c4a0892f187a00165ce89188007) (ReplayFast.packedGroup 2 0x250a007c0070b7e0142006c5ad0013000400380050006015c0558941014e0ccc24689ef04b6005c03a82511432111415480bd1a52260a002c001000e000c0438057000a29bc4a08a5d004a389c7958a1913de28dc61e837b00110016000800300ae00145cc8347068a002c61e82ba8017000402b8f1f11f5)) (q (ReplayFast.packedGroup 1 0x34002800300ae021c05584c3028a002c053806d01ea2df405e834f0825002e0008057010e025405584410e86002c69480bd01b619ec34588fd00da) (ReplayFast.packedGroup 0 0x6015c0028009000216b4128800e8003000400380990012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21866 : (runProg 6 (evenMask 217) (s21866,get4 s21866 0) p21866).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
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
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h16 h38 h40 h60 h62 h64 h72 h76 h80 h88 h102 h103 h104 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u38 Z2337 38) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R (R (R (R Z6317 u16 16) u40 40) u80 80) u104 104)
  have u77 := (R (R (R (R Z6318 u16 16) u40 40) u80 80) u104 104)
  have u125 := (R (R (R (R Z6320 u16 16) u40 40) u80 80) u104 104)
  have u128 := (R (R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80) u104 104)
  have good : Claims4 f s21866 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4750 u72 72) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u29 Z1044 29),Z5527,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R (R (R u38 Z1948 38) u40 40) u46 46),(R u113 Z2934 113)⟩,⟨⟨Z167,(R Z4921 u76 76),Z167,Z167⟩,⟨Z1311,(R (R Z6723 u40 40) u104 104),Z1311,Z1311⟩,Z2229,Z3399⟩,⟨⟨Z502,Z5078,Z502,Z502⟩,⟨(R (R Z1464 u76 76) u124 124),(R (R Z7193 u16 16) u80 80),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64),Z3712⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5304 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R (R Z7465 u16 16) u40 40) u80 80) u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2651,(R (R (R Z4039 u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4783 u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1124 88),Z5601,(R u88 Z1124 88),(R u88 Z1124 88)⟩,(R u109 Z2116 109),Z3037⟩,⟨⟨(R Z244 u77 77),(R Z4952 u76 76),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1352,(R (R Z6788 u16 16) u80 80),Z1352,Z1352⟩,Z2257,Z3488⟩,⟨⟨Z550,Z5122,Z550,Z550⟩,⟨(R u29 Z1501 29),(R (R Z7304 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2518 113),Z3762⟩,⟨⟨Z926,(R (R Z5370 u60 60) u124 124),Z926,Z926⟩,⟨(R Z1761 u102 102),Z7554,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u113 Z2719 113),Z4252⟩⟩,⟨⟨⟨Z87,(R Z4820 u72 72),Z87,Z87⟩,⟨(R u88 Z1179 88),(R (R Z5669 u60 60) u124 124),(R u88 Z1179 88),(R u88 Z1179 88)⟩,Z2170,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z305,(R Z4980 u76 76),Z305,Z305⟩,⟨Z1390,Z6834,Z1390,Z1390⟩,(R u109 Z2314 109),Z3564⟩,⟨⟨Z574,(R (R Z5187 u60 60) u124 124),Z574,Z574⟩,⟨Z1553,(R (R Z7408 u16 16) u80 80),Z1553,Z1553⟩,(R u113 Z2552 113),Z3826⟩,⟨⟨Z979,Z5427,Z979,Z979⟩,⟨Z1818,(R (R Z7706 u40 40) u104 104),Z1818,Z1818⟩,(R (R Z2785 u102 102) u126 126),Z4511⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4895 u60 60) u72 72) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1245 88),(R (R Z5771 u60 60) u124 124),(R u88 Z1245 88),(R u88 Z1245 88)⟩,Z2188,Z3321⟩,⟨⟨(R u1 Z408 1),(R Z5036 u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1415,(R (R Z6937 u16 16) u80 80),Z1415,Z1415⟩,(R u45 Z2398 45),Z3620⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z5229,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 Z1591 93),(R (R Z7441 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2589 49),Z3875⟩,⟨⟨Z1009,(R (R Z5491 u60 60) u124 124),Z1009,Z1009⟩,⟨Z1854,(R (R Z7771 u40 40) u104 104),Z1854,Z1854⟩,Z2835,Z4692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4754 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1082 93),(R (R Z5539 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u103 Z2021 103),(R u62 Z2964 62)⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z4925 u76 76),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1323,(R (R Z6764 u16 16) u80 80),Z1323,Z1323⟩,Z2238,Z3451⟩,⟨⟨(R Z506 u76 76),Z5088,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1473 29),(R (R Z7198 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2505 49),Z3719⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5322,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7470 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2667,(R Z4095 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4794 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1134 88),(R (R Z5614 u60 60) u124 124),(R u88 Z1134 88),(R u88 Z1134 88)⟩,Z2133,Z3044⟩,⟨⟨(R u38 Z263 38),(R Z4960 u76 76),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1356,Z6799,Z1356,Z1356⟩,Z2273,Z3496⟩,⟨⟨Z556,Z5141,Z556,Z556⟩,⟨(R u29 Z1505 29),(R (R Z7362 u40 40) u104 104),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2523 49),Z3767⟩,⟨⟨Z931,Z5381,Z931,Z931⟩,⟨(R Z1786 u39 39),(R (R Z7589 u40 40) u104 104),(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R u62 (R u38 Z2742 38) 62),Z4345⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4825 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1190,(R (R Z5699 u60 60) u124 124),Z1190,Z1190⟩,Z2176,(R Z3263 u125 125)⟩,⟨⟨(R u103 Z341 103),(R (R (R Z4988 u60 60) u76 76) u124 124),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1401,Z6849,Z1401,Z1401⟩,(R u109 Z2322 109),Z3582⟩,⟨⟨Z581,Z5197,Z581,Z581⟩,⟨(R u29 Z1557 29),(R (R Z7416 u16 16) u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2556 113),Z3847⟩,⟨⟨Z986,Z5438,Z986,Z986⟩,⟨Z1826,Z7724,Z1826,Z1826⟩,Z2805,(R (R Z4544 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4905 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R Z1252 u72 72) 88),(R (R Z5787 u60 60) u124 124),(R u88 (R Z1252 u72 72) 88),(R u88 (R Z1252 u72 72) 88)⟩,Z2207,Z3331⟩,⟨⟨(R u65 Z446 65),(R Z5043 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1421,(R (R Z6993 u40 40) u104 104),Z1421,Z1421⟩,(R u109 Z2412 109),Z3642⟩,⟨⟨(R Z722 u77 77),(R (R Z5244 u60 60) u124 124),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 Z1595 93),(R (R Z7447 u16 16) u80 80),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u113 Z2603 113),Z3879⟩,⟨⟨(R u88 Z1021 88),Z5499,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R Z1866 u104 104),Z7776,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R Z4711 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4764 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1101,Z5573,Z1101,Z1101⟩,(R (R u103 Z2026 103) u104 104),Z2992⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R (R (R Z4934 u60 60) u76 76) u124 124),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1335,(R (R Z6779 u16 16) u80 80),Z1335,Z1335⟩,Z2242,Z3456⟩,⟨⟨(R Z511 u76 76),Z5101,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1484 93),Z7253,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2509 113),Z3735⟩,⟨⟨Z883,(R (R Z5337 u60 60) u124 124),Z883,Z883⟩,⟨(R u38 Z1723 38),(R (R Z7480 u16 16) u80 80),(R u38 Z1723 38),(R u38 Z1723 38)⟩,(R Z2676 u124 124),Z4134⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4800 u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1148,(R (R Z5640 u60 60) u124 124),Z1148,Z1148⟩,Z2152,(R Z3048 u124 124)⟩,⟨⟨Z290,(R Z4965 u76 76),Z290,Z290⟩,⟨Z1360,(R (R Z6810 u40 40) u104 104),Z1360,Z1360⟩,(R (R Z2292 u76 76) u124 124),Z3506⟩,⟨⟨(R Z560 u76 76),Z5150,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z7400 u16 16) u80 80),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u49 Z2527 49),Z3794⟩,⟨⟨Z941,(R (R Z5405 u60 60) u124 124),Z941,Z941⟩,⟨(R Z1791 u39 39),(R (R Z7610 u40 40) u104 104),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u38 Z2750 38),Z4367⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4845 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1229 88),Z5733,(R u88 Z1229 88),(R u88 Z1229 88)⟩,Z2180,(R u128 Z3310 128)⟩,⟨⟨(R u103 Z345 103),(R Z5006 u76 76),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1407,(R (R Z6860 u40 40) u104 104),Z1407,Z1407⟩,(R u109 Z2362 109),Z3596⟩,⟨⟨(R Z588 u16 16),(R (R Z5205 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1567 29),(R (R Z7420 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2575,Z3855⟩,⟨⟨Z992,Z5449,Z992,Z992⟩,⟨Z1833,(R (R Z7741 u40 40) u104 104),Z1833,Z1833⟩,(R u103 Z2816 103),(R (R Z4580 u60 60) u124 124)⟩⟩,⟨⟨⟨Z148,(R Z4909 u76 76),Z148,Z148⟩,⟨(R u93 Z1281 93),(R (R Z5851 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2212,Z3339⟩,⟨⟨Z471,(R (R (R Z5051 u60 60) u76 76) u124 124),Z471,Z471⟩,⟨Z1430,(R (R Z7075 u16 16) u80 80),Z1430,Z1430⟩,(R u109 (R u103 Z2422 103) 109),Z3653⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5262,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z7455 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2613 113),Z3883⟩,⟨⟨Z1025,Z5505,Z1025,Z1025⟩,⟨(R Z1870 u104 104),(R (R Z7809 u40 40) u104 104),(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R u128 Z2877 128),(R (R Z4733 u72 72) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4770 u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1118 u24 24),(R (R Z5581 u60 60) u124 124),(R Z1118 u24 24),(R Z1118 u24 24)⟩,Z2083,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨(R u65 Z226 65),(R Z4942 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1344,(R (R Z6784 u16 16) u80 80),Z1344,Z1344⟩,Z2249,Z3463⟩,⟨⟨Z518,(R (R Z5112 u60 60) u124 124),Z518,Z518⟩,⟨(R u93 Z1490 93),(R (R (R (R Z7299 u16 16) u40 40) u80 80) u104 104),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2513 113),Z3758⟩,⟨⟨Z908,Z5358,Z908,Z908⟩,⟨Z1754,Z7495,Z1754,Z1754⟩,Z2681,(R (R Z4179 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4809 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1172 u24 24),(R (R Z5651 u60 60) u124 124),(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R Z2159 u46 46),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z4974 u76 76),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1380,Z6815,Z1380,Z1380⟩,(R u45 Z2303 45),Z3531⟩,⟨⟨Z567,Z5179,Z567,Z567⟩,⟨(R u93 Z1529 93),(R (R Z7404 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 Z2532 49),Z3821⟩,⟨⟨Z960,(R (R Z5412 u60 60) u124 124),Z960,Z960⟩,⟨Z1800,(R (R Z7689 u40 40) u104 104),Z1800,Z1800⟩,Z2773,Z4419⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4856 u60 60) u72 72) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1236 88),Z5742,(R u88 Z1236 88),(R u88 Z1236 88)⟩,Z2184,(R u128 (R Z3315 u124 124) 128)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z5011 u76 76),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1411,Z6871,Z1411,Z1411⟩,(R u45 Z2385 45),Z3616⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z5218,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u93 Z1581 93),(R (R Z7437 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2579 49),Z3866⟩,⟨⟨Z999,(R (R Z5461 u60 60) u124 124),Z999,Z999⟩,⟨Z1846,(R (R Z7746 u40 40) u104 104),Z1846,Z1846⟩,(R u103 Z2823 103),Z4677⟩⟩,⟨⟨⟨Z160,(R Z4916 u76 76),Z160,Z160⟩,⟨(R u93 Z1293 93),(R (R Z5861 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2220,Z3392⟩,⟨⟨Z478,Z5062,Z478,Z478⟩,⟨Z1441,(R (R Z7188 u16 16) u80 80),Z1441,Z1441⟩,(R (R (R Z2456 u40 40) u46 46) u64 64),Z3677⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z5298,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u128 (R u88 Z1641 88) 128),(R (R (R (R Z7461 u16 16) u40 40) u80 80) u104 104),(R u128 (R u88 Z1641 88) 128),(R u128 (R u88 Z1641 88) 128)⟩,(R u113 Z2617 113),(R Z4006 u72 72)⟩,⟨⟨(R u88 Z1033 88),Z5517,(R u88 Z1033 88),(R u88 Z1033 88)⟩,(R u38 Z1934 38),(R u49 Z2908 49),(R (R Z4739 u72 72) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4751 u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u93 Z1070 93),(R (R Z5529 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R (R (R u38 Z1950 38) u40 40) u46 46),(R Z2942 u125 125)⟩,⟨⟨Z177,(R Z4922 u76 76),Z177,Z177⟩,⟨Z1316,(R (R Z6749 u16 16) u80 80),Z1316,Z1316⟩,Z2235,Z3433⟩,⟨⟨Z503,Z5081,Z503,Z503⟩,⟨(R (R Z1465 u76 76) u124 124),(R (R (R (R Z7194 u16 16) u40 40) u80 80) u104 104),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,(R u128 Z2467 128),Z3713⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5307 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R (R Z7466 u16 16) u40 40) u80 80) u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z2652 u60 60),(R (R (R Z4040 u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4784 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1125 88),Z5603,(R u88 Z1125 88),(R u88 Z1125 88)⟩,(R u109 Z2121 109),Z3038⟩,⟨⟨Z247,(R Z4953 u76 76),Z247,Z247⟩,⟨Z1353,(R (R Z6790 u16 16) u80 80),Z1353,Z1353⟩,Z2260,Z3489⟩,⟨⟨Z551,(R (R Z5124 u60 60) u124 124),Z551,Z551⟩,⟨(R u29 Z1502 29),(R (R Z7324 u40 40) u104 104),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2519 113),Z3763⟩,⟨⟨Z927,Z5377,Z927,Z927⟩,⟨Z1762,(R (R Z7580 u40 40) u104 104),Z1762,Z1762⟩,(R u113 Z2720 113),(R (R Z4302 u60 60) u124 124)⟩⟩,⟨⟨⟨Z88,(R Z4821 u72 72),Z88,Z88⟩,⟨(R u88 Z1180 88),(R (R Z5690 u60 60) u124 124),(R u88 Z1180 88),(R u88 Z1180 88)⟩,Z2171,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z308,(R Z4981 u76 76),Z308,Z308⟩,⟨Z1393,(R (R Z6840 u40 40) u104 104),Z1393,Z1393⟩,(R u109 Z2315 109),Z3566⟩,⟨⟨Z575,(R (R Z5191 u60 60) u124 124),Z575,Z575⟩,⟨(R u29 Z1554 29),(R (R Z7412 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2553 113),Z3827⟩,⟨⟨Z983,(R (R Z5428 u60 60) u124 124),Z983,Z983⟩,⟨Z1820,(R (R Z7707 u40 40) u104 104),Z1820,Z1820⟩,(R (R Z2786 u102 102) u126 126),Z4527⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4898 u60 60) u72 72) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R Z1248 u72 72) 88),(R (R Z5776 u60 60) u124 124),(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,Z2189,Z3325⟩,⟨⟨(R u65 Z434 65),(R Z5037 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1416,(R (R (R (R Z6938 u16 16) u40 40) u80 80) u104 104),Z1416,Z1416⟩,(R u109 Z2409 109),Z3632⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R (R Z5232 u60 60) u124 124),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 Z1592 93),(R (R Z7444 u16 16) u80 80),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u49 Z2590 49),Z3876⟩,⟨⟨(R Z1014 u24 24),Z5495,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1859,(R (R Z7772 u40 40) u104 104),Z1859,Z1859⟩,Z2840,(R (R Z4699 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4756 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1083 93),(R (R Z5548 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u103 Z2022 103),(R u62 Z2965 62)⟩,⟨⟨(R Z190 u72 72),(R Z4931 u76 76),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1327,Z6768,Z1327,Z1327⟩,Z2239,Z3452⟩,⟨⟨(R Z507 u76 76),Z5096,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1474 29),(R (R Z7199 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2506 113),Z3722⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5330,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7471 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2670,(R (R (R Z4110 u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4795 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1135 88),Z5633,(R u88 Z1135 88),(R u88 Z1135 88)⟩,Z2136,Z3045⟩,⟨⟨(R u38 Z265 38),(R Z4961 u76 76),(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1357,Z6800,Z1357,Z1357⟩,Z2279,Z3498⟩,⟨⟨Z557,Z5142,Z557,Z557⟩,⟨(R u29 Z1506 29),(R (R Z7370 u40 40) u104 104),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2524 49),Z3769⟩,⟨⟨Z932,Z5398,Z932,Z932⟩,⟨(R Z1787 u39 39),(R (R Z7597 u40 40) u104 104),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u62 Z2743 62),Z4355⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4835 u60 60) u72 72) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1193,(R (R Z5702 u60 60) u124 124),Z1193,Z1193⟩,Z2177,(R u128 Z3298 128)⟩,⟨⟨(R u103 Z342 103),(R Z4997 u76 76),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1402,(R (R Z6856 u40 40) u104 104),Z1402,Z1402⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3585⟩,⟨⟨Z585,Z5198,Z585,Z585⟩,⟨(R u29 Z1564 29),(R (R Z7417 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2557 113),Z3850⟩,⟨⟨Z988,(R (R Z5440 u60 60) u124 124),Z988,Z988⟩,⟨Z1827,Z7727,Z1827,Z1827⟩,(R Z2808 u39 39),Z4551⟩⟩,⟨⟨⟨Z141,(R Z4906 u76 76),Z141,Z141⟩,⟨(R u88 (R Z1253 u72 72) 88),(R (R Z5840 u60 60) u124 124),(R u88 (R Z1253 u72 72) 88),(R u88 (R Z1253 u72 72) 88)⟩,Z2209,Z3333⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5044 u60 60) u76 76) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1424,(R (R Z7053 u16 16) u80 80),Z1424,Z1424⟩,(R u109 (R u103 Z2419 103) 109),Z3644⟩,⟨⟨Z724,Z5253,Z724,Z724⟩,⟨Z1606,(R (R Z7450 u16 16) u80 80),Z1606,Z1606⟩,(R u113 Z2604 113),Z3880⟩,⟨⟨(R u88 Z1022 88),(R (R Z5500 u60 60) u124 124),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R Z1867 u104 104),(R (R Z7797 u40 40) u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u128 Z2868 128),(R (R Z4712 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4765 u60 60) u72 72) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1114,(R (R Z5574 u60 60) u124 124),Z1114,Z1114⟩,(R (R u103 Z2027 103) u104 104),(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R u1 Z195 1),(R Z4936 u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1336,(R (R Z6780 u16 16) u80 80),Z1336,Z1336⟩,Z2243,Z3458⟩,⟨⟨Z512,Z5103,Z512,Z512⟩,⟨(R u93 Z1485 93),Z7275,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2510 113),Z3737⟩,⟨⟨Z894,Z5345,Z894,Z894⟩,⟨Z1736,(R (R Z7483 u16 16) u80 80),Z1736,Z1736⟩,(R Z2678 u124 124),Z4163⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4801 u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1167,(R (R Z5644 u60 60) u124 124),Z1167,Z1167⟩,Z2156,(R Z3049 u124 124)⟩,⟨⟨(R Z294 u72 72),(R Z4967 u76 76),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1368,Z6811,Z1368,Z1368⟩,(R (R Z2293 u76 76) u124 124),Z3512⟩,⟨⟨(R Z561 u76 76),(R (R Z5154 u60 60) u124 124),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z7401 u16 16) u80 80),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u49 Z2529 49),Z3795⟩,⟨⟨Z944,Z5408,Z944,Z944⟩,⟨(R u103 Z1796 103),Z7612,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u62 (R u38 Z2751 38) 62),Z4407⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4846 u60 60) u72 72) u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1231 88),(R (R Z5735 u60 60) u124 124),(R u88 Z1231 88),(R u88 Z1231 88)⟩,Z2181,(R u128 (R (R Z3311 u124 124) u126 126) 128)⟩,⟨⟨(R u103 Z346 103),(R Z5007 u76 76),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1408,(R (R Z6861 u40 40) u104 104),Z1408,Z1408⟩,(R (R Z2381 u102 102) u126 126),Z3613⟩,⟨⟨(R Z590 u16 16),Z5211,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1568 29),(R (R Z7434 u16 16) u80 80),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u49 Z2576 49),Z3856⟩,⟨⟨Z993,(R (R Z5451 u60 60) u124 124),Z993,Z993⟩,⟨Z1834,(R (R Z7742 u40 40) u104 104),Z1834,Z1834⟩,(R u103 Z2819 103),(R (R Z4661 u60 60) u124 124)⟩⟩,⟨⟨⟨Z152,(R Z4910 u76 76),Z152,Z152⟩,⟨(R u93 Z1286 93),(R (R Z5854 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2213,Z3357⟩,⟨⟨Z472,(R Z5053 u76 76),Z472,Z472⟩,⟨Z1434,(R (R Z7077 u16 16) u80 80),Z1434,Z1434⟩,(R u109 (R u103 Z2423 103) 109),Z3656⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z5265 u60 60) u124 124),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z7456 u16 16) u80 80),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u113 Z2614 113),Z3885⟩,⟨⟨(R u88 Z1026 88),(R (R Z5507 u60 60) u124 124),(R u88 Z1026 88),(R u88 Z1026 88)⟩,Z1871,(R u128 (R u88 Z2881 88) 128),(R (R Z4736 u72 72) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4773 u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1119 u24 24),(R (R Z5585 u60 60) u124 124),(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R u45 Z2084 45),Z2999⟩,⟨⟨(R u65 Z227 65),(R Z4947 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1345,(R (R (R (R Z6785 u16 16) u40 40) u80 80) u104 104),Z1345,Z1345⟩,Z2251,Z3464⟩,⟨⟨Z519,Z5114,Z519,Z519⟩,⟨(R u93 Z1493 93),(R (R Z7300 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2515 113),Z3759⟩,⟨⟨Z920,(R (R Z5360 u60 60) u124 124),Z920,Z920⟩,⟨Z1758,Z7498,Z1758,Z1758⟩,(R u49 Z2682 49),(R (R Z4180 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4810 u60 60) u72 72) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1173 u24 24),Z5658,(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z2164,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R Z4975 u76 76),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1381,(R (R Z6831 u40 40) u104 104),Z1381,Z1381⟩,(R u45 Z2306 45),Z3536⟩,⟨⟨Z568,(R (R Z5180 u60 60) u124 124),Z568,Z568⟩,⟨(R u93 Z1531 93),(R (R Z7405 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2549 113),Z3823⟩,⟨⟨Z962,(R (R Z5416 u60 60) u124 124),Z962,Z962⟩,⟨(R u103 Z1808 103),(R (R Z7697 u40 40) u104 104),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R (R Z2781 u102 102) u126 126),(R (R Z4459 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4865 u60 60) u72 72) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1238 88),(R (R Z5744 u60 60) u124 124),(R u88 Z1238 88),(R u88 Z1238 88)⟩,Z2185,(R u128 (R (R Z3316 u124 124) u126 126) 128)⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R Z5014 u76 76),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1412,(R (R Z6902 u16 16) u80 80),Z1412,Z1412⟩,(R u45 Z2386 45),Z3617⟩,⟨⟨(R (R (R Z693 u13 13) u16 16) u46 46),(R (R Z5219 u60 60) u124 124),(R (R (R Z693 u13 13) u16 16) u46 46),(R (R (R Z693 u13 13) u16 16) u46 46)⟩,⟨(R u93 Z1582 93),(R (R Z7438 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2586 49),Z3868⟩,⟨⟨Z1003,(R (R Z5470 u60 60) u124 124),Z1003,Z1003⟩,⟨Z1848,Z7748,Z1848,Z1848⟩,(R u103 Z2827 103),Z4679⟩⟩,⟨⟨⟨Z161,(R Z4917 u76 76),Z161,Z161⟩,⟨Z1304,(R (R Z5863 u60 60) u124 124),Z1304,Z1304⟩,Z2223,Z3393⟩,⟨⟨Z491,(R (R Z5070 u60 60) u124 124),Z491,Z491⟩,⟨Z1444,(R (R Z7189 u16 16) u80 80),Z1444,Z1444⟩,(R (R (R Z2457 u16 16) u40 40) u46 46),Z3707⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z5299,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u128 Z1645 128),(R (R (R (R Z7462 u16 16) u40 40) u80 80) u104 104),(R u128 Z1645 128),(R u128 Z1645 128)⟩,Z2628,(R Z4023 u72 72)⟩,⟨⟨(R u88 Z1034 88),(R (R Z5518 u60 60) u124 124),(R u88 Z1034 88),(R u88 Z1034 88)⟩,(R u38 Z1943 38),(R u113 Z2921 113),(R (R Z4740 u72 72) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4752 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1076 93),Z5536,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u103 Z2015 103),Z2946⟩,⟨⟨Z183,(R Z4923 u76 76),Z183,Z183⟩,⟨Z1321,Z6751,Z1321,Z1321⟩,Z2236,Z3434⟩,⟨⟨Z504,Z5083,Z504,Z504⟩,⟨(R u29 Z1468 29),(R (R Z7195 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u128 Z2473 128),Z3716⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5311 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7468 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2660,(R Z4051 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4788 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1127,(R (R Z5605 u60 60) u124 124),Z1127,Z1127⟩,(R u109 Z2122 109),Z3042⟩,⟨⟨Z261,(R Z4954 u76 76),Z261,Z261⟩,⟨Z1354,Z6793,Z1354,Z1354⟩,Z2269,Z3493⟩,⟨⟨Z554,Z5128,Z554,Z554⟩,⟨(R u29 Z1503 29),(R (R Z7345 u40 40) u104 104),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2521 113),Z3764⟩,⟨⟨Z929,Z5378,Z929,Z929⟩,⟨(R Z1763 u102 102),Z7582,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u113 Z2726 113),(R (R Z4303 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4822 u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1181 88),Z5693,(R u88 Z1181 88),(R u88 Z1181 88)⟩,Z2174,(R u128 Z3242 128)⟩,⟨⟨(R Z323 u39 39),(R Z4986 u76 76),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1394,Z6841,Z1394,Z1394⟩,(R u109 Z2318 109),Z3572⟩,⟨⟨Z579,Z5193,Z579,Z579⟩,⟨(R u29 Z1555 29),(R (R Z7414 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2554 113),Z3829⟩,⟨⟨Z984,Z5431,Z984,Z984⟩,⟨Z1821,Z7715,Z1821,Z1821⟩,Z2787,Z4531⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4902 u60 60) u72 72) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R Z1250 u72 72) 88),(R (R Z5780 u60 60) u124 124),(R u88 (R Z1250 u72 72) 88),(R u88 (R Z1250 u72 72) 88)⟩,Z2197,Z3327⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5039 u60 60) u76 76) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1418,(R (R Z6939 u16 16) u80 80),Z1418,Z1418⟩,(R u109 (R u103 Z2410 103) 109),Z3633⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z5234,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u93 Z1593 93),(R (R (R (R Z7445 u16 16) u40 40) u80 80) u104 104),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2591 49),Z3877⟩,⟨⟨(R u88 Z1016 88),(R (R Z5496 u60 60) u124 124),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1864,(R (R Z7773 u40 40) u104 104),Z1864,Z1864⟩,Z2841,(R (R Z4700 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4757 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1091,Z5567,Z1091,Z1091⟩,(R (R u103 Z2024 103) u104 104),(R Z2970 u60 60)⟩,⟨⟨(R Z191 u76 76),(R Z4932 u76 76),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1328,(R (R Z6771 u40 40) u104 104),Z1328,Z1328⟩,Z2240,Z3454⟩,⟨⟨(R Z508 u76 76),Z5098,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1477 29),Z7243,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2507 113),Z3724⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5335,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7472 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2673,(R (R (R Z4111 u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4796 u60 60) u72 72) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1137 88),(R (R Z5635 u60 60) u124 124),(R u88 Z1137 88),(R u88 Z1137 88)⟩,Z2150,(R Z3046 u124 124)⟩,⟨⟨(R u38 Z267 38),(R Z4962 u76 76),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1358,Z6803,Z1358,Z1358⟩,(R Z2289 u124 124),Z3500⟩,⟨⟨Z558,Z5143,Z558,Z558⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z7372 u40 40) u104 104),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u49 Z2525 49),Z3771⟩,⟨⟨Z934,(R (R Z5400 u60 60) u124 124),Z934,Z934⟩,⟨(R Z1788 u39 39),(R (R Z7607 u40 40) u104 104),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u62 (R u38 Z2748 38) 62),(R (R Z4358 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4838 u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1200,(R (R Z5706 u60 60) u124 124),Z1200,Z1200⟩,Z2178,(R u128 Z3299 128)⟩,⟨⟨Z343,(R (R (R Z4999 u60 60) u76 76) u124 124),Z343,Z343⟩,⟨Z1404,(R (R Z6857 u40 40) u104 104),Z1404,Z1404⟩,(R u109 Z2356 109),Z3589⟩,⟨⟨(R Z586 u16 16),Z5203,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1565 29),(R (R Z7418 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2558 113),Z3852⟩,⟨⟨Z989,Z5443,Z989,Z989⟩,⟨Z1828,(R (R Z7733 u40 40) u104 104),Z1828,Z1828⟩,(R Z2810 u39 39),(R (R Z4577 u60 60) u124 124)⟩⟩,⟨⟨⟨Z146,(R Z4907 u76 76),Z146,Z146⟩,⟨Z1254,(R (R Z5844 u60 60) u124 124),Z1254,Z1254⟩,Z2210,Z3335⟩,⟨⟨(R Z455 u77 77),(R (R (R Z5048 u60 60) u76 76) u124 124),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1425,(R (R Z7071 u16 16) u80 80),Z1425,Z1425⟩,(R u109 Z2420 109),Z3649⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z5255 u60 60) u124 124),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R (R (R Z7453 u16 16) u40 40) u80 80) u104 104),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u113 Z2605 113),Z3881⟩,⟨⟨Z1023,Z5502,Z1023,Z1023⟩,⟨Z1868,(R (R Z7798 u40 40) u104 104),Z1868,Z1868⟩,(R u128 Z2871 128),(R (R Z4727 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4768 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1116 u24 24),Z5576,(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R (R u103 Z2028 103) u104 104),(R (R Z2994 u124 124) u126 126)⟩,⟨⟨(R Z218 u13 13),(R Z4938 u76 76),(R Z218 u13 13),(R Z218 u13 13)⟩,⟨Z1337,(R (R Z6782 u16 16) u80 80),Z1337,Z1337⟩,Z2246,Z3460⟩,⟨⟨Z513,Z5104,Z513,Z513⟩,⟨(R u93 Z1486 93),(R (R Z7294 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2511 113),Z3741⟩,⟨⟨Z906,Z5347,Z906,Z906⟩,⟨Z1752,Z7490,Z1752,Z1752⟩,(R Z2679 u124 124),Z4175⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4802 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1169 u24 24),Z5646,(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R Z2157 u46 46),(R Z3050 u124 124)⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4968 u76 76),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1369,Z6812,Z1369,Z1369⟩,(R (R Z2294 u76 76) u124 124),Z3527⟩,⟨⟨(R Z562 u76 76),Z5173,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1527 93),(R (R Z7402 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2530 49),Z3799⟩,⟨⟨Z945,(R (R Z5409 u60 60) u124 124),Z945,Z945⟩,⟨(R u103 Z1797 103),Z7618,(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u62 (R u38 Z2754 38) 62),(R (R Z4411 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4853 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1232 88),Z5739,(R u88 Z1232 88),(R u88 Z1232 88)⟩,Z2182,(R u128 (R (R Z3312 u124 124) u126 126) 128)⟩,⟨⟨(R Z347 u72 72),(R Z5008 u76 76),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1409,Z6863,Z1409,Z1409⟩,Z2382,Z3614⟩,⟨⟨(R Z591 u16 16),Z5212,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1569 29),(R (R Z7435 u16 16) u80 80),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u49 Z2577 49),Z3857⟩,⟨⟨Z997,Z5458,Z997,Z997⟩,⟨Z1838,(R (R Z7743 u40 40) u104 104),Z1838,Z1838⟩,(R u103 Z2821 103),(R (R Z4663 u60 60) u124 124)⟩⟩,⟨⟨⟨Z158,(R Z4911 u76 76),Z158,Z158⟩,⟨(R u93 Z1287 93),(R (R Z5857 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2214,Z3368⟩,⟨⟨Z473,(R (R (R Z5055 u60 60) u76 76) u124 124),Z473,Z473⟩,⟨(R Z1437 u60 60),(R (R Z7079 u16 16) u80 80),(R Z1437 u60 60),(R Z1437 u60 60)⟩,(R u109 Z2424 109),Z3672⟩,⟨⟨Z767,(R (R Z5274 u60 60) u124 124),Z767,Z767⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z7457 u16 16) u80 80),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u113 Z2615 113),Z3886⟩,⟨⟨(R u88 Z1027 88),Z5515,(R u88 Z1027 88),(R u88 Z1027 88)⟩,(R u109 (R u103 Z1911 103) 109),(R u128 (R u88 Z2884 88) 128),(R (R Z4737 u72 72) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4780 u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1121 u24 24),Z5593,(R Z1121 u24 24),(R Z1121 u24 24)⟩,(R u109 Z2110 109),Z3018⟩,⟨⟨(R u65 Z232 65),(R Z4948 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1347,(R (R Z6786 u16 16) u80 80),Z1347,Z1347⟩,Z2253,Z3465⟩,⟨⟨Z522,Z5116,Z522,Z522⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z7301 u16 16) u80 80),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R u113 Z2516 113),Z3760⟩,⟨⟨Z923,Z5366,Z923,Z923⟩,⟨(R Z1759 u102 102),Z7516,(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u113 Z2708 113),(R (R Z4243 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4814 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1175 88),(R (R Z5660 u60 60) u124 124),(R u88 Z1175 88),(R u88 Z1175 88)⟩,Z2165,(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩,⟨⟨Z300,(R (R (R Z4976 u60 60) u76 76) u124 124),Z300,Z300⟩,⟨Z1383,Z6832,Z1383,Z1383⟩,(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),Z3540⟩,⟨⟨Z569,Z5182,Z569,Z569⟩,⟨(R u93 Z1532 93),(R (R Z7406 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2550 113),Z3824⟩,⟨⟨Z967,Z5425,Z967,Z967⟩,⟨(R u103 Z1809 103),Z7702,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R Z2783 u102 102),Z4467⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4886 u60 60) u72 72) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1240 88),(R (R Z5747 u60 60) u124 124),(R u88 Z1240 88),(R u88 Z1240 88)⟩,Z2186,Z3318⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R Z5016 u76 76),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1413,(R (R Z6917 u16 16) u80 80),Z1413,Z1413⟩,(R u45 Z2394 45),Z3618⟩,⟨⟨(R (R (R Z694 u13 13) u16 16) u46 46),Z5223,(R (R (R Z694 u13 13) u16 16) u46 46),(R (R (R Z694 u13 13) u16 16) u46 46)⟩,⟨(R u93 Z1583 93),(R (R Z7439 u16 16) u80 80),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u49 Z2587 49),Z3873⟩,⟨⟨Z1004,Z5489,Z1004,Z1004⟩,⟨Z1852,(R (R Z7769 u40 40) u104 104),Z1852,Z1852⟩,(R u103 Z2830 103),(R (R Z4682 u60 60) u124 124)⟩⟩,⟨⟨⟨Z165,(R (R (R Z4918 u60 60) u76 76) u124 124),Z165,Z165⟩,⟨Z1307,(R (R Z5867 u60 60) u124 124),Z1307,Z1307⟩,Z2224,Z3395⟩,⟨⟨Z492,Z5073,Z492,Z492⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z7191 u16 16) u80 80),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,(R (R (R Z2458 u16 16) u46 46) u64 64),Z3708⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R Z5300 u60 60) u124 124),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u128 (R u88 Z1647 88) 128),(R (R (R (R Z7463 u16 16) u40 40) u80 80) u104 104),(R u128 (R u88 Z1647 88) 128),(R u128 (R u88 Z1647 88) 128)⟩,(R Z2649 u60 60),(R Z4035 u72 72)⟩,⟨⟨Z1039,Z5521,Z1039,Z1039⟩,(R (R (R u38 Z1945 38) u40 40) u46 46),(R u113 Z2927 113),(R (R Z4747 u72 72) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4753 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1077 93),Z5537,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u103 Z2016 103),(R u62 Z2953 62)⟩,⟨⟨(R (R Z188 u72 72) u76 76),(R Z4924 u76 76),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1322,Z6759,Z1322,Z1322⟩,Z2237,Z3437⟩,⟨⟨Z505,(R (R Z5085 u60 60) u124 124),Z505,Z505⟩,⟨(R u29 Z1470 29),(R (R Z7197 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R (R Z2483 u80 80) u104 104),Z3718⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5321,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7469 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2666,(R Z4065 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4789 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1133 88),Z5610,(R u88 Z1133 88),(R u88 Z1133 88)⟩,(R u109 Z2128 109),Z3043⟩,⟨⟨(R u38 Z262 38),(R Z4955 u76 76),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1355,Z6795,Z1355,Z1355⟩,Z2270,Z3495⟩,⟨⟨Z555,(R (R Z5135 u60 60) u124 124),Z555,Z555⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z7354 u40 40) u104 104),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,Z2522,Z3765⟩,⟨⟨Z930,(R (R Z5379 u60 60) u124 124),Z930,Z930⟩,⟨Z1765,Z7583,Z1765,Z1765⟩,(R Z2731 u125 125),Z4314⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4823 u60 60) u72 72) u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1186,(R (R Z5695 u60 60) u124 124),Z1186,Z1186⟩,Z2175,(R u128 Z3244 128)⟩,⟨⟨Z340,(R Z4987 u76 76),Z340,Z340⟩,⟨Z1396,(R (R Z6848 u40 40) u104 104),Z1396,Z1396⟩,(R u109 Z2319 109),Z3575⟩,⟨⟨Z580,Z5194,Z580,Z580⟩,⟨(R u29 Z1556 29),(R (R (R (R Z7415 u16 16) u40 40) u80 80) u104 104),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2555 113),Z3830⟩,⟨⟨Z985,Z5437,Z985,Z985⟩,⟨Z1822,Z7718,Z1822,Z1822⟩,Z2796,(R (R Z4543 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4904 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R Z1251 u72 72) 88),(R (R Z5783 u60 60) u124 124),(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,Z2199,Z3328⟩,⟨⟨(R u65 Z441 65),(R Z5042 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1419,(R (R Z6941 u16 16) u80 80),Z1419,Z1419⟩,(R u109 Z2411 109),Z3641⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z5242,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 Z1594 93),(R (R Z7446 u16 16) u80 80),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2602 113),Z3878⟩,⟨⟨(R u88 Z1020 88),Z5498,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R Z1865 u104 104),(R (R Z7774 u40 40) u104 104),(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R Z4710 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4758 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1095,(R (R Z5569 u60 60) u124 124),Z1095,Z1095⟩,(R (R u103 Z2025 103) u104 104),Z2982⟩,⟨⟨(R (R Z192 u72 72) u76 76),(R Z4933 u76 76),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1330,Z6777,Z1330,Z1330⟩,Z2241,Z3455⟩,⟨⟨(R Z509 u76 76),(R (R Z5099 u60 60) u124 124),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z7251,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u113 Z2508 113),Z3733⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5336,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7474 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2675 u124 124),(R (R (R Z4112 u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4798 u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1146,Z5638,Z1146,Z1146⟩,Z2151,(R Z3047 u124 124)⟩,⟨⟨Z281,(R (R (R Z4963 u60 60) u76 76) u124 124),Z281,Z281⟩,⟨Z1359,Z6807,Z1359,Z1359⟩,(R (R Z2291 u76 76) u124 124),Z3505⟩,⟨⟨(R Z559 u76 76),(R (R Z5145 u60 60) u124 124),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1508 29),(R (R Z7398 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2526 49),Z3793⟩,⟨⟨Z936,Z5402,Z936,Z936⟩,⟨Z1789,(R (R Z7609 u40 40) u104 104),Z1789,Z1789⟩,(R u62 Z2749 62),(R (R Z4359 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4844 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1228 88),(R (R Z5714 u60 60) u124 124),(R u88 Z1228 88),(R u88 Z1228 88)⟩,Z2179,(R u128 Z3300 128)⟩,⟨⟨(R u103 Z344 103),(R Z5005 u76 76),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1406,(R (R Z6858 u40 40) u104 104),Z1406,Z1406⟩,(R u109 Z2359 109),Z3591⟩,⟨⟨(R Z587 u16 16),Z5204,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1566 29),(R (R Z7419 u16 16) u80 80),(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2574,Z3854⟩,⟨⟨Z991,Z5448,Z991,Z991⟩,⟨Z1832,Z7734,Z1832,Z1832⟩,(R Z2813 u39 39),(R (R Z4579 u60 60) u124 124)⟩⟩,⟨⟨⟨Z147,(R Z4908 u76 76),Z147,Z147⟩,⟨(R u29 Z1255 29),(R (R Z5847 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2211,Z3337⟩,⟨⟨Z459,(R Z5050 u76 76),Z459,Z459⟩,⟨Z1427,(R (R (R (R Z7074 u16 16) u40 40) u80 80) u104 104),Z1427,Z1427⟩,(R u109 Z2421 109),Z3651⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z5258,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z7454 u16 16) u80 80),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u113 Z2612 113),Z3882⟩,⟨⟨Z1024,(R (R Z5503 u60 60) u124 124),Z1024,Z1024⟩,⟨(R Z1869 u104 104),(R (R Z7806 u40 40) u104 104),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u128 (R u88 Z2875 88) 128),(R (R Z4728 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4769 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1117 u24 24),(R (R Z5578 u60 60) u124 124),(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R u103 Z2029 103),(R (R Z2995 u124 124) u126 126)⟩,⟨⟨(R u65 Z221 65),(R Z4939 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1341,(R (R Z6783 u16 16) u80 80),Z1341,Z1341⟩,Z2247,Z3462⟩,⟨⟨Z516,Z5109,Z516,Z516⟩,⟨(R u93 Z1489 93),(R (R Z7296 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2512 113),Z3756⟩,⟨⟨Z907,(R (R Z5349 u60 60) u124 124),Z907,Z907⟩,⟨Z1753,Z7494,Z1753,Z1753⟩,(R Z2680 u124 124),Z4176⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4803 u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1171 u24 24),(R (R Z5647 u60 60) u124 124),(R Z1171 u24 24),(R Z1171 u24 24)⟩,(R Z2158 u46 46),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4973 u76 76),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1370,Z6813,Z1370,Z1370⟩,(R u45 Z2302 45),Z3528⟩,⟨⟨(R Z563 u76 76),(R (R Z5175 u60 60) u124 124),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1528 93),(R (R (R (R Z7403 u16 16) u40 40) u80 80) u104 104),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2531 49),Z3800⟩,⟨⟨Z959,Z5411,Z959,Z959⟩,⟨(R u103 Z1798 103),Z7620,(R u103 Z1798 103),(R u103 Z1798 103)⟩,Z2764,(R (R Z4412 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4854 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1234 88),(R (R Z5740 u60 60) u124 124),(R u88 Z1234 88),(R u88 Z1234 88)⟩,Z2183,(R u128 (R (R Z3313 u124 124) u126 126) 128)⟩,⟨⟨Z354,(R (R (R Z5009 u60 60) u76 76) u124 124),Z354,Z354⟩,⟨Z1410,Z6869,Z1410,Z1410⟩,(R u45 Z2383 45),Z3615⟩,⟨⟨Z671,Z5216,Z671,Z671⟩,⟨(R u93 Z1580 93),(R (R (R (R Z7436 u16 16) u40 40) u80 80) u104 104),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2578 49),Z3861⟩,⟨⟨Z998,Z5459,Z998,Z998⟩,⟨(R Z1840 u40 40),(R (R Z7745 u40 40) u104 104),(R Z1840 u40 40),(R Z1840 u40 40)⟩,Z2822,(R (R Z4664 u60 60) u124 124)⟩⟩,⟨⟨⟨Z159,(R Z4915 u76 76),Z159,Z159⟩,⟨(R u93 Z1292 93),Z5859,(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2217,Z3385⟩,⟨⟨Z475,Z5058,Z475,Z475⟩,⟨Z1440,(R (R Z7173 u16 16) u80 80),Z1440,Z1440⟩,Z2435,Z3675⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R (R Z5295 u60 60) u124 124),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z7458 u16 16) u80 80),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u113 Z2616 113),(R Z3982 u72 72)⟩,⟨⟨(R u88 Z1032 88),Z5516,(R u88 Z1032 88),(R u88 Z1032 88)⟩,(R u109 (R u103 Z1912 103) 109),(R u49 Z2895 49),(R (R Z4738 u72 72) u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z4781 u60 60) u72 72) u124 124),Z35,Z35⟩,⟨(R u88 Z1122 88),(R (R Z5595 u60 60) u124 124),(R u88 Z1122 88),(R u88 Z1122 88)⟩,(R u109 Z2115 109),(R Z3023 u60 60)⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4949 u60 60) u76 76) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1350,(R (R Z6787 u16 16) u80 80),Z1350,Z1350⟩,Z2255,Z3467⟩,⟨⟨Z531,Z5117,Z531,Z531⟩,⟨Z1500,(R (R Z7302 u16 16) u80 80),Z1500,Z1500⟩,(R u113 Z2517 113),Z3761⟩,⟨⟨Z924,Z5368,Z924,Z924⟩,⟨(R Z1760 u102 102),Z7546,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u113 Z2713 113),(R (R Z4244 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4815 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1177 88),Z5665,(R u88 Z1177 88),(R u88 Z1177 88)⟩,Z2166,Z3211⟩,⟨⟨Z302,(R Z4978 u76 76),Z302,Z302⟩,⟨Z1389,Z6833,Z1389,Z1389⟩,(R u109 Z2313 109),Z3563⟩,⟨⟨Z573,(R (R Z5184 u60 60) u124 124),Z573,Z573⟩,⟨(R u93 Z1534 93),(R (R Z7407 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2551 113),Z3825⟩,⟨⟨Z970,Z5426,Z970,Z970⟩,⟨Z1815,(R (R Z7705 u40 40) u104 104),Z1815,Z1815⟩,(R (R Z2784 u102 102) u126 126),(R (R Z4503 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4891 u60 60) u72 72) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1242 88),(R (R Z5751 u60 60) u124 124),(R u88 Z1242 88),(R u88 Z1242 88)⟩,Z2187,Z3320⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z5018 u60 60) u76 76) u124 124),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1414,(R (R Z6935 u16 16) u80 80),Z1414,Z1414⟩,(R u45 Z2395 45),Z3619⟩,⟨⟨(R (R (R Z695 u13 13) u16 16) u46 46),Z5224,(R (R (R Z695 u13 13) u16 16) u46 46),(R (R (R Z695 u13 13) u16 16) u46 46)⟩,⟨(R u93 Z1590 93),(R (R Z7440 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2588 49),Z3874⟩,⟨⟨Z1005,Z5490,Z1005,Z1005⟩,⟨Z1853,(R (R Z7770 u40 40) u104 104),Z1853,Z1853⟩,(R u103 Z2833 103),(R (R Z4683 u60 60) u124 124)⟩⟩,⟨⟨⟨Z166,(R Z4920 u76 76),Z166,Z166⟩,⟨Z1309,(R (R Z6716 u16 16) u80 80),Z1309,Z1309⟩,Z2225,Z3397⟩,⟨⟨Z495,Z5075,Z495,Z495⟩,⟨(R (R Z1463 u76 76) u124 124),(R (R Z7192 u16 16) u80 80),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64),Z3710⟩,⟨⟨(R Z776 u77 77),Z5302,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u128 (R u88 Z1650 88) 128),(R (R (R (R Z7464 u16 16) u40 40) u80 80) u104 104),(R u128 (R u88 Z1650 88) 128),(R u128 (R u88 Z1650 88) 128)⟩,(R Z2650 u60 60),(R (R (R Z4038 u60 60) u72 72) u124 124)⟩,⟨⟨Z1042,Z5526,Z1042,Z1042⟩,(R (R (R u38 Z1946 38) u40 40) u46 46),(R u113 Z2933 113),(R (R (R (R Z4748 u60 60) u72 72) u76 76) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21866 ok21866)
