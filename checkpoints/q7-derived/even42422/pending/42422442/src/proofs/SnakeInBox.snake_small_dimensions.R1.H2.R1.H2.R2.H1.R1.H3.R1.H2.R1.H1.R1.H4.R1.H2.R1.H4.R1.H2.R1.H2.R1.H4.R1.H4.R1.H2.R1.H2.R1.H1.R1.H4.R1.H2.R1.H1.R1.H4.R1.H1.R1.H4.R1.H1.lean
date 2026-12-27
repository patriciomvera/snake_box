import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s39320 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9445881521099197104318) (lf 7674728314962298044424) (lf 57349)) (node (lf 846763051944411276) (lf 810737553593761820) (lf 8707800060372300988486) (lf 846763051944411276)) (node (lf 2056371) (lf 8265006119719660945432) (lf 2056371) (lf 2056371)) (node (lf 1745049) (lf 1107970729880502284) (lf 1745049) (lf 1745049))) (node (node (lf 40133852274697) (lf 3326251) (lf 114359142055956) (lf 40133852274697)) (node (lf 22542605918217) (lf 1008905283517022260) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115943859833552900) (lf 7084333443002902364200) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876131) (lf 1130512368188047382) (lf 1876131) (lf 1876131))) (node (node (lf 3154239495) (lf 3490145) (lf 17181229094) (lf 3154239495)) (node (lf 91277957880799342247591950) (lf 1144031961552699459) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1679437) (lf 8265096203806836424750) (lf 1679437) (lf 1679437)) (node (lf 7315742795) (lf 1130538757541249062) (lf 7315742795) (lf 7315742795))) (node (node (lf 117110136316053) (lf 819744752043212816) (lf 140748628820006) (lf 117110136316053)) (node (lf 93696104730989123407855638) (lf 7896071233846752313360) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709085556881) (lf 8265060189303468556360) (lf 123709085556881) (lf 123709085556881)) (node (lf 16443547829) (lf 1130534362313244752) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1335443) (lf 3416479) (lf 1153049057083326472) (lf 1335443)) (node (lf 1368227) (lf 963856087936163868) (lf 8781713142954398154832) (lf 1368227)) (node (lf 12685058205) (lf 7084306414808068325404) (lf 12685058205) (lf 12685058205)) (node (lf 2056415) (lf 1130504671069667342) (lf 2056415) (lf 2056415))) (node (node (lf 92919001325701) (lf 3522875) (lf 108861718052886) (lf 92919001325701)) (node (lf 57727649128457) (lf 1144014371850010678) (lf 57727649128457) (lf 57727649128457)) (node (lf 1035945575462789314) (lf 7379562412976084877352) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7852630117) (lf 2056240) (lf 7852630117) (lf 7852630117))) (node (node (lf 44531361898505) (lf 3482023) (lf 17181376568) (lf 44531361898505)) (node (lf 4362477615) (lf 9371630615761105649680) (lf 4362477615) (lf 4362477615)) (node (lf 112713566560397) (lf 7527172400960118521908) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927727) (lf 138005084799024) (lf 7449927727) (lf 7449927727))) (node (node (lf 47832446984211) (lf 963877532305375248) (lf 1044943972181000240) (lf 47832446984211)) (node (lf 31339772813337) (lf 9371954874934276915216) (lf 31339772813337) (lf 31339772813337)) (node (lf 8929188018558074372242) (lf 9371954913417183887446) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17114783975) (lf 1130537662861443182) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 11074084997) (lf 3277077) (lf 675618012652552206) (lf 11074084997)) (node (lf 15369281669) (lf 918826688061136936) (lf 15369281669) (lf 15369281669)) (node (lf 12819292335) (lf 7896017197248293535772) (lf 12819292335) (lf 12819292335)) (node (lf 761933) (lf 10403086356) (lf 761933) (lf 761933))) (node (node (lf 11476787339) (lf 3211591) (lf 8781478923887937257494) (lf 11476787339)) (node (lf 1044936279962468488) (lf 1008913531800387648) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12101532530700077023300) (lf 8265105207707556298792) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 9003074085041038983332) (lf 16510050422) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 114358941237388) (lf 3391869) (lf 129756331606096) (lf 114358941237388)) (node (lf 31339638579221) (lf 7527028265980833103888) (lf 31339638579221) (lf 31339638579221)) (node (lf 7449747527) (lf 7527136373262611120182) (lf 7449747527) (lf 7449747527)) (node (lf 7449976881) (lf 1130538758749208632) (lf 7449976881) (lf 7449976881))) (node (node (lf 963870385950048390) (lf 878300893584719896) (lf 8560172056890246201400) (lf 963870385950048390)) (node (lf 12953526455) (lf 7379454317788934766616) (lf 12953526455) (lf 12953526455)) (node (lf 9003002017000365523092) (lf 936833943771676680) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023657) (lf 90169080578056) (lf 2023657) (lf 2023657)))) (node (node (node (lf 2617434119) (lf 3490079) (lf 1044913185855242254) (lf 2617434119)) (node (lf 127005338443943) (lf 1144021519413788718) (lf 127005338443943) (lf 127005338443943)) (node (lf 140750441906360) (lf 7527172387765978988572) (lf 140750441906360) (lf 140750441906360)) (node (lf 23623114844) (lf 1130534358286712852) (lf 23623114844) (lf 23623114844))) (node (node (lf 112709673787525) (lf 3424597) (lf 101166076067876) (lf 112709673787525)) (node (lf 103365502861452) (lf 963882476215304259) (lf 103365502861452) (lf 103365502861452)) (node (lf 15638012101) (lf 9371765740242601426990) (lf 15638012101) (lf 15638012101)) (node (lf 16040911047) (lf 137999849750566) (lf 16040911047) (lf 16040911047))) (node (node (lf 29139004497941) (lf 116561319460899) (lf 135256305746036) (lf 29139004497941)) (node (lf 134702322458773) (lf 7379508356586416799760) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510223433) (lf 7527172407557188288576) (lf 6510223433) (lf 6510223433)) (node (lf 7986896979) (lf 936857584546742342) (lf 7986896979) (lf 7986896979))) (node (node (lf 10268876937) (lf 954852741401444376) (lf 8707755023276515573828) (lf 10268876937)) (node (lf 499763) (lf 7379508360984463310872) (lf 499763) (lf 499763)) (node (lf 135804116066455) (lf 747682759690207244) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056427) (lf 1153011673687425032) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1106053) (lf 141304358772929) (lf 7674737322161552801800) (lf 1106053)) (node (lf 8117414155484147122316) (lf 864780749122306076) (lf 8707908146763358076998) (lf 8117414155484147122316)) (node (lf 9224227824150015983770) (lf 8265042148516679974936) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1646745) (lf 698139315632504846) (lf 1646745) (lf 1646745))) (node (node (lf 79791760533807327459983364) (lf 3522863) (lf 134150351650836) (lf 79791760533807327459983364)) (node (lf 57727649128487) (lf 1144013272338382900) (lf 57727649128487) (lf 57727649128487)) (node (lf 7822338331541218279556) (lf 8264925063722461151272) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892515) (lf 1130531059885998102) (lf 1892515) (lf 1892515))) (node (node (lf 96216999387271) (lf 3195235) (lf 13959299120) (lf 96216999387271)) (node (lf 131404458746023) (lf 1144037463741677664) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535388872717) (lf 9371954891426951331886) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943819) (lf 138001057775664) (lf 16040943819) (lf 16040943819))) (node (node (lf 6641530511650192507012) (lf 878307490117713936) (lf 8707800042780114944038) (lf 6641530511650192507012)) (node (lf 101717107859607) (lf 7896107262643771342864) (lf 101717107859607) (lf 101717107859607)) (node (lf 114912656949392) (lf 8265105225299742343240) (lf 114912656949392) (lf 114912656949392)) (node (lf 69826975260759) (lf 1130538760359821392) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 872488965) (lf 3547567) (lf 6789077436038792790028) (lf 872488965)) (node (lf 10773348927599102173218) (lf 1008913529384468508) (lf 1153052362329145452) (lf 10773348927599102173218)) (node (lf 4362592303) (lf 9371702679952213475356) (lf 4362592303) (lf 4362592303)) (node (lf 1728667) (lf 1130512367651176462) (lf 1728667) (lf 1728667))) (node (node (lf 110512261243017) (lf 3440961) (lf 130851950936086) (lf 110512261243017)) (node (lf 128104447402149) (lf 918839888039215168) (lf 128104447402149) (lf 128104447402149)) (node (lf 1035945575395639430) (lf 8265006128515753967656) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564517) (lf 16845930564) (lf 7852564517) (lf 7852564517))) (node (node (lf 44533509398541) (lf 3309941) (lf 129755526299716) (lf 44533509398541)) (node (lf 3288670225) (lf 6715317483540607893520) (lf 3288670225) (lf 3288670225)) (node (lf 114912724033677) (lf 9371846808334429126708) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735147) (lf 17181925424) (lf 8523735147) (lf 8523735147))) (node (node (lf 84023517546404981246148614) (lf 1008913528579162128) (lf 1071971067906097200) (lf 84023517546404981246148614)) (node (lf 35737953542185) (lf 6715317487938654404632) (lf 35737953542185) (lf 35737953542185)) (node (lf 64327135158293) (lf 10402988040) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781943) (lf 140754334629998) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13221601413) (lf 3408153) (lf 9529851918) (lf 13221601413)) (node (lf 25841275035655) (lf 1008898681950502947) (lf 25841275035655) (lf 25841275035655)) (node (lf 35738222010417) (lf 7379517370382741323804) (lf 35738222010417) (lf 35738222010417)) (node (lf 15101305037) (lf 1130494775867523092) (lf 15101305037) (lf 15101305037))) (node (node (lf 15944059559947) (lf 3375437) (lf 1153029266813255702) (lf 15944059559947)) (node (lf 7181033515) (lf 954873083104755784) (lf 7181033515) (lf 7181033515)) (node (lf 13490512069) (lf 7084360467899201519662) (lf 13490512069) (lf 13490512069)) (node (lf 7047274567) (lf 747687708499165220) (lf 7047274567) (lf 7047274567))) (node (node (lf 1543675923) (lf 3506557) (lf 17181573200) (lf 1543675923)) (node (lf 64325255864357) (lf 9371702673355143708688) (lf 64325255864357) (lf 64325255864357)) (node (lf 5033746447) (lf 9371810780636921724982) (lf 5033746447) (lf 5033746447)) (node (lf 7315726417) (lf 1130517868833275972) (lf 7315726417) (lf 7315726417))) (node (node (lf 31337759301641) (lf 864774695634100248) (lf 9002902921859335503928) (lf 31337759301641)) (node (lf 106115288703145) (lf 9371702677753190219800) (lf 106115288703145) (lf 106115288703145)) (node (lf 65426780905495) (lf 1130534357481406472) (lf 65426780905495) (lf 65426780905495)) (node (lf 2105589) (lf 107761266884616) (lf 2105589) (lf 2105589)))) (node (node (node (lf 10134560903) (lf 3227941) (lf 1153022669206519822) (lf 10134560903)) (node (lf 100617059360903) (lf 864790088998453300) (lf 100617059360903) (lf 100617059360903)) (node (lf 614467) (lf 9371846795140289593372) (lf 614467) (lf 614467)) (node (lf 17248821471) (lf 10403102742) (lf 17248821471) (lf 17248821471))) (node (node (lf 10537246853) (lf 3539287) (lf 127554355527716) (lf 10537246853)) (node (lf 1062952877562298508) (lf 1008918479804039244) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 14027399305) (lf 7896071250339426730030) (lf 14027399305) (lf 14027399305)) (node (lf 15503777959) (lf 1130511269750145062) (lf 15503777959) (lf 15503777959))) (node (node (lf 46731190509573) (lf 684626312694005776) (lf 6789149506826970382372) (lf 46731190509573)) (node (lf 9002839869819446395028) (lf 8264952072126085890064) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510223377) (lf 9371846814931498893376) (lf 6510223377) (lf 6510223377)) (node (lf 16577880275) (lf 1130533262130511942) (lf 16577880275) (lf 16577880275))) (node (node (lf 1286299) (lf 1008889885857439768) (lf 8560226106682844512324) (lf 1286299)) (node (lf 1414164371881738282) (lf 9371756720948718764056) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1761493) (lf 1130504670935449612) (lf 1761493) (lf 1761493)) (node (lf 208914457788476) (lf 1153012773199069192) (lf 208914457788476) (lf 208914457788476))))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1153030365385375752) (lf 1597573)) (node (lf 19193643022) (lf 900827138327379996) (lf 1153049061244076102) (lf 19193643022)) (node (lf 532541) (lf 8265060162915189489688) (lf 532541) (lf 532541)) (node (lf 190221686292554) (lf 10403037198) (lf 190221686292554) (lf 190221686292554))) (node (node (lf 79791760605869320014209028) (lf 3408183) (lf 8707800032884510294036) (lf 79791760605869320014209028)) (node (lf 31339370061861) (lf 900819985864613942) (lf 31339370061861) (lf 31339370061861)) (node (lf 1630279) (lf 7379508369780556333096) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 1130537656955863062) (lf 1990851) (lf 1990851))) (node (node (lf 95667176464522) (lf 3178857) (lf 2097200) (lf 95667176464522)) (node (lf 1071952929991475342) (lf 6641512492847125954576) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100344827939109294114947140) (lf 7896026217641687826484) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 893035) (lf 138001997414448) (lf 893035) (lf 893035))) (node (node (lf 7822230220957683957892) (lf 900827137522073616) (lf 936849882931986480) (lf 7822230220957683957892)) (node (lf 9076653869361651925158) (lf 7896125277042280857616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728595) (lf 8265096220299510841420) (lf 1728595) (lf 1728595)) (node (lf 65427854778423) (lf 1130534363923857512) (lf 65427854778423) (lf 65427854778423)))) (node (node (node (lf 1409392645) (lf 3293449) (lf 114358605185036) (lf 1409392645)) (node (lf 12148088997) (lf 810740295393411107) (lf 12148088997) (lf 12148088997)) (node (lf 516151) (lf 7379481341585722294300) (lf 516151) (lf 516151)) (node (lf 1810525) (lf 1130531059349127182) (lf 1810525) (lf 1810525))) (node (node (lf 7379454317793297612932) (lf 3547567) (lf 6789140491931134230550) (lf 7379454317793297612932)) (node (lf 101716168319113) (lf 954868679756505152) (lf 101716168319113) (lf 101716168319113)) (node (lf 40136939708425) (lf 7896107275837910876200) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241477) (lf 16846028880) (lf 15638241477) (lf 15638241477))) (node (node (lf 10035389090457605750792) (lf 3252619) (lf 114362497499206) (lf 10035389090457605750792)) (node (lf 12282405043) (lf 7822122127965194256400) (lf 12282405043) (lf 12282405043)) (node (lf 121509793800333) (lf 9371864822732938641460) (lf 121509793800333) (lf 121509793800333)) (node (lf 139654017663206) (lf 936849887965347896) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 118209782161559) (lf 734172511369134104) (lf 1071984262045827120) (lf 118209782161559)) (node (lf 11511056563710617616424) (lf 7822122132363240767512) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 12544308438262509879316) (lf 85221278351368) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140204310192311) (lf 639585917098639368) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1105927) (lf 3440925) (lf 114358739402766) (lf 1105927)) (node (lf 56628003266567) (lf 819750800632234030) (lf 56628003266567) (lf 56628003266567)) (node (lf 1441187619047702576) (lf 8264961085922410414108) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14832738461) (lf 1130511268542185492) (lf 14832738461) (lf 14832738461))) (node (node (lf 9887797112474236461060) (lf 3490125) (lf 8560226081394077073430) (lf 9887797112474236461060)) (node (lf 1925291) (lf 963880277192015939) (lf 1925291) (lf 1925291)) (node (lf 128107132035271) (lf 7896017207143898185774) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986798663) (lf 1130504672546062372) (lf 7986798663) (lf 7986798663))) (node (node (lf 14161191059) (lf 3408255) (lf 135255500439656) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 7379481334988652527632) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1504246260973486094) (lf 9371846809433940754486) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 1657385143260479568) (lf 1071964473856475204) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1261038683667218452) (lf 900803493189935128) (lf 8781587028970692018232) (lf 1261038683667218452)) (node (lf 12416622761) (lf 7379481339386699038744) (lf 12416622761) (lf 12416622761)) (node (lf 12618104419007622332438) (lf 698136016963354636) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2007225) (lf 129751499767816) (lf 2007225) (lf 2007225)))) (node (node (node (lf 11208351879) (lf 3162407) (lf 1153049057485979662) (lf 11208351879)) (node (lf 6715398561535624495238) (lf 900827139937992756) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1663171) (lf 9371864809538799108124) (lf 1663171) (lf 1663171)) (node (lf 1153045214564942032) (lf 1130494776001740822) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 7526974222789667537028) (lf 3473755) (lf 101166210285606) (lf 7526974222789667537028)) (node (lf 26941189349391) (lf 1008922871206674499) (lf 26941189349391) (lf 26941189349391)) (node (lf 1663051) (lf 7896107279136445759534) (lf 1663051) (lf 1663051)) (node (lf 13282128667113555558440) (lf 1130517866820010022) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 99516071190675) (lf 756694357259911184) (lf 1044925280483147812) (lf 99516071190675)) (node (lf 31339772796967) (lf 7527091316375616405520) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510223437) (lf 9371864829330008408128) (lf 6510223437) (lf 6510223437)) (node (lf 7852679221) (lf 1107994370387132486) (lf 7852679221) (lf 7852679221))) (node (node (lf 33537050976269) (lf 1144003925751349272) (lf 1153035866970128452) (lf 33537050976269)) (node (lf 1548443) (lf 7822239225953552613400) (lf 1548443) (lf 1548443)) (node (lf 1761481) (lf 1130512367516958732) (lf 1761481) (lf 1761481)) (node (lf 210015244697662) (lf 1071931485487235080) (lf 210015244697662) (lf 210015244697662))))) (node (node (node (node (lf 1597575) (lf 3293443) (lf 1153035862943596552) (lf 1597575)) (node (lf 319523) (lf 954852741669879836) (lf 8781695128555888640080) (lf 319523)) (node (lf 12953559221) (lf 9371909843336049639448) (lf 12953559221) (lf 12953559221)) (node (lf 2056413) (lf 1130494775464869902) (lf 2056413) (lf 2056413))) (node (node (lf 92919001325703) (lf 3277113) (lf 1153055654958497812) (lf 92919001325703)) (node (lf 57728185999397) (lf 954870335600754742) (lf 57728185999397) (lf 57728185999397)) (node (lf 6912794631) (lf 7379517376979811090472) (lf 6912794631) (lf 6912794631)) (node (lf 7315726437) (lf 16845668388) (lf 7315726437) (lf 7315726437))) (node (node (lf 9346855575561) (lf 3285391) (lf 127555697705016) (lf 9346855575561)) (node (lf 35737416622121) (lf 7526956208386795044880) (lf 35737416622121) (lf 35737416622121)) (node (lf 100344827939109294114897932) (lf 7822284277342989189172) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906676941) (lf 138004279394352) (lf 15906676941) (lf 15906676941))) (node (node (lf 5838675991) (lf 954842291477438480) (lf 936856480001851440) (lf 5838675991)) (node (lf 9076653868811560468630) (lf 8265096187314162008080) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16309199059) (lf 9371954907919625748556) (lf 16309199059) (lf 16309199059)) (node (lf 13798732086115580952630) (lf 140754334580840) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 4630683653) (lf 3375377) (lf 17181016076) (lf 4630683653)) (node (lf 125906229469349) (lf 864783498371137576) (lf 125906229469349) (lf 125906229469349)) (node (lf 1040447) (lf 9371729701549977747484) (lf 1040447) (lf 1040447)) (node (lf 6510321693) (lf 1107970730014720014) (lf 6510321693) (lf 6510321693))) (node (node (lf 2885787659) (lf 3260741) (lf 140747555078166) (lf 2885787659)) (node (lf 828755251310133384) (lf 963877535526600768) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729796874309) (lf 7896125290236420390952) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676901) (lf 16846258284) (lf 15906676901) (lf 15906676901))) (node (node (lf 114908697059465) (lf 3449251) (lf 134153707094086) (lf 114908697059465)) (node (lf 16308953267) (lf 6420223621556246741008) (lf 16308953267) (lf 16308953267)) (node (lf 8707800064226900869260) (lf 8265105214304626065460) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139654017630382) (lf 1130533261190987832) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 963853893275631750) (lf 878294296514854936) (lf 140753461166128) (lf 963853893275631750)) (node (lf 101717107974297) (lf 6420223625954293252120) (lf 101717107974297) (lf 101717107974297)) (node (lf 16443416773) (lf 882790748243132424) (lf 16443416773) (lf 16443416773)) (node (lf 2023669) (lf 6789077433839769534472) (lf 2023669) (lf 2023669)))) (node (node (node (lf 4764803079) (lf 3359007) (lf 17181032462) (lf 4764803079)) (node (lf 88859811120682653817520134) (lf 918841538044854318) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1153027620231151800) (lf 7822284264148849655836) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 17114587351) (lf 1044920335634071572) (lf 17114587351) (lf 17114587351))) (node (node (lf 10537246859) (lf 3539279) (lf 8781695096670051434518) (lf 10537246859)) (node (lf 15906201765) (lf 1144024264971190339) (lf 15906201765) (lf 15906201765)) (node (lf 128106595147913) (lf 7379517380278345973806) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577798375) (lf 1071946881670430756) (lf 16577798375) (lf 16577798375))) (node (node (lf 1220629) (lf 3539327) (lf 135255768875116) (lf 1220629)) (node (lf 103916265447589) (lf 8264925050528321617936) (lf 103916265447589) (lf 103916265447589)) (node (lf 5436448841) (lf 8265096208204882935862) (lf 5436448841) (lf 5436448841)) (node (lf 1657384043480219696) (lf 1107993270875504708) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 10268893333) (lf 918817891967852568) (lf 1153049060304551992) (lf 10268893333)) (node (lf 12953526425) (lf 8264925054926368129048) (lf 12953526425) (lf 12953526425)) (node (lf 14967038103) (lf 698140415009931276) (lf 14967038103) (lf 14967038103)) (node (lf 1908921) (lf 6125057697579801018376) (lf 1908921) (lf 1908921)))) (node (node (node (lf 13356032135) (lf 3309863) (lf 9932505108) (lf 13356032135)) (node (lf 8486322024707295297670) (lf 954870335466537012) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 55531042086981) (lf 8265105201110486532124) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892581) (lf 1130504671606538262) (lf 1892581) (lf 1892581))) (node (node (lf 139279) (lf 3375457) (lf 127554489745446) (lf 139279)) (node (lf 61026184060943) (lf 1144030866671910996) (lf 61026184060943) (lf 61026184060943)) (node (lf 15772262603) (lf 7896125293534955274286) (lf 15772262603) (lf 15772262603)) (node (lf 15638241449) (lf 1071947981182058534) (lf 15638241449) (lf 15638241449))) (node (node (lf 86321931657349) (lf 783705504496336912) (lf 828753594659766310) (lf 86321931657349)) (node (lf 65424633258007) (lf 9371765723749927010320) (lf 65424633258007) (lf 65424633258007)) (node (lf 5436416017) (lf 8265105220901695832128) (lf 5436416017) (lf 5436416017)) (node (lf 13724904574675183108148) (lf 1044949473161969744) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1279072875734867980) (lf 878294296783290396) (lf 1153049061109858372) (lf 1279072875734867980)) (node (lf 1564827) (lf 7379562404179991855128) (lf 1564827) (lf 1564827)) (node (lf 1843413) (lf 1130533258238197772) (lf 1843413) (lf 1843413)) (node (lf 141304358887647) (lf 7674674271766769500168) (lf 141304358887647) (lf 141304358887647)))))) (node (node (node (node (node (lf 155659) (lf 9408965512754617893054) (lf 8707745983091911983112) (lf 155659)) (node (lf 990878240020267148) (lf 878300893853155356) (lf 8781587036667273412678) (lf 990878240020267148)) (node (lf 1400987) (lf 9371810764144247308312) (lf 1400987) (lf 1400987)) (node (lf 1843401) (lf 1130538755796418572) (lf 1843401) (lf 1843401))) (node (node (lf 40134926016521) (lf 3359023) (lf 127553281785876) (lf 40134926016521)) (node (lf 57727112241189) (lf 1008905279020490804) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111747322053) (lf 7379481348182792060968) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925351) (lf 936833944711200790) (lf 1925351) (lf 1925351))) (node (node (lf 122887) (lf 3514795) (lf 12348489776) (lf 122887)) (node (lf 91277957943850287122169870) (lf 1144031966183538774) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 42336231399437) (lf 9371900848231422787630) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040960235) (lf 140748629696550) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516339626117) (lf 819734301515366416) (lf 8560118003799113007142) (lf 99516339626117)) (node (lf 93696104730988573316399126) (lf 8265006115321614434320) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709085524113) (lf 9371864833728054919240) (lf 123709085524113) (lf 123709085524113)) (node (lf 16443416757) (lf 1098992668690514000) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1597587) (lf 3449251) (lf 1153051256106614792) (lf 1597587)) (node (lf 1400995) (lf 963877533110681628) (lf 8781713156148537688168) (lf 1400995)) (node (lf 1548445) (lf 7527028272577902870556) (lf 1548445) (lf 1548445)) (node (lf 1826971) (lf 882790748645785614) (lf 1826971) (lf 1826971))) (node (node (lf 92919001391241) (lf 3350935) (lf 114359276273686) (lf 92919001391241)) (node (lf 57728185999369) (lf 1144014369366499382) (lf 57728185999369) (lf 57728185999369)) (node (lf 963880284776317062) (lf 7527136365566029725736) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315693637) (lf 12349300792) (lf 7315693637) (lf 7315693637))) (node (node (lf 44533509398543) (lf 3178869) (lf 108864805060676) (lf 44533509398543)) (node (lf 3288719377) (lf 6198808649475800924176) (lf 3288719377) (lf 3288719377)) (node (lf 130305886871693) (lf 7822320306140008218676) (lf 130305886871693) (lf 130305886871693)) (node (lf 1040495) (lf 135250333057072) (lf 1040495) (lf 1040495))) (node (node (lf 3691175943) (lf 1008885487810928656) (lf 140750776483888) (lf 3691175943)) (node (lf 35737953558569) (lf 6198808653873847435288) (lf 35737953558569) (lf 35737953558569)) (node (lf 1744981) (lf 1130480481410842632) (lf 1744981) (lf 1744981)) (node (lf 17114783959) (lf 1108016360619688046) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 13221568645) (lf 3162391) (lf 1153003977508569102) (lf 13221568645)) (node (lf 8412526037914533249156) (lf 918841537642201128) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325175) (lf 8264952078723155656732) (lf 17114325175) (lf 17114325175)) (node (lf 6241755165) (lf 16845537300) (lf 6241755165) (lf 6241755165))) (node (node (lf 13624270987) (lf 3293511) (lf 7305793441184017317910) (lf 13624270987)) (node (lf 1044936279962452104) (lf 1144019866924638272) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12101424440460528091144) (lf 9371909852132142661672) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1892455) (lf 16846340214) (lf 1892455) (lf 1892455))) (node (node (lf 114358941237384) (lf 3416479) (lf 130855843250256) (lf 114358941237384)) (node (lf 64325255864371) (lf 7822176171160722800656) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436399631) (lf 7822284278442500816950) (lf 5436399631) (lf 5436399631)) (node (lf 7449944145) (lf 891820488761327684) (lf 7449944145) (lf 7449944145))) (node (node (lf 1253401) (lf 819744752580083736) (lf 1153029269094957112) (lf 1253401)) (node (lf 101717107875993) (lf 7527028270378879615000) (lf 101717107875993) (lf 101717107875993)) (node (lf 1761367) (lf 1130517864806744072) (lf 1761367) (lf 1761367)) (node (lf 16577798329) (lf 91268592222216) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 4764917767) (lf 3522847) (lf 1071934784022118414) (lf 4764917767)) (node (lf 100616656707719) (lf 819754099167117364) (lf 100616656707719) (lf 100616656707719)) (node (lf 1597507) (lf 7822320292945868685340) (lf 1597507) (lf 1597507)) (node (lf 193520556802128) (lf 1130537656821645332) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 10537279629) (lf 3359063) (lf 107763145932836) (lf 10537279629)) (node (lf 129754989936804) (lf 963882483530252364) (lf 129754989936804) (lf 129754989936804)) (node (lf 13490495625) (lf 7379562416274619760686) (lf 13490495625) (lf 13490495625)) (node (lf 16040911015) (lf 828753601303609382) (lf 16040911015) (lf 16040911015))) (node (node (lf 46731190542357) (lf 123158389325859) (lf 17181868148) (lf 46731190542357)) (node (lf 6936804533563976614036) (lf 7527082309176361648144) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 663625) (lf 7822320312737077985344) (lf 663625) (lf 663625)) (node (lf 16577896691) (lf 1130517868967493702) (lf 16577896691) (lf 16577896691))) (node (node (lf 12416393365) (lf 954846689523949592) (lf 8781541999571487998020) (lf 12416393365)) (node (lf 499755) (lf 7527082313574408159256) (lf 499755) (lf 499755)) (node (lf 9076798001593970114710) (lf 1130494775330652172) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 208914994790492) (lf 747672308155727880) (lf 208914994790492) (lf 208914994790492))))) (node (node (node (node (lf 1138821) (lf 17248821441) (lf 8560181037701221892104) (lf 1138821)) (node (lf 157234323701774) (lf 864776894858919964) (lf 8781695123058330501190) (lf 157234323701774)) (node (lf 1548349) (lf 9371846792941266337816) (lf 1548349) (lf 1548349)) (node (lf 1008923978503880856) (lf 1130484879860072462) (lf 1008923978503880856) (lf 1008923978503880856))) (node (node (lf 79791760605864921497911300) (lf 3391797) (lf 135249863294996) (lf 79791760605864921497911300)) (node (lf 31338833174537) (lf 1144021519816441908) (lf 31338833174537) (lf 31338833174537)) (node (lf 8412634141899923931268) (lf 9371729708147047514152) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990891) (lf 1071941933532561430) (lf 1990891) (lf 1990891))) (node (node (lf 783705509597364358) (lf 3260771) (lf 15570108464) (lf 783705509597364358)) (node (lf 131403384938639) (lf 5756068777307456864272) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162573) (lf 7084369478396991160372) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943787) (lf 107762541953072) (lf 16040943787) (lf 16040943787))) (node (node (lf 7822122132367603810436) (lf 900799095143424016) (lf 8781587019075087368230) (lf 7822122132367603810436)) (node (lf 135802102669479) (lf 8265042144118633463824) (lf 135802102669479) (lf 135802102669479)) (node (lf 123159329734800) (lf 9371909869724328706120) (lf 123159329734800) (lf 123159329734800)) (node (lf 69826975260727) (lf 140754334384208) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 1409359877) (lf 3383707) (lf 9395634188) (lf 1409359877)) (node (lf 10773348921001831055364) (lf 1144003926019784732) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 532543) (lf 6641611578635998052380) (lf 532543) (lf 532543)) (node (lf 2056395) (lf 936833944174329870) (lf 2056395) (lf 2056395))) (node (node (lf 6198790635083801870468) (lf 3473729) (lf 134150485868566) (lf 6198790635083801870468)) (node (lf 101716168335497) (lf 918841539252813888) (lf 101716168335497) (lf 101716168335497)) (node (lf 1646665) (lf 9371810772940340330536) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 13288824902) (lf 6778560549) (lf 6778560549))) (node (node (lf 44533509398537) (lf 3342709) (lf 134153572876356) (lf 44533509398537)) (node (lf 4362477585) (lf 7084252365015470014480) (lf 4362477585) (lf 4362477585)) (node (lf 130306960662733) (lf 7822338320538517733428) (lf 130306960662733) (lf 130306960662733)) (node (lf 8523735087) (lf 1130511270958104632) (lf 8523735087) (lf 8523735087))) (node (node (lf 100615582834835) (lf 1144003925214478352) (lf 1098992666072973360) (lf 100615582834835)) (node (lf 35737953542169) (lf 7084252369413516525592) (lf 35737953542169) (lf 35737953542169)) (node (lf 64327135043605) (lf 16845438984) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577650871) (lf 1130538762775740532) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 11074183301) (lf 3424537) (lf 101164599672846) (lf 11074183301)) (node (lf 56628003282983) (lf 1008898681950724136) (lf 56628003282983) (lf 56628003282983)) (node (lf 11806208975238779568176) (lf 7527091322972686172188) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15101304989) (lf 85222083657748) (lf 15101304989) (lf 15101304989))) (node (node (lf 15944059559941) (lf 3391821) (lf 7674737329858134196246) (lf 15944059559941)) (node (lf 10994736874783047434250) (lf 954873077803057219) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 128106595147973) (lf 7379508373079091216430) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274535) (lf 1130494776941264932) (lf 7047274535) (lf 7047274535))) (node (node (lf 5570224147) (lf 3539325) (lf 129757942218856) (lf 5570224147)) (node (lf 64325255864341) (lf 6641611572038928285712) (lf 64325255864341) (lf 64325255864341)) (node (lf 7449698319) (lf 7527172402059630149686) (lf 7449698319) (lf 7449698319)) (node (lf 7315726385) (lf 1044942876092203076) (lf 7315726385) (lf 7315726385))) (node (node (lf 31337759285257) (lf 864780748853870616) (lf 1153030368606601272) (lf 31337759285257)) (node (lf 106115288703129) (lf 6641611576436974796824) (lf 106115288703129) (lf 106115288703129)) (node (lf 1540295949585891398) (lf 1130537656016338952) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 17248985273) (lf 108860778528776) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 11208302727) (lf 3260709) (lf 7674737325460087685134) (lf 11208302727)) (node (lf 127005875364007) (lf 878307492533633076) (lf 127005875364007) (lf 127005875364007)) (node (lf 680003) (lf 7822338307344378200092) (lf 680003) (lf 680003)) (node (lf 15101305041) (lf 16845553686) (lf 15101305041) (lf 15101305041))) (node (node (lf 112710479093893) (lf 3359067) (lf 135250937036836) (lf 112710479093893)) (node (lf 129754989887628) (lf 963886874261880899) (lf 129754989887628) (lf 129754989887628)) (node (lf 128107132035209) (lf 8265006131814288850990) (lf 128107132035209) (lf 128107132035209)) (node (lf 9076870068535266164902) (lf 891803996086911014) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 46732801187861) (lf 878285499884830736) (lf 8560036937906308562980) (lf 46732801187861)) (node (lf 9002857884217955877012) (lf 9371756716550672252944) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 663569) (lf 7822338327135587500096) (lf 663569) (lf 663569)) (node (lf 9224480056519836713138) (lf 1071965573368102982) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269907) (lf 1008889885857701912) (lf 8707800059272789360708) (lf 1269907)) (node (lf 1564861) (lf 7084369463003828371480) (lf 1564861) (lf 1564861)) (node (lf 14430150809) (lf 882790748511567884) (lf 14430150809) (lf 14430150809)) (node (lf 1711431637323710524) (lf 891787497708060680) (lf 1711431637323710524) (lf 1711431637323710524))))) (node (node (node (node (lf 1138823) (lf 3195139) (lf 8560226073697495678984) (lf 1138823)) (node (lf 157234323701774) (lf 918823944650850332) (lf 1153051260267364422) (lf 157234323701774)) (node (lf 4094074909) (lf 9371864807339775852568) (lf 4094074909) (lf 4094074909)) (node (lf 1827037) (lf 16845488142) (lf 1827037) (lf 1827037))) (node (node (lf 84122371432583) (lf 3424567) (lf 1153035863748902932) (lf 84122371432583)) (node (lf 26940786647049) (lf 900827140072210486) (lf 26940786647049) (lf 26940786647049)) (node (lf 5839069255) (lf 7527082322370501181480) (lf 5839069255) (lf 5839069255)) (node (lf 1990819) (lf 1107970730551590934) (lf 1990819) (lf 1990819))) (node (node (lf 95667176464518) (lf 3211625) (lf 107764488110136) (lf 95667176464518)) (node (lf 1071961176664260750) (lf 6715299469142098378768) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 100344237589254090412032012) (lf 8264961099116549947444) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 893029) (lf 114359611818032) (lf 893029) (lf 893029))) (node (node (lf 7822230220957885309060) (lf 918813493921341456) (lf 1044936275599491120) (lf 7822230220957885309060)) (node (lf 9076653869361651925142) (lf 8265060158517142978576) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5839167571) (lf 9371900864724097204300) (lf 5839167571) (lf 5839167571)) (node (lf 13798732086116386390102) (lf 1130537662458789992) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 2483134469) (lf 3178765) (lf 127552744914956) (lf 2483134469)) (node (lf 11342749829) (lf 810740302842593320) (lf 11342749829) (lf 11342749829)) (node (lf 8523341879) (lf 7527055294175667142684) (lf 8523341879) (lf 8523341879)) (node (lf 6510321749) (lf 1130533258372415502) (lf 6510321749) (lf 6510321749))) (node (node (lf 7379454317793767399558) (lf 3178821) (lf 8781397859094644441110) (lf 7379454317793767399558)) (node (lf 128105521160357) (lf 954870336271843392) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729796874311) (lf 8265042157312772997160) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241445) (lf 15570526312) (lf 15638241445) (lf 15638241445))) (node (node (lf 10035389090457605734408) (lf 3277175) (lf 127556637229126) (lf 10035389090457605734408)) (node (lf 12148170899) (lf 7895909104260166680592) (lf 12148170899) (lf 12148170899)) (node (lf 130305886822541) (lf 7896161325630509187124) (lf 130305886822541) (lf 130305886822541)) (node (lf 1144045712696983726) (lf 1130517868027969592) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 118209782145171) (lf 702645109250031640) (lf 140753058463792) (lf 118209782145171)) (node (lf 11511025036863824265240) (lf 7895909108658213191704) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14295916741) (lf 137997836484616) (lf 14295916741) (lf 14295916741)) (node (lf 9372058511608756486326) (lf 1152999579059339272) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1006706695) (lf 3473693) (lf 127552879132686) (lf 1006706695)) (node (lf 88858040197222780681601030) (lf 864786790262095907) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1441187619047669808) (lf 9371765730346996776988) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1008927826794610844) (lf 1130512368053829652) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 86321394720907) (lf 3359055) (lf 8707800033984021921814) (lf 86321394720907)) (node (lf 11745452171) (lf 963880284506996808) (lf 11745452171) (lf 11745452171)) (node (lf 114912455614601) (lf 8264952088618760306734) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986798631) (lf 882795697320525860) (lf 7986798631) (lf 7986798631))) (node (node (lf 12013723795) (lf 3441023) (lf 17181769832) (lf 12013723795)) (node (lf 101716973740197) (lf 7527055287578597376016) (lf 101716973740197) (lf 101716973740197)) (node (lf 1504262754050588686) (lf 7896125297933001785398) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 13577299093589848621104) (lf 1130534361507938372) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 1261038683667218440) (lf 900809545872900120) (lf 1153035866164822072) (lf 1261038683667218440)) (node (lf 12416622745) (lf 7527055291976643887128) (lf 12416622745) (lf 12416622745)) (node (lf 14430134471) (lf 1130481581190922252) (lf 14430134471) (lf 14430134471)) (node (lf 2105577) (lf 134149546344456) (lf 2105577) (lf 2105577)))) (node (node (node (lf 13355835527) (lf 3211559) (lf 1153051256509267982) (lf 13355835527)) (node (lf 8486322024707362447522) (lf 918833285130903604) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1728707) (lf 7896161312436369653788) (lf 1728707) (lf 1728707)) (node (lf 942183) (lf 85222217875478) (lf 942183) (lf 942183))) (node (node (lf 1171471) (lf 3490139) (lf 107763280150566) (lf 1171471)) (node (lf 34637904994343) (lf 1008922877850550356) (lf 34637904994343) (lf 34637904994343)) (node (lf 630859) (lf 8265042160611307880494) (lf 630859) (lf 630859)) (node (lf 15638257865) (lf 1044926383417786406) (lf 15638257865) (lf 15638257865))) (node (node (lf 117108257235091) (lf 878294295977984016) (lf 8560118002699601379364) (lf 117108257235091)) (node (lf 31339772698647) (lf 7822239221555506102288) (lf 31339772698647) (lf 31339772698647)) (node (lf 53331750395921) (lf 7896161332227578953792) (lf 53331750395921) (lf 53331750395921)) (node (lf 7852564565) (lf 1130538759688732742) (lf 7852564565) (lf 7852564565))) (node (node (lf 51129237020685) (lf 1143997876692082712) (lf 8707908145663846449220) (lf 51129237020685)) (node (lf 2056381) (lf 7896026202248525037592) (lf 2056381) (lf 2056381)) (node (lf 14430052505) (lf 936833944040112140) (lf 14430052505) (lf 14430052505)) (node (lf 210015244632126) (lf 140746615554056) (lf 210015244632126) (lf 210015244632126))))) (node (node (node (node (lf 1204363) (lf 3318163) (lf 8707908112678497615880) (lf 1204363)) (node (lf 352291) (lf 954848888547205148) (lf 9003056057440805912656) (lf 352291)) (node (lf 1581245) (lf 9371954879332323426328) (lf 1581245) (lf 1581245)) (node (lf 1810587) (lf 85221681004558) (lf 1810587) (lf 1810587))) (node (node (lf 110512261111943) (lf 3359035) (lf 10066722838) (lf 110512261111943)) (node (lf 57727112224777) (lf 963877534855512118) (lf 57727112224777) (lf 57727112224777)) (node (lf 56630687883271) (lf 7527091329569755938856) (lf 56630687883271) (lf 56630687883271)) (node (lf 7852597349) (lf 11141341222) (lf 7852597349) (lf 7852597349))) (node (node (lf 26939175854093) (lf 3375473) (lf 129754720993336) (lf 26939175854093)) (node (lf 26941189333009) (lf 7822104113566684741648) (lf 26941189333009) (lf 26941189333009)) (node (lf 114912724082885) (lf 7896071253637961613364) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307833233612) (lf 138004547862576) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 47832447000599) (lf 954870333050617872) (lf 1071964470836232240) (lf 47832447000599)) (node (lf 1515577) (lf 9371900831738748370960) (lf 1515577) (lf 1515577)) (node (lf 16309215443) (lf 8265105231896812109908) (lf 16309215443) (lf 16309215443)) (node (lf 17114783987) (lf 1130534364192292972) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 4630814725) (lf 3408145) (lf 8707908114877520871436) (lf 4630814725)) (node (lf 125905424130181) (lf 900827139132686376) (lf 125905424130181) (lf 125905424130181)) (node (lf 12953575607) (lf 7084360458003596869660) (lf 12953575607) (lf 12953575607)) (node (lf 6241820749) (lf 1130538755930636302) (lf 6241820749) (lf 6241820749))) (node (node (lf 2885804043) (lf 3293509) (lf 7231952421693516349462) (lf 2885804043)) (node (lf 1044936279962468516) (lf 1008911876090232867) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 44535120437257) (lf 8265060171711282511912) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547845) (lf 15973179502) (lf 16443547845) (lf 16443547845))) (node (node (lf 114908697043081) (lf 3187075) (lf 135253218738246) (lf 114908697043081)) (node (lf 16308920467) (lf 6715371526736136437776) (lf 16308920467) (lf 16308920467)) (node (lf 8707854109071898132620) (lf 9371909858729212428340) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1144045712696983726) (lf 1071957876786708536) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 963870386017198226) (lf 878297595049787416) (lf 140753998102576) (lf 963870386017198226)) (node (lf 12416639157) (lf 6641584554839210524696) (lf 12416639157) (lf 12416639157)) (node (lf 14295802005) (lf 1130511267736879112) (lf 14295802005) (lf 14295802005)) (node (lf 17249001705) (lf 7231799291609604079624) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 1543626759) (lf 3408159) (lf 738668407435853838) (lf 1543626759)) (node (lf 88859811120685952352403462) (lf 954870335063883822) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1153027620231151800) (lf 7896071240443822080028) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1843297) (lf 1130531059751780372) (lf 1843297) (lf 1843297))) (node (node (lf 112710479093899) (lf 3342675) (lf 1153049058022850582) (lf 112710479093899)) (node (lf 12684927117) (lf 1144024269602144328) (lf 12684927117) (lf 12684927117)) (node (lf 14027399365) (lf 7527091332868290822190) (lf 14027399365) (lf 14027399365)) (node (lf 15638257863) (lf 1130537657895387172) (lf 15638257863) (lf 15638257863))) (node (node (lf 15944596496403) (lf 107212852977692) (lf 17181802604) (lf 15944596496403)) (node (lf 101716973625493) (lf 9371729694952907980816) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510223437) (lf 8265105215404137693238) (lf 6510223437) (lf 6510223437)) (node (lf 7986913395) (lf 1130538759554515012) (lf 7986913395) (lf 7986913395))) (node (node (lf 10268893321) (lf 918823944382414872) (lf 8781713129760258621496) (lf 10268893321)) (node (lf 12416524441) (lf 9371729699350954491928) (lf 12416524441) (lf 12416524441)) (node (lf 16577650887) (lf 1130485979237498892) (lf 16577650887) (lf 16577650887)) (node (lf 1153056760913526968) (lf 738665108900970504) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 7305658333200028598407) (lf 3326247) (lf 101165002326036) (lf 7305658333200028598407)) (node (lf 1384489) (lf 963869287243235380) (lf 1384489) (lf 1384489)) (node (lf 46734412128261) (lf 9371909845535072895004) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925349) (lf 882790749182656534) (lf 1925349) (lf 1925349))) (node (node (lf 3154255887) (lf 3408225) (lf 129753513033766) (lf 3154255887)) (node (lf 25841409253391) (lf 1008923970718318659) (lf 25841409253391) (lf 25841409253391)) (node (lf 13758980235) (lf 8265060175009817395246) (lf 13758980235) (lf 13758980235)) (node (lf 15638012073) (lf 1130534359494672422) (lf 15638012073) (lf 15638012073))) (node (node (lf 99516339658901) (lf 878297594512916496) (lf 891803990382477350) (lf 99516339658901)) (node (lf 65424633159703) (lf 7379562399781945344016) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510223377) (lf 9371909865326282195008) (lf 6510223377) (lf 6510223377)) (node (lf 16443662549) (lf 1130531063778312272) (lf 16443662549) (lf 16443662549))) (node (node (lf 10478164998020038557708) (lf 783715955829489692) (lf 1153051260133146692) (lf 10478164998020038557708)) (node (lf 2056383) (lf 7527136356769936703512) (lf 2056383) (lf 2056383)) (node (lf 15101239449) (lf 1071941932861472780) (lf 15101239449) (lf 15101239449)) (node (lf 9445881521099734106334) (lf 8560117987306438590472) (lf 9445881521099734106334) (lf 9445881521099734106334)))))) (node (node (node (node (node (lf 286739) (lf 17249067233) (lf 8781532959386884407304) (lf 286739)) (node (lf 990895282651873428) (lf 819744752848519196) (lf 9076734941847163109446) (lf 990895282651873428)) (node (lf 2056363) (lf 7822320290746845429784) (lf 2056363) (lf 2056363)) (node (lf 15101141145) (lf 140747891376140) (lf 15101141145) (lf 15101141145))) (node (node (lf 40134926082057) (lf 3457327) (lf 129752305074196) (lf 40134926082057)) (node (lf 31339370061863) (lf 1008913530995081268) (lf 31339370061863) (lf 31339370061863)) (node (lf 125908377247941) (lf 7527055300772736909352) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990887) (lf 1130517865746268182) (lf 1990887) (lf 1990887))) (node (node (lf 385039) (lf 3539297) (lf 13153894448) (lf 385039)) (node (lf 91277957943850287122137102) (lf 1144037459110920227) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 59928551710733) (lf 8265105211006091182126) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906726091) (lf 140754334040102) (lf 15906726091) (lf 15906726091))) (node (node (lf 117108525670533) (lf 878301992559493136) (lf 1153022670817132582) (lf 117108525670533)) (node (lf 101717107957927) (lf 9371810759746200797200) (lf 101717107957927) (lf 101717107957927)) (node (lf 123159329734856) (lf 8265096218100487585864) (lf 123159329734856) (lf 123159329734856)) (node (lf 1103514964915290292) (lf 1130537660848177232) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 1153052355618258952) (lf 7158066364012550996100)) (node (lf 1466531) (lf 1008895937198424092) (lf 1153051262549065832) (lf 1466531)) (node (lf 1564735) (lf 7822176177757792567324) (lf 1564735) (lf 1564735)) (node (lf 1728715) (lf 1130511268139532302) (lf 1728715) (lf 1728715))) (node (node (lf 110511187435657) (lf 3375425) (lf 127553416003606) (lf 110511187435657)) (node (lf 101716168335525) (lf 1144021519950659638) (lf 101716168335525) (lf 101716168335525)) (node (lf 1035937878814244998) (lf 7822284270745919422504) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315693605) (lf 16845832248) (lf 7315693605) (lf 7315693605))) (node (node (lf 26939175837705) (lf 3195253) (lf 114362363281476) (lf 26939175837705)) (node (lf 35737416572945) (lf 6420169578360718196752) (lf 35737416572945) (lf 35737416572945)) (node (lf 121510062301381) (lf 7896107282434980642868) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523735087) (lf 138005219033136) (lf 8523735087) (lf 8523735087))) (node (node (lf 5838659591) (lf 1008895936393117712) (lf 1044949469739221040) (lf 5838659591)) (node (lf 35737953558553) (lf 6420169582758764707864) (lf 35737953558553) (lf 35737953558553)) (node (lf 64327135158341) (lf 1130481580922486792) (lf 64327135158341) (lf 64327135158341)) (node (lf 17114783927) (lf 1130538762373087342) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 10000375941) (lf 3277079) (lf 90169483231246) (lf 10000375941)) (node (lf 1368103) (lf 954870334661230632) (lf 1368103) (lf 1368103)) (node (lf 17114325167) (lf 9371756723147742019612) (lf 17114325167) (lf 17114325167)) (node (lf 761885) (lf 738675560972320788) (lf 761885) (lf 761885))) (node (node (lf 7453250302387237781643) (lf 3375433) (lf 7674728322658879438870) (lf 7453250302387237781643)) (node (lf 1400875) (lf 1144021520621748288) (lf 1400875) (lf 1400875)) (node (lf 12101532530700077023240) (lf 9371954888128416448552) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7449944167) (lf 2097307) (lf 7449944167) (lf 7449944167))) (node (node (lf 114358941221000) (lf 3441021) (lf 134154378182736) (lf 114358941221000)) (node (lf 64324987412501) (lf 7895963147455695224848) (lf 64324987412501) (lf 64324987412501)) (node (lf 7449747471) (lf 7896071254737473241142) (lf 7449747471) (lf 7449747471)) (node (lf 7449944113) (lf 1130512371275055172) (lf 7449944113) (lf 7449944113))) (node (node (lf 13745439023113) (lf 819738699561877528) (lf 7674737348549831868472) (lf 13745439023113)) (node (lf 12416639145) (lf 7895963151853741735960) (lf 12416639145) (lf 12416639145)) (node (lf 47834326425623) (lf 1130531058946473992) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023609) (lf 9127198728) (lf 2023609) (lf 2023609)))) (node (node (node (lf 4765048839) (lf 3178789) (lf 1107963581577953294) (lf 4765048839)) (node (lf 127005875314855) (lf 864790088797028387) (lf 127005875314855) (lf 127005875314855)) (node (lf 565315) (lf 7896107269240841109532) (lf 565315) (lf 565315)) (node (lf 23623114832) (lf 1130538756333289492) (lf 23623114832) (lf 23623114832))) (node (node (lf 112710479126669) (lf 3408215) (lf 108862657576996) (lf 112710479126669)) (node (lf 129753781928076) (lf 1008918477656555596) (lf 129753781928076) (lf 129753781928076)) (node (lf 128106595131529) (lf 7527136368864564609070) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781959) (lf 1130504672680280102) (lf 16577781959) (lf 16577781959))) (node (node (lf 46732801155093) (lf 684626310546522128) (lf 17181884534) (lf 46732801155093)) (node (lf 9002857885867424759972) (lf 7822230214356251344912) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5436416017) (lf 7896107289032050409536) (lf 5436416017) (lf 5436416017)) (node (lf 16443662547) (lf 1044943975603830854) (lf 16443662547) (lf 16443662547))) (node (node (lf 12416393353) (lf 954870333587488792) (lf 9076689904751377694788) (lf 12416393353)) (node (lf 516139) (lf 7896017195049270280216) (lf 516139) (lf 516139)) (node (lf 15101255893) (lf 85221546786828) (lf 15101255893) (lf 15101255893)) (node (lf 208914994790460) (lf 6789149491433807593480) (lf 208914994790460) (lf 208914994790460))))) (node (node (node (node (lf 1204357) (lf 141304291655872) (lf 8707754990291166740488) (lf 1204357)) (node (lf 19193315342) (lf 878307490923020316) (lf 9003056051943247773766) (lf 19193315342)) (node (lf 4362575925) (lf 7822338305145354944536) (lf 4362575925) (lf 4362575925)) (node (lf 761931) (lf 698140415144149006) (lf 761931) (lf 761931))) (node (node (lf 79791760605869319544422404) (lf 3424565) (lf 17181081620) (lf 79791760605869319544422404)) (node (lf 57728185999399) (lf 864791194952532022) (lf 57728185999399) (lf 57728185999399)) (node (lf 8412670170696942895236) (lf 6715425583125804515368) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925315) (lf 1130534358420930582) (lf 1925315) (lf 1925315))) (node (node (lf 79174434898054) (lf 3309923) (lf 15972810800) (lf 79174434898054)) (node (lf 855780147877691534) (lf 6198790635077291409424) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51132458639373) (lf 7379517383576880857140) (lf 51132458639373) (lf 51132458639373)) (node (lf 9224444023324234301610) (lf 138001863180336) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7822230220957885309074) (lf 900809545336029200) (lf 8707908129171172032550) (lf 7822230220957885309074)) (node (lf 100617327796375) (lf 9371846788543219826704) (lf 100617327796375) (lf 100617327796375)) (node (lf 123159329702032) (lf 9371954905720602493000) (lf 123159329702032) (lf 123159329702032)) (node (lf 69826975162423) (lf 1130533264412213352) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 2483101701) (lf 3178761) (lf 107761535320076) (lf 2483101701)) (node (lf 88255274414891845003001860) (lf 1144000075715338268) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523358271) (lf 6715398554930970476572) (lf 8523358271) (lf 8523358271)) (node (lf 1663131) (lf 1130517865209397262) (lf 1663131) (lf 1663131))) (node (node (lf 7379382255801213173892) (lf 3506497) (lf 135249997512726) (lf 7379382255801213173892)) (node (lf 128105521160359) (lf 954868679756480547) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535120453701) (lf 7527172394363048755240) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906709733) (lf 16845946950) (lf 15906709733) (lf 15906709733))) (node (node (lf 82209907429028706310520840) (lf 3162487) (lf 135253084520516) (lf 82209907429028706310520840)) (node (lf 1466419) (lf 7379400270195359711248) (lf 1466419) (lf 1466419)) (node (lf 121510062301325) (lf 7896125296833490157620) (lf 121510062301325) (lf 121510062301325)) (node (lf 140203773485231) (lf 891813891691561016) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 118207768879251) (lf 1143993478645571600) (lf 1107999865461932080) (lf 118207768879251)) (node (lf 31339638497305) (lf 7379400274593406222360) (lf 31339638497305) (lf 31339638497305)) (node (lf 12544308438262509879364) (lf 738675560167014408) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 140204310421687) (lf 76974940848136) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 13221666949) (lf 3375389) (lf 107761669537806) (lf 13221666949)) (node (lf 30239724199943) (lf 1008913530189774888) (lf 30239724199943) (lf 30239724199943)) (node (lf 11806208975238779568176) (lf 7822239228152575868956) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 14832804045) (lf 1130504671472320532) (lf 14832804045) (lf 14832804045))) (node (node (lf 42333143965709) (lf 3440973) (lf 8560181045397803286550) (lf 42333143965709)) (node (lf 1433771) (lf 954873085252239432) (lf 1433771) (lf 1433771)) (node (lf 110514274869385) (lf 7527082325669036064814) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986864231) (lf 90170355744804) (lf 7986864231) (lf 7986864231))) (node (node (lf 10134659219) (lf 3359103) (lf 130857453863016) (lf 10134659219)) (node (lf 64324987297813) (lf 6715398548333900709904) (lf 64324987297813) (lf 64324987297813)) (node (lf 7449665551) (lf 7896107283534492270646) (lf 7449665551) (lf 7449665551)) (node (lf 7315529777) (lf 1130531062973005892) (lf 7315529777) (lf 7315529777))) (node (node (lf 10330428896601853558792) (lf 864774695835664408) (lf 8560226100085774745656) (lf 10330428896601853558792)) (node (lf 12953526453) (lf 6715398552731947221016) (lf 12953526453) (lf 12953526453)) (node (lf 1540278906820018198) (lf 1130538755527983112) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 2007273) (lf 114358336749576) (lf 2007273) (lf 2007273)))) (node (node (node (lf 13355786375) (lf 3309861) (lf 1153035863346249742) (lf 13355786375)) (node (lf 127005338427527) (lf 900818892459933748) (lf 127005338427527) (lf 127005338427527)) (node (lf 1614019) (lf 7896125283639350624284) (lf 1614019) (lf 1614019)) (node (lf 17248821469) (lf 738675561106538518) (lf 17248821469) (lf 17248821469))) (node (node (lf 13758472325) (lf 3391835) (lf 17181212708) (lf 13758472325)) (node (lf 1433647) (lf 963886881576763476) (lf 1433647) (lf 1433647)) (node (lf 15638012041) (lf 9371810776238875213870) (lf 15638012041) (lf 15638012041)) (node (lf 1908841) (lf 1130512369261789222) (lf 1908841) (lf 1908841))) (node (node (lf 83418980840614172431630340) (lf 734172510832263184) (lf 828752495148138532) (lf 83418980840614172431630340)) (node (lf 9002857885867424645268) (lf 7084369458605781860368) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53331750395977) (lf 7896125303430559924288) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007157) (lf 1130534361642156102) (lf 2007157) (lf 2007157))) (node (node (lf 1269899) (lf 1008913529116033048) (lf 8781587035567761784900) (lf 1269899)) (node (lf 1548467) (lf 7379517368183718068248) (lf 1548467) (lf 1548467)) (node (lf 1843415) (lf 1130511268005314572) (lf 1843415) (lf 1843415)) (node (lf 2089087) (lf 936823494652854280) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 8707800026287440527368) (lf 1204359)) (node (lf 1335331) (lf 918820090991370268) (lf 1153052359779008582) (lf 1335331)) (node (lf 499765) (lf 8265096191712208519192) (lf 499765) (lf 499765)) (node (lf 1810643) (lf 738675560569667598) (lf 1810643) (lf 1810643))) (node (node (lf 92918464454791) (lf 3178809) (lf 8707908119275567382548) (lf 92918464454791)) (node (lf 57727649128485) (lf 954863187500105782) (lf 57727649128485) (lf 57727649128485)) (node (lf 6912925767) (lf 8264952085320225423400) (lf 6912925767) (lf 6912925767)) (node (lf 8929278100447367282850) (lf 1130538756467507222) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95667109314694) (lf 3260777) (lf 108863999754296) (lf 95667109314694)) (node (lf 1071961176664227982) (lf 7084234350616960499728) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100344827885064449117683724) (lf 9371765743541136310324) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 893005) (lf 138002668585008) (lf 893005) (lf 893005))) (node (node (lf 1237015) (lf 918813493921603600) (lf 1107986671322202160) (lf 1237015)) (node (lf 9076626847213796245654) (lf 9371864802941729341456) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5704933395) (lf 8265105227498765598796) (lf 5704933395) (lf 5704933395)) (node (lf 13798732086116386258998) (lf 1108013062084804712) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 4630618117) (lf 3195149) (lf 129751768203276) (lf 4630618117)) (node (lf 15369314469) (lf 810740296400142376) (lf 15369314469) (lf 15369314469)) (node (lf 516143) (lf 7895990175650529263644) (lf 516143) (lf 516143)) (node (lf 6510321741) (lf 1071941932995690510) (lf 6510321741) (lf 6510321741))) (node (node (lf 7379454317793767399556) (lf 3195205) (lf 828744798566744086) (lf 7379454317793767399556)) (node (lf 128104447385737) (lf 963875879145439267) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535120453641) (lf 9371846801737359360040) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443613413) (lf 16846225512) (lf 16443613413) (lf 16443613413))) (node (node (lf 79724190736521) (lf 3309943) (lf 129755660517446) (lf 79724190736521)) (node (lf 16308936883) (lf 8264843985735028801552) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898132676) (lf 8265096207105371308084) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131407344877742) (lf 1044936279022436408) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118209782145159) (lf 878287699444989976) (lf 1071986461069115440) (lf 118209782145159)) (node (lf 106115288719541) (lf 8264843990133075312664) (lf 106115288719541) (lf 106115288719541)) (node (lf 14295916693) (lf 828747552714588168) (lf 14295916693) (lf 14295916693)) (node (lf 17249001717) (lf 81372987424776) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 1543577607) (lf 3490077) (lf 130851414065166) (lf 1543577607)) (node (lf 88859811120685952419553314) (lf 864786796906020910) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1441187618913452080) (lf 7379562406379015110684) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15101321431) (lf 936833944576983060) (lf 15101321431) (lf 15101321431))) (node (node (lf 9731940491) (lf 3408207) (lf 1153035863883120662) (lf 9731940491)) (node (lf 15772016811) (lf 1008916274136809507) (lf 15772016811) (lf 15772016811)) (node (lf 15638012103) (lf 9371756733043346669614) (lf 15638012103) (lf 15638012103)) (node (lf 6912794663) (lf 891802896575283236) (lf 6912794663) (lf 6912794663))) (node (node (lf 14161207443) (lf 3473791) (lf 130857722298476) (lf 14161207443)) (node (lf 99517816152213) (lf 7822203192758487072784) (lf 99517816152213) (lf 99517816152213)) (node (lf 1504262754050555918) (lf 8265060179407863906358) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 1657385143260282928) (lf 1098986071620747332) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 84122774184073) (lf 900803493190197272) (lf 8707908139066776682552) (lf 84122774184073)) (node (lf 106115288604825) (lf 7822203197156533583896) (lf 106115288604825) (lf 106115288604825)) (node (lf 14430134423) (lf 698139315498287116) (lf 14430134423) (lf 14430134423)) (node (lf 17248886969) (lf 135249057988616) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 11208417415) (lf 3227943) (lf 1153052356020912142) (lf 11208417415)) (node (lf 8486285992611741450374) (lf 918841538447507508) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1613893) (lf 8265096193911231774748) (lf 1613893) (lf 1613893)) (node (lf 843843) (lf 137998776008726) (lf 843843) (lf 843843))) (node (node (lf 1140973575) (lf 3539291) (lf 108862791794726) (lf 1140973575)) (node (lf 26941189316623) (lf 1144030864524427348) (lf 26941189316623) (lf 26941189316623)) (node (lf 876619) (lf 9371846805035894243374) (lf 876619) (lf 876619)) (node (lf 15638257833) (lf 1130531060959739942) (lf 15638257833) (lf 15638257833))) (node (node (lf 99516339626131) (lf 783705503086960656) (lf 8560181053094384680996) (lf 99516339626131)) (node (lf 65424767508519) (lf 7896026197850478526480) (lf 65424767508519) (lf 65424767508519)) (node (lf 5436448785) (lf 8265096213702441074752) (lf 5436448785) (lf 5436448785)) (node (lf 7852564533) (lf 140750777180230) (lf 7852564533) (lf 7852564533))) (node (node (lf 1279072873654419468) (lf 1144021517937393688) (lf 8781695121958818873412) (lf 1279072873654419468)) (node (lf 1564851) (lf 8264961083723387158552) (lf 1564851) (lf 1564851)) (node (lf 1761433) (lf 1044920335097200652) (lf 1761433) (lf 1761433)) (node (lf 1720444884563640382) (lf 7231952413996934955016) (lf 1720444884563640382) (lf 1720444884563640382))))) (node (node (node (node (lf 1335435) (lf 3326211) (lf 8781695088973470040072) (lf 1335435)) (node (lf 417827) (lf 954870333855924252) (lf 9076843033735778336848) (lf 417827)) (node (lf 12953559197) (lf 6420223628153316507676) (lf 12953559197) (lf 12953559197)) (node (lf 1827027) (lf 137998239137806) (lf 1827027) (lf 1827027))) (node (node (lf 84122371432581) (lf 3391803) (lf 101165136543766) (lf 84122371432581)) (node (lf 31339370061833) (lf 1008906378532118582) (lf 31339370061833) (lf 31339370061833)) (node (lf 98531217821732469624815622) (lf 7896026211044618059816) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258181) (lf 16845684774) (lf 7047258181) (lf 7047258181))) (node (node (lf 44531361898509) (lf 3408241) (lf 134152767569976) (lf 44531361898509)) (node (lf 3288719401) (lf 7895891089861657165840) (lf 3288719401) (lf 3288719401)) (node (lf 130306155323595) (lf 8265006135112823734324) (lf 130306155323595) (lf 130306155323595)) (node (lf 1957999) (lf 130852286480432) (lf 1957999) (lf 1957999))) (node (node (lf 3691175955) (lf 963849490866135056) (lf 140750642249776) (lf 3691175955)) (node (lf 35737953558581) (lf 8265105194513416765456) (lf 35737953558581) (lf 35737953558581)) (node (lf 14430134419) (lf 9371909876321398472788) (lf 14430134419) (lf 14430134419)) (node (lf 16577880279) (lf 1130537662727225452) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 9463472261) (lf 3457297) (lf 81373390077966) (lf 9463472261)) (node (lf 12148056197) (lf 918826688060915747) (lf 12148056197) (lf 12148056197)) (node (lf 12953575599) (lf 7379508363183486566428) (lf 12953575599) (lf 12953575599)) (node (lf 761941) (lf 140754333843470) (lf 761941) (lf 761941))) (node (node (lf 9597722763) (lf 3342661) (lf 7674674279463350894614) (lf 9597722763)) (node (lf 1044928033423917192) (lf 1008911880586788928) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729259970569) (lf 9371864816135868874792) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547813) (lf 16846274670) (lf 16443547813) (lf 16443547813))) (node (node (lf 79724123619464) (lf 3219847) (lf 17181491270) (lf 79724123619464)) (node (lf 8929043885775664726162) (lf 7084306408210998558736) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854107422429315212) (lf 9371954894725486215220) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449976937) (lf 1130534360702631992) (lf 7449976937) (lf 7449976937))) (node (node (lf 7896026202252887867526) (lf 810737553325326360) (lf 7305793459875714990136) (lf 7896026202252887867526)) (node (lf 106115288719529) (lf 6715371531134182948888) (lf 106115288719529) (lf 106115288719529)) (node (lf 16443416725) (lf 891797947497889800) (lf 16443416725) (lf 16443416725)) (node (lf 2105591) (lf 7674521149379438624776) (lf 2105591) (lf 2105591)))) (node (node (node (lf 2617368583) (lf 3440927) (lf 8560027918612425900046) (lf 2617368583)) (node (lf 100617059377319) (lf 1008901984982138926) (lf 100617059377319) (lf 100617059377319)) (node (lf 140750441922748) (lf 8265006121918684200988) (lf 140750441922748) (lf 140750441922748)) (node (lf 193520556802128) (lf 1130533258775068692) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 13758472331) (lf 3375445) (lf 91270471270436) (lf 13758472331)) (node (lf 15906349221) (lf 954875276826345539) (lf 15906349221) (lf 15906349221)) (node (lf 128107132035269) (lf 7896026214343152943150) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 140748495478820) (lf 15638257831) (lf 15638257831))) (node (node (lf 29139004465171) (lf 98966985793588) (lf 135255903092846) (lf 29139004465171)) (node (lf 134702591025317) (lf 6715425569931664982032) (lf 134702591025317) (lf 134702591025317)) (node (lf 663629) (lf 9371909859828724056118) (lf 663629) (lf 663629)) (node (lf 7852679251) (lf 140750642962500) (lf 7852679251) (lf 7852679251))) (node (node (lf 12416393367) (lf 918817891968114712) (lf 7674737355146901635140) (lf 12416393367)) (node (lf 7084382990303170461848) (lf 6715425574329711493144) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 14430036119) (lf 10403020812) (lf 14430036119) (lf 14430036119)) (node (lf 2089211) (lf 6789140484234552836104) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1122313) (lf 3162411) (lf 107762072190996) (lf 1122313)) (node (lf 26940786663461) (lf 963869282075697204) (lf 26940786663461) (lf 26940786663461)) (node (lf 97926681079912863791333380) (lf 9371954881531346681884) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 1130511268676403222) (lf 1990885) (lf 1990885))) (node (node (lf 3154239499) (lf 3440993) (lf 130853024677926) (lf 3154239499)) (node (lf 61026049777679) (lf 1008923977362178134) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772246155) (lf 9371864819434403758126) (lf 15772246155) (lf 15772246155)) (node (lf 1049465172316979368) (lf 1130537658029604902) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 117108525703317) (lf 810737552788455440) (lf 936839987327270950) (lf 117108525703317)) (node (lf 93694038668630720082395158) (lf 7527136352371890192400) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709085556937) (lf 9371954901322555981888) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443662517) (lf 1130533262801600592) (lf 16443662517) (lf 16443662517))) (node (node (lf 121506572181645) (lf 783712101566103580) (lf 1153052359644790852) (lf 121506572181645)) (node (lf 1466539) (lf 7822284261949826400280) (lf 1466539) (lf 1466539)) (node (lf 1745097) (lf 1130534357749841932) (lf 1745097) (lf 1745097)) (node (lf 9445881521099734106302) (lf 9002839845076273135624) (lf 9445881521099734106302) (lf 9445881521099734106302)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 17249067201) (lf 1153029265873731592) (lf 77978150488493595035746308)) (node (lf 990895282651873420) (lf 878301993364799516) (lf 1153035867104346182) (lf 990895282651873420)) (node (lf 2056347) (lf 7896107267041817853976) (lf 2056347) (lf 2056347)) (node (lf 1843353) (lf 140754333827084) (lf 1843353) (lf 1843353))) (node (node (lf 79790579942186610048679940) (lf 3506479) (lf 130851816718356) (lf 79790579942186610048679940)) (node (lf 26940786663433) (lf 1144013269854748707) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670172896167502018) (lf 7895990182247599030312) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892547) (lf 1044920335768289302) (lf 1892547) (lf 1892547))) (node (node (lf 96216999387275) (lf 3162467) (lf 13288128560) (lf 96216999387275)) (node (lf 131403384971431) (lf 1144037459110920259) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928820162629) (lf 9371909855430677545006) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726059) (lf 101165472088112) (lf 15906726059) (lf 15906726059))) (node (node (lf 117110136348821) (lf 864780748316999696) (lf 1153029267886997542) (lf 117110136348821)) (node (lf 105015777091751) (lf 7527172381168909221904) (lf 105015777091751) (lf 105015777091751)) (node (lf 1008921229187940496) (lf 9371900862525073948744) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023543) (lf 1107999867945271376) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1089541) (lf 3514795) (lf 78074720927756) (lf 1089541)) (node (lf 1351717) (lf 1008892084880957468) (lf 1153052362060709992) (lf 1351717)) (node (lf 4362592311) (lf 8264898035527627112476) (lf 4362592311) (lf 4362592311)) (node (lf 2056403) (lf 891797947900542990) (lf 2056403) (lf 2056403))) (node (node (lf 110512261177481) (lf 3408193) (lf 129752439291926) (lf 110512261177481)) (node (lf 92919941079177) (lf 900827140743299136) (lf 92919941079177) (lf 92919941079177)) (node (lf 8486466154191170060422) (lf 7896071247040891846696) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564549) (lf 13154607172) (lf 7852564549) (lf 7852564549))) (node (node (lf 44531361882121) (lf 3277173) (lf 127556503011396) (lf 44531361882121)) (node (lf 4362477609) (lf 6641530507245635469328) (lf 4362477609) (lf 4362477609)) (node (lf 130306155323589) (lf 8265042163909842763828) (lf 130306155323589) (lf 130306155323589)) (node (lf 909359) (lf 17181138992) (lf 909359) (lf 909359))) (node (node (lf 5838921751) (lf 1008885487811190800) (lf 1062963868517138480) (lf 5838921751)) (node (lf 31339772715033) (lf 6641530511643681980440) (lf 31339772715033) (lf 31339772715033)) (node (lf 46734814781461) (lf 1130485978969063432) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 140753461534830) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 11074117765) (lf 3326231) (lf 91268994875406) (lf 11074117765)) (node (lf 30239724216359) (lf 963877533915988008) (lf 30239724216359) (lf 30239724216359)) (node (lf 1581121) (lf 7084369465202851627036) (lf 1581121) (lf 1581121)) (node (lf 15101305045) (lf 1130493676355878932) (lf 15101305045) (lf 15101305045))) (node (node (lf 1155085) (lf 3457353) (lf 8560172038198548529174) (lf 1155085)) (node (lf 3154468875) (lf 918844288233209928) (lf 3154468875) (lf 3154468875)) (node (lf 114912455614661) (lf 6715425586424339398702) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986815079) (lf 2097403) (lf 7986815079) (lf 7986815079))) (node (node (lf 1204243) (lf 3473789) (lf 135253889826896) (lf 1204243)) (node (lf 31339638464533) (lf 8264898028930557345808) (lf 31339638464533) (lf 31339638464533)) (node (lf 7449698375) (lf 8265006136212335362102) (lf 7449698375) (lf 7449698375)) (node (lf 7449747505) (lf 936856485035114564) (lf 7449747505) (lf 7449747505))) (node (node (lf 31337759301653) (lf 878301993096364056) (lf 8560181064089500958776) (lf 31337759301653)) (node (lf 12416639129) (lf 8264898033328603856920) (lf 12416639129) (lf 12416639129)) (node (lf 65426781003799) (lf 1130533257969762312) (lf 65426781003799) (lf 65426781003799)) (node (lf 17248985321) (lf 101164197019656) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 9597689991) (lf 3195173) (lf 140747018207246) (lf 9597689991)) (node (lf 127004935774343) (lf 864790095440904244) (lf 127004935774343) (lf 127004935774343)) (node (lf 581699) (lf 8265042150715703230492) (lf 581699) (lf 581699)) (node (lf 15101321425) (lf 140754333892628) (lf 15101321425) (lf 15101321425))) (node (node (lf 13758505101) (lf 3424599) (lf 114360215797796) (lf 13758505101)) (node (lf 129754989936780) (lf 1008918473160097859) (lf 129754989936780) (lf 129754989936780)) (node (lf 15638077641) (lf 7822284274044454305838) (lf 15638077641) (lf 15638077641)) (node (lf 16577781927) (lf 882796796832153638) (lf 16577781927) (lf 16577781927))) (node (node (lf 29139004465157) (lf 734170311808974864) (lf 747687701318516772) (lf 29139004465157)) (node (lf 9002857885867424759956) (lf 7896017190651223769104) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 794705) (lf 8265042170506912530496) (lf 794705) (lf 794705)) (node (lf 16443662515) (lf 1130531063107223622) (lf 16443662515) (lf 16443662515))) (node (node (lf 828746454143238280) (lf 963877532842246168) (lf 1153030369411907652) (lf 828746454143238280)) (node (lf 417835) (lf 8264952076524132401176) (lf 417835) (lf 417835)) (node (lf 14430150857) (lf 137998104920076) (lf 14430150857) (lf 14430150857)) (node (lf 208914994659388) (lf 8560036922513145774088) (lf 208914994659388) (lf 208914994659388))))) (node (node (node (node (lf 1335429) (lf 3162371) (lf 8781541966586139164680) (lf 1335429)) (node (lf 19193643030) (lf 900805692213452828) (lf 9076843028238220197958) (lf 19193643030)) (node (lf 4362575901) (lf 7896125281440327368728) (lf 4362575901) (lf 4362575901)) (node (lf 680011) (lf 1130485979371716622) (lf 680011) (lf 680011))) (node (node (lf 79791760605869320014209030) (lf 3359031) (lf 8560181044298291658772) (lf 79791760605869320014209030)) (node (lf 57727112241161) (lf 878307492667850806) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670172895966150788) (lf 7084360464600666636328) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925283) (lf 1098963531296833558) (lf 1925283) (lf 1925283))) (node (node (lf 783705509597364358) (lf 3342691) (lf 16509747248) (lf 783705509597364358)) (node (lf 1071961176664260774) (lf 6420151563962208682000) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 59928551661581) (lf 7527091336166825705524) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 108862053597232) (lf 1941613) (lf 1941613))) (node (node (lf 7822230218758660702340) (lf 900799095143686160) (lf 891813885987192880) (lf 7822230218758660702340)) (node (lf 7010591510958326464662) (lf 7822338300747308433424) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008921229187940496) (lf 7896161338824648720460) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 69826975031351) (lf 1071984265065775208) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 4630585349) (lf 3211529) (lf 108861046964236) (lf 4630585349)) (node (lf 10773348927598900822020) (lf 1144021518205829148) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4228309039) (lf 7084333436405832597532) (lf 4228309039) (lf 4228309039)) (node (lf 9224371956932425629850) (lf 1044920335231418382) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 7379454313395251101828) (lf 3522881) (lf 17181098006) (lf 7379454313395251101828)) (node (lf 128104447402121) (lf 954868685058244672) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259987013) (lf 7822320299542938452008) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443580645) (lf 13959913552) (lf 16443580645) (lf 16443580645))) (node (node (lf 10035389090457605750796) (lf 3211639) (lf 17181474884) (lf 10035389090457605750796)) (node (lf 3691421747) (lf 7526974222785304559632) (lf 3691421747) (lf 3691421747)) (node (lf 130306155323533) (lf 8265060178308352278580) (lf 130306155323533) (lf 130306155323533)) (node (lf 140203773452463) (lf 1130512370469748792) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 100615582834823) (lf 1144021517400522768) (lf 1062977062656868400) (lf 100615582834823)) (node (lf 35737953443865) (lf 7526974227183351070744) (lf 35737953443865) (lf 35737953443865)) (node (lf 12544200348022960848916) (lf 1130494775062216712) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 140204310323383) (lf 78074452492296) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 13221798021) (lf 3391773) (lf 108861181181966) (lf 13221798021)) (node (lf 56628540203047) (lf 810743593928343587) (lf 56628540203047) (lf 56628540203047)) (node (lf 1441187619047702584) (lf 7896026204447548293148) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 14832803997) (lf 882790749048438804) (lf 14832803997) (lf 14832803997))) (node (node (lf 9887797105876965343236) (lf 3457357) (lf 1153030366324899862) (lf 9887797105876965343236)) (node (lf 1400971) (lf 963880277192015907) (lf 1400971) (lf 1400971)) (node (lf 14027399367) (lf 7822230230848925761582) (lf 14027399367) (lf 14027399367)) (node (lf 7449927719) (lf 828752501791981604) (lf 7449927719) (lf 7449927719))) (node (node (lf 12013707411) (lf 3383707) (lf 134155988795496) (lf 12013707411)) (node (lf 93089501971846011145191444) (lf 7084333429808762830864) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1504262754050588742) (lf 8265042165009354391606) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 7047094321) (lf 1130533261996294212) (lf 7047094321) (lf 7047094321))) (node (node (lf 1261021641035644936) (lf 878307490654584856) (lf 8707800052675719594040) (lf 1261021641035644936)) (node (lf 101716973658265) (lf 7084333434206809341976) (lf 101716973658265) (lf 101716973658265)) (node (lf 1540295949585891350) (lf 140754333794312) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 16443580601) (lf 127552476479496) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 10134610055) (lf 3326245) (lf 8707908115977032499214) (lf 10134610055)) (node (lf 127005875298439) (lf 900818886352986164) (lf 127005875298439) (lf 127005875298439)) (node (lf 1630403) (lf 8265060165114212745244) (lf 1630403) (lf 1630403)) (node (lf 17248821457) (lf 747682760361295894) (lf 17248821457) (lf 17248821457))) (node (node (lf 13758603405) (lf 3440987) (lf 11140464678) (lf 13758603405)) (node (lf 26941189349415) (lf 1008922875703066708) (lf 26941189349415) (lf 26941189349415)) (node (lf 8560226109437932765320) (lf 7527172397661583638574) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047028777) (lf 936839992360697894) (lf 7047028777) (lf 7047028777))) (node (node (lf 86321931657363) (lf 878287698908119056) (lf 891802890870849572) (lf 86321931657363)) (node (lf 1499191) (lf 7379517363785671557136) (lf 1499191) (lf 1499191)) (node (lf 5436448841) (lf 8265060184905422045248) (lf 5436448841) (lf 5436448841)) (node (lf 7852679253) (lf 1130537660177088582) (lf 7852679253) (lf 7852679253))) (node (node (lf 1286173) (lf 1143997876691820568) (lf 9076734940747651481668) (lf 1286173)) (node (lf 1548459) (lf 7527091320773662916632) (lf 1548459) (lf 1548459)) (node (lf 15101255833) (lf 891797947766325260) (lf 15101255833) (lf 15101255833)) (node (lf 210015244697710) (lf 1044909887320358920) (lf 210015244697710) (lf 210015244697710))))) (node (node (node (node (lf 1335431) (lf 3260675) (lf 8781587002582412951560) (lf 1335431)) (node (lf 303139) (lf 918841536836894748) (lf 8707908152260916215888) (lf 303139)) (node (lf 499741) (lf 8265105198911463276568) (lf 499741) (lf 499741)) (node (lf 1810635) (lf 747682759824424974) (lf 1810635) (lf 1810635))) (node (node (lf 110510650499207) (lf 3211577) (lf 1153051256911921172) (lf 110510650499207)) (node (lf 31338833158153) (lf 954863182198366262) (lf 31338833158153) (lf 31338833158153)) (node (lf 5839052807) (lf 9371756729744811786280) (lf 5839052807) (lf 5839052807)) (node (lf 1876069) (lf 11007123492) (lf 1876069) (lf 1876069))) (node (node (lf 1187857) (lf 3309929) (lf 114361557975096) (lf 1187857)) (node (lf 8781505959233624260750) (lf 7379382255796850196496) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114947084) (lf 7527136372163099492404) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726093) (lf 127553751547952) (lf 15906726093) (lf 15906726093))) (node (node (lf 3691192343) (lf 918841536031588368) (lf 140749836845104) (lf 3691192343)) (node (lf 9076653869361651826838) (lf 7896161305839299887120) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102158438002440724053245970) (lf 9371909871923351961676) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13798700558169410289718) (lf 1130538761970434152) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 2483200005) (lf 3244301) (lf 135249326424076) (lf 2483200005)) (node (lf 99517145063557) (lf 878300894658461736) (lf 99517145063557) (lf 99517145063557)) (node (lf 8523341871) (lf 8264925057125391384604) (lf 8523341871) (lf 8523341871)) (node (lf 794717) (lf 1130534357884059662) (lf 794717) (lf 794717))) (node (node (lf 1006739467) (lf 3227973) (lf 1071939182068629526) (lf 1006739467)) (node (lf 128105521160329) (lf 963875879145463872) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259986953) (lf 7822338313941447966760) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676933) (lf 15838961772) (lf 15906676933) (lf 15906676933))) (node (node (lf 114908697059469) (lf 3342711) (lf 130855172161606) (lf 114908697059469)) (node (lf 12282388627) (lf 9371648630159615164432) (lf 12282388627) (lf 12282388627)) (node (lf 8117504253868195217548) (lf 9371900851529957670964) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139654017663150) (lf 1130531062167699512) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 819738705199775878) (lf 756694357796782104) (lf 140753326932016) (lf 819738705199775878)) (node (lf 101717107974313) (lf 9371648634557661675544) (lf 101717107974313) (lf 101717107974313)) (node (lf 14832803989) (lf 1130504670667014152) (lf 14832803989) (lf 14832803989)) (node (lf 16577896681) (lf 82472499068936) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 2617319431) (lf 3522845) (lf 135249460641806) (lf 2617319431)) (node (lf 88859811084653856798556166) (lf 900827139535339566) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115624304824) (lf 7527136358968959959068) (lf 106115624304824) (lf 106115624304824)) (node (lf 17114603743) (lf 1130517865612050452) (lf 17114603743) (lf 17114603743))) (node (node (lf 112709673787531) (lf 3457359) (lf 8707908120375079010326) (lf 112709673787531)) (node (lf 11476967565) (lf 1008916280780783688) (lf 11476967565) (lf 11476967565)) (node (lf 13490512009) (lf 7084369475098456277038) (lf 13490512009) (lf 13490512009)) (node (lf 16040927463) (lf 1044925283906158628) (lf 16040927463) (lf 16040927463))) (node (node (lf 7748434236364146507923) (lf 3506559) (lf 134156257230956) (lf 7748434236364146507923)) (node (lf 134702322573477) (lf 7895990169053459496976) (lf 134702322573477) (lf 134702322573477)) (node (lf 1712209) (lf 9371864823832450269238) (lf 1712209) (lf 1712209)) (node (lf 1657385142991847472) (lf 1130537660042870852) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 101715094462613) (lf 900827138058944536) (lf 8781695115361749106744) (lf 101715094462613)) (node (lf 12953526441) (lf 7895990173451506008088) (lf 12953526441) (lf 12953526441)) (node (lf 14967038151) (lf 1130484879725854732) (lf 14967038151) (lf 14967038151)) (node (lf 2105529) (lf 17180983304) (lf 2105529) (lf 2105529)))) (node (node (node (lf 13355901063) (lf 3260711) (lf 82473304375316) (lf 13355901063)) (node (lf 8486322021408760414342) (lf 954862087988478004) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 46734412161093) (lf 9371900838335818137628) (lf 46734412161093) (lf 46734412161093)) (node (lf 106994141370981130044981282) (lf 828747553654112278) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 3154255887) (lf 3318163) (lf 114360350015526) (lf 3154255887)) (node (lf 61026184060967) (lf 1144030862041055299) (lf 61026184060967) (lf 61026184060967)) (node (lf 614411) (lf 7822338317239982850094) (lf 614411) (lf 614411)) (node (lf 128108608430249) (lf 1130533259983028262) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 117108525670547) (lf 783715955024183312) (lf 8707908128071660404772) (lf 117108525670547)) (node (lf 65424767508503) (lf 8264961079325340647440) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510223433) (lf 9371900858127027437632) (lf 6510223433) (lf 6510223433)) (node (lf 7852433461) (lf 140754334302278) (lf 7852433461) (lf 7852433461))) (node (node (lf 1279072875734867988) (lf 756694358065217564) (lf 9076843027138708570180) (lf 1279072875734867988)) (node (lf 1564843) (lf 9371765728147973521432) (lf 1564843) (lf 1564843)) (node (lf 15101239497) (lf 1130531059214909452) (lf 15101239497) (lf 15101239497)) (node (lf 141304358953199) (lf 7305739390291907379208) (lf 141304358953199) (lf 141304358953199))))) (node (node (node (node (lf 1597579) (lf 3350935) (lf 9003056017858387312648) (lf 1597579)) (node (lf 1351843) (lf 963859940924637212) (lf 1153049061915164752) (lf 1351843)) (node (lf 1548469) (lf 6641584557038233780252) (lf 1548469) (lf 1548469)) (node (lf 1827019) (lf 828747553117241358) (lf 1827019) (lf 1827019))) (node (node (lf 92918464454789) (lf 3506491) (lf 107762206408726) (lf 92918464454789)) (node (lf 57728186064937) (lf 1008913531129298998) (lf 57728186064937) (lf 57728186064937)) (node (lf 127008023044231) (lf 8264961092519480180776) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047258149) (lf 1269808) (lf 7047258149) (lf 7047258149))) (node (node (lf 26939175854089) (lf 3457393) (lf 135252279214136) (lf 26939175854089)) (node (lf 35737416622097) (lf 8264825971336519286800) (lf 35737416622097) (lf 35737416622097)) (node (lf 114912724082829) (lf 9371810779537410097204) (lf 114912724082829) (lf 114912724082829)) (node (lf 909415) (lf 138004682096688) (lf 909415) (lf 909415))) (node (node (lf 5838659603) (lf 963859940119330832) (lf 936857579513495600) (lf 5838659603)) (node (lf 31339772813353) (lf 9371909838938003128336) (lf 31339772813353) (lf 31339772813353)) (node (lf 16309182611) (lf 9371954912317672259668) (lf 16309182611) (lf 16309182611)) (node (lf 16577880247) (lf 140754334613612) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 10000343173) (lf 3178773) (lf 82472901722126) (lf 10000343173)) (node (lf 15369412773) (lf 918826693899681832) (lf 15369412773) (lf 15369412773)) (node (lf 17114341567) (lf 7527082315773431414812) (lf 17114341567) (lf 17114341567)) (node (lf 6241820701) (lf 1130485979774369812) (lf 6241820701) (lf 6241820701))) (node (node (lf 13624254603) (lf 3162439) (lf 8560117995003019984918) (lf 13624254603)) (node (lf 8560118005452542083208) (lf 1008911876090257472) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729796874249) (lf 8265096200508301541416) (lf 57729796874249) (lf 57729796874249)) (node (lf 15369543845) (lf 16846323828) (lf 15369543845) (lf 15369543845))) (node (node (lf 936828446616682632) (lf 3375485) (lf 127557308317776) (lf 936828446616682632)) (node (lf 1482805) (lf 7379454313390888255504) (lf 1482805) (lf 1482805)) (node (lf 8707854109071898083468) (lf 7379562420672666271798) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449976913) (lf 1130537659237564472) (lf 7449976913) (lf 7449976913))) (node (node (lf 963870386017198214) (lf 810731500307120152) (lf 7674728341350577111096) (lf 963870386017198214)) (node (lf 106115288719513) (lf 7084306412609045069848) (lf 106115288719513) (lf 106115288719513)) (node (lf 134704470204565) (lf 1130512367248523272) (lf 134704470204565) (lf 134704470204565)) (node (lf 17249001657) (lf 8559964864919107715080) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 4764852231) (lf 3473695) (lf 828740400520232974) (lf 4764852231)) (node (lf 96218610196615) (lf 1008901980485607470) (lf 96218610196615) (lf 96218610196615)) (node (lf 140750441922744) (lf 9371810766343270563868) (lf 140750441922744) (lf 140750441922744)) (node (lf 193520556802128) (lf 1071941933398343700) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 9731940485) (lf 3391829) (lf 11006246948) (lf 9731940485)) (node (lf 15906152589) (lf 954875284275494988) (lf 15906152589) (lf 15906152589)) (node (lf 114912455598217) (lf 8264961095818015064110) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577847527) (lf 91269867372582) (lf 16577847527) (lf 16577847527))) (node (node (lf 46731190509587) (lf 112163272884259) (lf 17181818990) (lf 46731190509587)) (node (lf 103915996881045) (lf 7084360451406527102992) (lf 103915996881045) (lf 103915996881045)) (node (lf 5436448785) (lf 9371954895824997842998) (lf 5436448785) (lf 5436448785)) (node (lf 7852679219) (lf 140754334285892) (lf 7852679219) (lf 7852679219))) (node (node (lf 101715094446217) (lf 918841536568459288) (lf 8560181070686570725444) (lf 101715094446217)) (node (lf 516157) (lf 7084360455804573614104) (lf 516157) (lf 516157)) (node (lf 16577650839) (lf 16845471756) (lf 16577650839) (lf 16577650839)) (node (lf 2056435) (lf 8560027915313891016712) (lf 2056435) (lf 2056435)))) (node (node (node (lf 22541666230281) (lf 3309867) (lf 108861583835156) (lf 22541666230281)) (node (lf 31338833174565) (lf 1008905279020367907) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681115941660810297348) (lf 6715398561528040243240) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876163) (lf 891797948437413910) (lf 1876163) (lf 1876163))) (node (node (lf 122891) (lf 3473761) (lf 135251071254566) (lf 122891)) (node (lf 91276186993368266130636814) (lf 1144031964036055126) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1053954476615417994) (lf 7896161322331974303790) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449976939) (lf 1107976778201088038) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516071190661) (lf 810727102260609040) (lf 1044926379994775590) (lf 99516071190661)) (node (lf 93696104730989123407855654) (lf 7822284257551779889168) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 114912724066449) (lf 7822338331533634011208) (lf 114912724066449) (lf 114912724066449)) (node (lf 16443547861) (lf 1071971070926241872) (lf 16443547861) (lf 16443547861))) (node (node (lf 121508719730829) (lf 878297595318222876) (lf 8560226107782356140102) (lf 121508719730829)) (node (lf 1466523) (lf 7896071238244798824472) (lf 1466523) (lf 1466523)) (node (lf 14295834777) (lf 1130537656284774412) (lf 14295834777) (lf 14295834777)) (node (lf 9445881521099733975230) (lf 1153022668803866632) (lf 9445881521099733975230) (lf 9445881521099733975230)))))))
set_option maxRecDepth 524288 in
private def p39320 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x245c046883191ee20c29d6c1db275701a405843978dca01b42534395872a0fd41cb53a384324e8a9d4c2ed0e6d4e9e0068009036d4e9600481b8a7471b2c0308258894311bc25053a1843205240e3837304b206a443b8845923221129cfc2b709da02ca9cec07309490db63d187a503750da61b683ed06d14e6e3f89399a48a083a960c079258106fe2ed84a0837706fc00a81baa6231e94988508da2c643b41a6908ca72f3ed47e9834d1f814e562159326a72705340c440db8036036c93553918d921bc29c7c441071d4e363498024a71705340dc53898cf219ec39951cfa39a474439e91cea70f1f7439b422b842e00cc1155385829a063a9c1c18706cd469e05e810aa34b469c8d4873d23494e060bb937684f308843738278a6ff10f4969537d87ae02d29bdc95911430fa445888a0a6f3254c449c93911254dde3278454840f07a41035375817a03c29b9c1ed03d203c22ccc5990ed5249649e8924a6e302f4086536f8fee1cc29b6c223059e00929b5c37504b14da621e8456a6cf0bb439a536588ce019424e49279232249a9b1c33108114d861f8840305c14d7e026818aa6bb08843718694a6b71ce4416535982aa17542d0535785561b8c0358274a6ab019c06048678116219c9a9c93d105d4d4639c8910917f022c45f893b10594d3e25f84b31b7d4d36166830ca6973cfc1a38e6291c324e4470534988da138c9a3c04309194d1634a87df0ed218ba4a0c429089920864a08821268723ec330447d88ca11f29a0c93b117d4cfe99f934121f209f48745341852a0a2486e533fa1be442c14190eea67b0dd464c533b842e08aa44ac7df11294ce6232869d097211f299bc83710d14cd639a82cd081122563b2862e90e30ecc438893b1129030616680c10215409e813812902364142813d027024640c2999c14d03154c9e9938660a66319342418536a65f1f7432c87b10ffd4cb62188197041d4cae21a810504214c262149308a653198c993c4510a33240448188ac88c3195c23045158a2a183428c52598c821c5492c44618fba202422fc43f1001064e411885c831b06340068192816b11841f5845e816702d400480b2a64b01342444815803600540864813800e205440953238e1213fa30ec7dd0f361ffc30e876aa643198c98fc7f3263b490c47c531b91fa212e49c884aa633111440153178d62121a98ac6b305521bf2989c69f045521be237886ea623110c3fe530f86721022986c33107214c2e026818ea61310442284897a5f6225a983c01b03714c160a681bc90071f74401489992322262251c46f09454c0e236821f009e009240dc81b12514c0671b8e350c5d4bfe35f804f09154bf647b88baa5f724f443344a38bba133c25152f989a24bde36d92f090df177426784a6903f207c43740c583da031297ac0c302194bce23784a2a5e311bc25252ef8dc24bb6374830ea5bf11bc96f476786ae1af43b38784a5ab08cc012482990c6198c414890490b34b5442c52eb8e3a0c4a974c55125cf209442f525f91f2198a46bd25f11ad4b963818730a5c74b1449f52e18fba09e437186e710054b7e37484a4a5bb088413c52db829a06da42ac64b10a94b662118204a5af18e42a888d38cc6234c96ac94f11f14b4e1668312840b193c10244a988de12a2968d2bd0cc54b3e1ea9294a59b11bc37484a8a57707a495d52cb84421ba413c52c9883a1172963c41b08b524c645b8837926220da95cc1e925714b164a788d2917305b445c884192322102961c93d11694b06374827691c7253c47152bf909e23ea412c82511ad4af692b88fa9047208c47352bb8ca24ae620e8206a56f22ec47b886ca56b106c94552358ca248d2959c2cd25011ff63ee87fca56322d449e8912a55f07b408652ad86560c845a852ab92361d52954c88d12722512953c6df0e614a96166830ea5470b3438c823505c54a86342868b0e614a7e33c867b0e614a764138948a537031c4a6c70f2515246e4a6894f12354a6603f8fc4923f209448f5297a48624fa3f7c7230fdd4a5620d8456a5270f5422b5291879648f2947c223044a1022946c42d0e464a26944844ea5170b341735289a46e1fca91cc72324714a1e937844ea50b209441e812ea507229c427c943109d21f6937844c9023204443e82caa50308c493fc41f05c1222e4a1888aa4fb11c4239862e931b26444c68024a4f7164c2d852798b26173a93bc32b08a149d61989273859a107c20452718c8a07da937d257114d49b6210817b08a949ae10382030842063a934c6450fcd499e35d848ca4cb219439cc93b10e11cde39b86830e71498e07b9048822703e492641118222004c089526192b21134457c829115d22264148888920f20444838676a4bf24844aa48859242221292ec3031236220e4a78882a4b708dc15f52598eaa1fa448e92579286250292ac32b24a710ac228821124a32294927c94f10b14936391924b887249263f99247842249164ab886192062182921c94f1299490606382e6905725344aa882b104a24fc46b87e90c1a154a91fc3c9247b106422b523b883e0b8a91cc42d0fe6114491bc94d129e229291ac1e901de21562118206904f209c42a5233825e213c4a1883aa463159c331420583d205f4102445583d20812229c45507be114a917c639081e07da916c42b041d48ae1d2842708a5) (ReplayFast.packedGroup 6 0x4fe634e940d27f1518e18594618dc64b72a2fc30b25c116de48992c30abe4ce22dac5b70b6951761df8456a8b7140438d54598cc2515e44088faa6170534985545386620d8a8b7c1e128a54176341871aa0b71d3c8735045a2de439c822905b09da4172a2ac6d7279d24c635180b7006a033c498847ca2df439c2a1904521ce13b426b916ea8a7168c0c5545188861022a27d2a10f655136427922ea7c301849f0544b8d3a1bc2a24c9112721511e1b781bca88b1a6c37853f9806a4fe2a21c6a708fd51060cc81971a9950fe0cd849ca87b16ec246543b85ea095a003c899000d50e602186b109154f1620e8454a6271f4c05a516da62645cc8b4828922d941168229435278a439aa1bc149006202dc40945bf8b7e499aa1ac06d25e550ce036893aa8630abc36e86fca85f13ec062542d8d5a1bf2a0fc0690371505602e82f50d96095a9fcc50926714f162a190e4a77f1adc24553b788820e429d8c6d70dfa201494f505d8e9e41729d7c06903b602b29a8c64b04054c4e9899171050a45aa989c28d053e459a970c6e304e949ae34e9390a2df45bc3a79174929f210400349438f8e02d249ec6e9094d24ee36d84a6927318e43304933896e4eba490c1e924d52466365941e921f0884970490d88da4d42485c05328291b4e1ba86d29207015c9e2490188da4eda47bc065277d23d623393b091e701949fc48b1842e4c4a114c217045108be10b822e845b085c116448188ca120212dc21904b5094e10c8252893b119c24e42578432095a12ac21904a9218e458886290af22c442b489d92062272468c9031201228e48188d0902f228c40b481d9146207240cc8f71031230e47b88c2919f248446748c79242231a41ec9211079223649c888c9103250c440487f928621fa465c9431195227e4a7889e911f253c44748f1923224ca41ac93d1069203e49d880e8cef243c33b48ef921a19da476c90b0ced184647a861091d723bc30848db91e2184244fc8eb0c2122764798610910323b4308459791b6165a1f4c89f07d121fe44e83e8859721fc165481791020b2a003c817000d203e407800690332064003481d903a001a9f3c1e927cd50ae37084a0a73f07949cf53c980ca4f229cec46f273916663ef8598a6b311cc9ac532388e24c8a992c46d264950a621e929488bf1f7422f44a380ee128a98bc46d262d21be03b886ea62b1b7498a485583d221520abc1eb02ad1dae3ef876a8ff71f743fd47ff8fba1ffa400c7dd100109d6110827484e7088413944ff88e213fa100c1e90401080e0f48202841307a41044243843e090a138c22104e112262368488891f11b4247470d8fc21c32253c46f094d0cf6112833c8b4311cc2d05269882e49a2245c46d0915121e2368486a65f110c99752cb80f24b2a97fc46d25fd4d46294848a85d70ff41fb839084b31b2c10c935104b10b9617283ef05d5509e26692f0a84b01b49abc6e125e10e5e26b846f0bb60e5a93ac7030e3514c635b85308613110493a4277855601ac11093570dc60c1c1848276a8471b8c3985421867e063a43dc8a310f54f8614693e0a7ab13ec29d427784ee0e161c28408908f1d6c2e4837b108d4e8e02184e327594c6632c931891cf0a349d1484783521e5c9ea88468b9f184447385cea83f0a340479351a6a21bc2a0ec0ab2837002c087438b84420e2c373827281b7194406d53d384424f4a0dfc6e5037d237e4a188dea59b01e4966447f88ca11faa0cc21904b14f8610c86cb27c1505e08c808aa583088496053bb84324eea473c8e7127223ba960c3892581505636593c4a82701cc2545411824a022aa07c69b27214f4e37393d2a6df1c0c9b7540da5624e42a05d35b010d4fbe43d86771146243a2dac5b50c5d4e8603093a092131b6c252c46f00da1292369c28b00ae1b4c9f740058d9a1bfc3cb892f126e24f44518909108e19dc00281a8a8131b5c37e54078d4e16ac3bc540580360452a01c1e1007e02c29a9c6b126a524ae43d8779114624aaa00c6570ce14d4e2dd93529137253c44d83e8a7ff107c1b553c584320a1c9e253fd81de062a9fdc68b0e694fe61b993c8a7ef078401f80aca7eb1bec05653f388de1b6c26c84a4a7e3088496053ef811e1d6c3cb93d510f54fb63d58394a7d7075405853e988360b82246c46d09194f9e3278202a7cb19ec39a53e387fa0c32421c93b10854f861b982588a6311b40248530925b230c4968796811f086404753df829206a29eec6870d1200929edc2ed021d4c1e983810ca77f119c1bd93b127924efc46145318a66122a290c5310a4218ba9ecc7030e624f5e3cd8694a7ab228c49b536b927a242433b492d91ee24d245dc22104ed206e40d88ba812324ec496408f8da64daa000c08f000202429e9c38b04ed4f46232802f08fd4f3e3818734a79b075c98253c784ba1cd29a9c46d278d22d6427885a8f330b542044795a6a622d2339c7990ce61e529e5c2190da60dec12c44d588de135425253c7809a4f1a9e4c2190daa09629e3c4e109194f1617a8256a787245c37853a386e60d2c43893a2a78316ec0c553bf91ee21e29dec6990de1176636f87b30d161cea2eac5d90baa18ba9ddc2f704ad4d1e23784cd268d4ee603c92dea76f1d8c35d8694a76b1aec2dc9348a4cf11b493353b386f64e8a9d8c6d10b9212729d7d39100b2)) (q (ReplayFast.packedGroup 6 0x404c25891feac0312ec25c9020abff47c480384bf23f157f613183949ac717e46b155cb8872572aab9c3ef07d6097cab955fb84be0ae2afcc3c304c60ae2afbc445062b1e8c32c87fe86230c541fb8310a7cf05f49f355178842545aafac593113d57ce12e8394ab1f563c3f455f1832a03cc10955ef84ba57b6175830eabd7195c40295e9888a2002af3c64b24d948de91b87f08407039410155e5a46e568aaf1c6e704e5578621f8456a52710f494955df87b2202c22d55dd87b256faae6c4390f1e5732aedc07104e156e6adc8944abb31c94aebc4390fe5117e32c845e90571c8c415551782f60802181c3032a2e154aaacc1592ab1575621e9290aba710ec22b55d18c821fa2ae7c1510ed31da42d055cd834e1fd4ae5d245042550064049400a5d703cc97555bb887256ea443c8870605546e21a81050e4e13cc2ae951aab930f3422d55c78f4a1ffa448c87f11220df2443c861110d571620c94faa6ef10749bb55c3886655c2ae0c3ef07d60fb412e830f0fee0e42adfc41d08b54aee07292ba8b6305642d855bd89e6145aaddc7e92b3624faadcc8e10b6156de134938eab6b206447755b3885a1fc2a2ec43b28b956c620a87770fcd56be1de8456ab5b08c41998362ab4f164cad355ab8846038c100816f02f2024c051936d2ad956a649f92432b45569e2d888dd09e6227aaccc0df2b31569616684450625568e21c9570ab170ea4ac555a18662567e1188362ab3b2294acdd2432ae1566606a8024ab2f08c415c559586620d9aac9c61f0a75564635b848cab1f22744a4558d90fa1f9aac5c327089956264178088ab0f1c542269585a4de1fa2451c7150fc914463f488a30a21560e3c7838126f34de43f8558189e61442abfc7772551246e48d8750aafb1c5428852a9882a4aa43f3557b91262172abcc6e304e555be211956eaaef0a048bf557584d255ce084830caae31c8c3f9556f8c96543aab6c0e304020b9c17081792ad155ae17095698d72090aab3c43f100e106c1ec845aaacb15c432e5563882e1914ab0c70f0fd1557e0bd8366aabb08c41b2555b8836548aaacc76d06cd555e2798552aaab06041b3555380e20092aa8c7252555553e04c82c2aa1319f4a84554d87b202d2aa5c57524b120ae41587f2aa93019c08a55478222419aaa2c2b12a29550e0828212aa83201c22e52aba5561fcaa27c6df289d54fe21d83c108ad4dee3c7832f26f554f621d83c108b5491e21c92470fe154ee37284a091af235c2a7553989e654c2a9bc72b0fe5546ea8d8552aa6b05840fb5533916a07da954d2a906a154c63f988d70aa554be1fe82e283f7031c0fd552d887e202422e5529901654a2a95c18708a954a61e680b4aa4f4a5c3f3552591c216b2a91c43d08b9548632593c4aa3f1e3c3f8551da53e5022a8dd2e70425546636e8272aa2f222446c484990920732a8ac0410161228e4518948aa2713fc3175511928e233c28b550f81c6081a424c84f10915436170950b85a21c6aa84c68b0e3548f621d83b52479541e1e080b4aa0b06543c38392aa07097418655018c964ae2a7fc64b040d53f603b92f2a9f710ec1df845aa9f320f442f422b8d5608aaa19c4d92865225e3868349112d53de029811f010d53d641792fb267507062e181c0a9e71b5412b54f1845604944335463829e0cf2a02c07128c507060379405038153be016812510ce530aa76c30b022953ae32b87fea9d301cc9ab54e78d661bf2a21c5ab28855396017893289ef4b0c02b8219005e1a74409847f08fa13dca71c63b0aa6236e41288daa8bf01c4a2f54e19062245ca6fc6cb0de153760828b0ea9b700b4a6cc82f25f622c29b3d36704ad4fee34293faa9731afca5c54d79062022aa53c04b294d185e3558616a9ab002412154d38d7e013ca3a54d18cde162aa67c275061222eaa66c075071222eaa65c04b06be108c9c954c980961af41b08242a98f23942e554c580921222a1ec4c92879530e34f822aa98302fc99154bf805e0232254c079095152f631781510b4112a625485f125e152ee25b93908d8b1b1437854178052014ca0b52c1854a4b02a5cc04f091952de2eb85d30c5d2106420822ca78720c49e154b5898e2432a59c69d295552c62dd9324a95f1afc26d890ca95b1aac99d44dd8d62137448645bf809a16fa486c049121952ae23f847d0c76164ca54c517119e236aa3bc6a904554eee15494768d9f1b3c9dd54a785661acca52c35b0485528e36789028e1b0d2438644d18db61342a4ec6cf00520464a4e470d8d5208b227cc4f90e1952861988392912f225c1d94841908205b2a4fc6cf00ae0484a4ec2fd2937022ca4cd35b04ad1346268939ca92f1ba413a5495a83602b2a49c80f1066033aa48c067026a02f49ed548f89da010415a93aca91b01841b99418a9171774a1a548991c223aaa43c33108820e4aa42c67925e1520e20f928aa903039c29c547f835a055aa3ec1ab26d951ee14482f5190551e645e881f045951de36e86b328eb22ec13a8309048551ce35f8242a8e3106c22b946f87ee0b9a9bdd37b0fe951b603693f290832104435546b80861394057546987360e541b98c9ca8cf05eca32c4212843194422a4617807611fc11685a3284114fe365828f04ad14e629c86170a7d511e39c93db2792006ca2353db8daa019439c93db04ad) (q (ReplayFast.packedGroup 6 0x22fc52396551d760fc420182e104664f7411a821f271a534438b869508de0ac415a8e9f07f2115c981832b154d590e303858cac4300ec355969504555346b2288bf29a2291cb2a8ebb013e1622b0fc67f0d020092a68d645117e291cb2a8ebb08060fc4a6882b505c153460f681eb2c86009423793dd2c8a22fc52396551d763a7c20183f107f20b8415396212d0a3d0cb40830f1ea2587ca68562188060fe4b10846f1eca100c1fc830f1f1e587c2a68e2ead0b11bc20183f92d0a0c3cb0f962d14ae12bc7ba5685a7ba5a0620183f92c43588418693ceac87100c1f89642acab1adc02184df2ca93aee20183f11d76590e10f82e09e6313a40594ebb87e2100c45f96931e623a7c0f681eb004a3aec33f8a47117e13a41448295053e02c49ee8e971d363a8c12183b911753aee2378ebb148e22fc2748a3b2607590c7534f319d663aee52388bf2c8a100c1f886ad09d61bf4b4993dc948f22fcb22862d0c364c0c11096810a6e3aecb428a472d1a3de2523c8bf26060884b4096851e8e37cc75d86e31d3e59140f581ed2d0e517c45d8e2b02364d8435c8041048600942378f61095e291c14f83bb1e61291e0f581e913f225cc51d80a513725a4452285e70372291c0cc8e82ad23168c0b196651ca95a1e45f968726055a1645f930308060fc4b429690ad2b4adc23e56919d3e1d3cb2293030c5a186c45f82212d0214dc75d968d28be100c0f583f103da5a4423780252d27010417056919c5e5a3e2a18f64ad1b1c0cb45c6ad0e355a263a78e9e9bf71d146fd568787e2100cb42c2a705c13aee45f9303044207ac0f69361008200942378ebaad071eac1c94ebb9d5e3aac2a08eba9d9338bc17a8ef29c2b3b2417a8e14ad0307ac0f6846d00860092981c3f108060b8475781ed03d64c0c316861b0a6e087c45f8041004a5a0474f8ddd03da07ac10f8041004a4c0c75381290a1212b44cb8ac7014e290c74d828909da3acab40c46f1d5559fe39887d50ffd59f61e782b89b6b1f646da47cf8d5a0ffc31487030d2a1f3c3e1876aacf7022c9ad86cea817015ca0586ceacf304f459c48bf917e59dea718eb2aceb07ac0f4804b06b6078c0c44f35853a3cd2b39cef91dd6153470b566d889e59ae28c9230ac7b00a40178deaa9c71f4c7624ecf85260a747675337a66e033a976c3bb06cd3d7636b87309b7b36f4258963d1ec936f67a587d31eb922fe20181eb07e207b445f92ed2cd6538c6dcc4ab26ae36e425e84b72c3936e66de84af1b7159ae45f840303d60fc40f68dc129c74c0c1704dc19b8212f425f8f469b83370425c8db8a5db59b474f52dfa5be30727d3c7451ea13d5620183f903da0454976939c917f3a7c0f581ed1b520a84b399361260622fc01481251eaa59ac7ba86c900b2022c417882d25864d04b3394e30e8a04f47d354d18a9a388a7d3cf510d3a11f428094d11f4d538e2ab80f30e8a3d4434e847f08fa164c28194e2acdb1d1475d566b9eaa36a474f96730542100c1fc81ed099e59b497886e9061e045409e56419c6a397c745890b0292071477c81a906de4b729e1c05300aa21bc7064f758e8a3daa7aad67303da07ac9b093031eaa58746d48e9f117e0494014964505423dd4b2593c30d861b8c77580572c56022c713882d0e72242a9e1c69d0e061cd49b78f710d8e4f0c01494170116389c02b830b1dd53dd6b258f74ac3b592c7a14f559b523a7cb399361117e049401481ed03d64c0c1508059011620c448b961d27221a6c7aa87c91eb958766d48e9f2ce64d8445f8125054200a4b0e48bf83da07ac9818e9f054259143878deb005e59a46fd964b2cd659046f786c900b222fcb335641805e155cb25966b1bde0164150808b105e59049618dd10a9252ca96fd2df057959ae08b92af2cd559ce74f96718e9e3abab37d65d1cf559b695784cf1d3e100c1f883f907fe0c4cb358b3f16a258b437492dd127a21bc2ed8393054a0b82b35c11f024a3742b34c7451d3d530e14a94c29f473e8c37186df1dfd3e8e7d186e71df1599e02c849caccb07ac0f4804b0315598e381935cacc30a0c766565f8d6e5952b2ec1eb0bba06e2b2dc69d0d3e3c2c0278eccacb308f4170538d83d607b4348938cacaf1adc26d96558a4e122a9eec1eb03da4f72b29ce1b0a9a3c72b27d64f1e1d594678785411e25593e78985431c3532361a38375191959363ec8f06ac97133c9ab564980aa07140435647816e046c067564587e2100c17356439d5612bc759564180b207b408a830b1bc20a1c36a962aac7f12ac25f94e91ec958f63e98f749dbb1f5476e563b8f2a022ab1cc1ed29d924c62878930ac6f1df41b3563583d6070c0e581c51d9e39b41c481b6a7bf01540e293deac3f07b4b0f563382b62062b18c6dd04e958be2ed8392ac5b58b417c82f51df158b631686230c3618a470b82f7260158ae0f68115255e0bb408b949aac534d6c0455627881e5896215844eac47588c14a82891d91588e76b827d1de5588609c92aeac3f04e4085561d80b21b2434e93c30115586e0cc820ca9a71ba403c94d2ac3309741e182c0ac2f18dc94387e8ac2b224c45456138446088418656118c7254d2b07c46d08e214d2b06d2bf0cc1582e95f8662ac1303e42b496078422581642c866481d71aec2df848d01d60822b01c21123d321643305013a3d2) (ReplayFast.packedGroup 6 0x150cb2b8df29c2f0fe4201830d00fa22fc03d86c9096e01444c680891d6e18b4311861b0c52022c4168739268212742e18f4b1c36385c36793c926020dbc38181bb1c3e5ad471c4e1f811620b439c808f03ba387a7a5c4b70d9222fc028898d0112022c4169341093a170c39c882f25860fe4201830d00fa01ec0048eb70a9a3d2c78e8edf0e064f241b796b503763c8c04781dd1e0d3d2e04484b70a863adca0a96731dde1c0cb2b871b1dce140479dc69d08f93cd636a89029b6338bc6fa88bf131a4d8475b80091e5a15347c780510d723adc38180b7005202246d8808a9e5b3c9c25a8f789e4f12dc25896571e953be6b298f0e8f9f1f3c9b04ee3898e597a72ccf17097a3c2a6dec2fd1c351f3e1fc88bf00e6100c03c830d00ee01444c6807d01123adc3e782c11b7a4e347648e591e3a3c2c76f8e1b1e2e379425e949c9cb3022472c8ee31c6a1d147174ee39d9e20b439c8edd1216528c7c74edd9de63b5e3a28ef89d93131c5234e5981123adc2558a472c7a3b5c72c84bd1dce39ecb3a890b1c9e21e441896489cb33b5cb1e8df51d0e3bcc7648e589daf38bc25e8e229b7b01f445f80790f9e0b04039807700a200244c68dbd1dae3b7471784bf1c553b76255807d01123adc76e84bf1b823a0c6f98eef2b2200a405b82f50b76067472a882d2c913b766fa8e871de63b240148e59816e067441696752c92396276bc07300ee01e402880891dae37d47438e2f1de63b24b564ed78112014403c807700e61d3c7158e831be63bbc7678029016e0bd4b554ecfa82e37726dec3f9117e01cc2018079061a01dc0448eb71dbe386c78b8de51ce63c4c01484bf293e505c78e882d0e061b8439c93b31e461ccc3fb8f268f9f22fc039898d00fa02246de8f171d9e04fc3e796449d9f379445f80731c3601e476f805101123adc767949d0f9e3c72767c4ab097a291c7854dbd917e0fe4039840300f20c344c6807d01121f3cb1696789b6b4b443f44a478a4e4bfa3e7c3f9117e01cc2018079061a4e3475b47c39dde0bd471540899d6e1f0cb119681148e0b7c45f807904f61f0cb118a470d720b7c45f80090f9e090c1ad968100e201d4028898d01120a8472c8df51d0e38bc01581c5016e3d9435c854d0a863e3c7bc87030e36140429380cf1b7a20d4ac440898f86588cb40827b148e0b7c45f80710d7200243e7824306b601d4028898d2d223c3c70d8e4b1bca39cc05b854d0056071478e80890e0636c641788351b5b516c0674a47948e3c5c14d8ecc948f0a841498ed68f9f1f3c15182a11e0d1f3e79a8f168f871ab46d6821f05be22fc00c87cf0db24f645238da90f8636c478e829d1e7536c65238dad05be36a43e188bf1b6201e476780710a9a36d2767cf0f053a3cb26dace1f053a386a3e1c7c30f9f36d45238dad05be36a445f807500ee01bc6d887cf2d2e3b3c2a68f0f050e3baa767ce1b050e385a6dacdb5148e36a436e8db10faa5a626dacdad04f60b7c45f80090d5a090c5238da91b6a1f543e783bb2d32100c1fc8071062609ca6dac27b0d5a36b416f88bf0012090c00c8a471b52087c20183f907fe18a41c98db100e209cc18987030d2a1df43b54db19b623b8c76f4db1850e0a2c7834dad948e3b3c6d88dad148e0a446da4ecfac9a3b3476e8eceac9b0a5c149964cacff01349e0481b9036501ab21c6e3279d588e5238da8a99b590c0594a47a99a09ec52386dd09da50b2523ce9b148e3a8c1428e9ea99b291c7518eb3053e3a7a523c1e5148d4f7629793729cdb4abc09a88be948f291c736806700d601b40348e6f1ce6383473f82892cfd39b6523827b117e00f405893dd05be13b413d9623299a39b473982951d0d59fe74387cf0a9a3a2a523ca472c3f002401e88bea7a7062c1b5504583d607b4b0f4f3183d607b4346868f0049291eb428a4700d61f64b114a47ad0a3cc413d80b10156291c09a904509da588a822d3dd032a09ec20181eb0c460fe431481ed04424f4c13a8025062611bc34685e3208a593c14a967f2d0d59862a18e2eac47588c78b96611dbd5a1616f9684ad6b1b7c39a56b3917e019c036964e9e633cc409d9685917e01ac3ec96849e6309ec79856af85da5aba420c6a9069a2102b58c7d906cd5abe39c8256ad5b00a4a0b80b72d57067441656a9850e0bd40e4837329ee4d6c12956a788060fc40f481ed01e2011c17156a5827600f405756a383d607b411080790049219e355803b10ce4cea33ac2810115135636e807909a9067610c873904ae094c33a819d101d181630285ef09415a869ee92f0ac7f12d4b1f569f80120452b4ec07102295a6e32284170fd15a6679382871e055a5e78e82871df15a569959693a4a2113ab48cf17096e3c3ab47c1051905525e03c9496ad0f38bcb478f78ad0b3a7c75982891d354f060f581e927815a06b408edf05423bcab40c287051e3c5ab22c62d0806188c1fc861b0c520c4c59c81051c3638ac980962d0a8201e47134ee3853a3b8a3e7c01700321b5c3e754d1871e0a141b98c7e929f253c0b6538d8dc24f3a75dc503113d263645f8e9f1bba046c0928e1100ce36a245fca47117e13a4b2288bf148e595475d840307e20fe4a6882e1046a08cc1188717043e0ad415893dd271a1a54237968108ae4c0c0f581ed131a29c45538ea301460eac4eb5681ac8a)))) (q (q (ReplayFast.packedGroup 6 0x123c0d080891d6e100c1fc85330a8e00240288073061a242c9c693dd022e0b7c04588671d9a385440f490b9e26242c77745478a665a2424781a11d6e151c480c9011dde015c6d8490188060fe49c68901061936c63658db0921738ac08f9629121536c60448eb708060fe49c6962b0619151e2999689091e11bc0d0807d0112100c1fc830f0a8e3b7c7898f1d00ae36c402382bd099e3d546de8c829b633adc04481eb03da4f740128117043e219c76645478c4658b42a38053103e36b608f808a903f20b439c853f1db9188e07985478e8a151a299d689091e06842998e9f0c4601e408f881e8c4701e4b1c964b1e26047c71545338342123c23796a3008e011403c80890a66392c72287451cbe58e4704805310cd14ce044848f08de5a8c0d080470d3a01e4b448dad105e20b496192fb0e72210c23f85332c9622c4873453380f211bcb5180470d3a14cc022807d080607a41fc8db10626525c96582c307860e243118ecd1e2608b4267816b1759188e374862300f21d147bf9641099e170c49e4db181e6151c3a289011e2536b637480790116014c3119639103f59a42a3462380a64f0c71545478c5a188c30d8629260224047bf4533ac6a059411644f785be3b4a247c1a11d6e13dc2a3881f004e00bc016802b091e14cc753448f85be3b4c72286b70b76123a40fc0891d6e07a40f68db10e9e36b408b80f127ba376416f88bd103e439a6d6c74f1b6236b46e84dd98a023cec6ea4dad81120164045882f25f64b0c75b80c705be22c46d690e72cae3b4a6e8c0891d6e3d849ee81371c4e0b7c02987cf1da936c602380450012022406f8db125f622c474b4db19b6207ac41788c10116023408f81c31d561b2424e85c3255e06e470481c51c1936c60f6805900ae014c7758e2702170c2c0854dad81120164364808b105a4d046ec849c8a8f022475b8f0f00b2151c6d6808b105e4bec0448eb705be22c4766454780b23adc0f481ed022e151c013802f01e214cc7854547822e022475b81e903da151c07893dd0a0214cc78982df1e164ce476688bd103f207c45845478d92031c0448049008e596c7858ecd11622194436934125fa127423e84f30abe52ca27bc1a11d6e13dc08b8db11e1e3c7402c8dd1004e151a6e8cf1d27ba59422a3c6c9018e022402480471e163b342a088b110ca21b49a092fd093a151ca594db1822e3adc31686230c3618a408f812b0e8a4c047bf93dd00124aba27bc1a109ee37447ba80891d6e0164045882f25f61d144588db09bb31a743a7847d09e652aa6eac52f0a663d1a6e8ceb7005a1d146d8c2df1db113de27b81a11e3a3be40389651120304dc95744f78342100c1fc830f09ee3c3c78e854d1202386a6d6c02d05be3b32480d65111ef04dc08844f789ee06843a2805701123adc16f8ed9005a1f3ea6d808a89ef3b5c76f41a1917e240403888f703423b7476f41a1811222fc480807111ee3adc3e78dad1b6206840148dfb1bc9068645f8051131a0224045882d0e7214fc39388bf00a20224365898d011620b439c9419268220bc20183f900e20c3c03780f3001201f475b8f6b1d16119c24e85c5034204440a285572cae13dc7a84db1917e01444c68f171bea3bcc7c780292cf536b645f800926c236b47968f649b5b12dc6d848f78f9e22fc0048eb71ba223dc9b08f271b623d9247bc9011d6e1c0c45f806f00e21f3c028898d011223dc6d68def1dd639fc014808b105a1ce429f93b305da5ad47b84dad8112263445f80510f9e2404038806f1d6e1c0c6e888f7001237546d686df26de38126eaceb70e0603cc0448029011620bc41688310e724d0448b8dd51cde14fc17696b51d26503c0478e8f0fa239da6eac6c9093a119c2ab8eb70e061c7404488f50b8a375429f93c905da0684b5a84f72cae3d626eac71d1d6e3e8c77f936f1e0523de7b28df51de63a1c01486d511ee022c7ca882d2d5e5ad26e8ceb70e0622fc480806f00e21f3c0448dd11bb237547b28ef31d0e23dcb5a8f949bab1f3c4808dd1117e0144004898d0112377443c883101160004b1e80290056070c9e08dd49bbb02243e789011ba2376475b8703117e01bc03896b51bba3bac73f93b31ee1377645f890100de01c4028898d011236b4014808b105a4d046ee874f1dde3a0c47b8f869bbb39cc47a8f229bb322fc038805105da37647b28eeb1bba14fa6ecc8bf00a226346ec8df51de600a436a949a9bb322fc028898d1bb2377429f874f1dbd377645f8051131a21e4418808b005237726eccdf31dde00a4b14853e9ba358fc7bc84b71ec136b66fa8dd91bc2380425b88f692031f3c9b089011eca389c78780891bde3adc6d89417105e20d401480b70d7226346d68f749b6312fc7b084ab097a291c7a149019d6e4d8435c87cf117e0144004898d011236c425b8e171ba200a4045882f105a20c441a9341122e37ac70d89010e8a38d2480c0751c1a386c38e874f120137ae45f80751d6e1ae44c680b70a8615344808e8b1b5b1c0c6d6490180a23adc35c801711ea37ac70f82451f46022475b8f471efe3e1c3818901281e3e0a70fc2451f46002400c8eb72cae3d447ac87030e621e6c9ae4deb811249aa6e8c6c9096e022475b8dd11d9e20bc41692c3268212742a485431be6595cb1e94b31bd5385e45f80091d6e385cb1e80291ba2) (q (ReplayFast.packedGroup 6 0x1f742229273066a4dbc38b87190d2a1e8439787fca6df15ac2c59108a6cf01ac13853619c5617f46ba5339888a1f747ca8d6f0b161c548a0531d8e3a200a980c32b22214bb62c5856b22914b7e1a98408830f061c10452b786561f5c8884f13883e1944789526ba4ae416e2088f269f4f1cbc34a4fa38ad603e40984f95859a107c0f480ef24e60d4c1744f8f863e4c227c3c7ad0d293e0e2af95bc89f30b4427c4f7f915e113a7bcc42b04213dd668e8f7188223dae07c92549ecb108c07782e69eb31cb427c4f1781f20842785cd3d1e2e3d646be880d06563c2a7b0c8af08a13d663188d7d08223d64453884f24ae1fa47b087151b313d86328864d18fa367c71583d318353d661cd8453089e0c942138f59198939de2108e769eb30edc6af4f55834e083a7a1c41f030e03bc1044f278e2a574278bcd7d101a0cac78b8f269e173c2c6be860918363d0c6af83a522413d461d784529e5b1a543d4826b07213c9e7938f2d1afa44841d283af1abe33141988e9a9e970ff41744f4786aa0ba27a1cd7d06623a6c66283af232d3cb63048c1a9e4f35f4785c4111e163c8e4a588af1e3b10ac2284f179afa0cac208839b07a6114c60d88a7109e495c2fe8d9f0c7a558420f8d7d082218f471587e918fa1c546cc8f1381de0824787c35b05c93c2e3b687831e161f9a3d4c79f0f521a52785c63d1b3d3c0e21084549dff08c41614ef9852653c2779ce1f2b553bbe27594309dd70a1ca054ee780ae5aa276fc4112c2d3b7614a94ee9db301d4a764ed789664fe206dc00b01b538e63c18e3881d71aec07547cf8d521f3a76ac0992bf13b4e01596489263046c4984ecf8842557a766c4132a693a6e20f955c9d270174a1d459788d6165a165c21b0595205e10d88169023086c40848e7838e239a747c4332a3d375620b8dd49b6301b46d84e8b80ca53ca743c0772cb93a0e31e95b09cff00e4a214e7b8846543a73bc64f2a5539ce026943c9cdf0a24a0a41bf88de06fa47ac06311e939b620e82049cbf11bcb514e5989ca50e249ec07912793956ad1931d2461393e222872f04c24a92725c6352ac939160c282089c730cc40c392ec9c6b24fc4a5924f248622bc10895d705f24c22717c4170c8a213c92b81f72ab249a2715c63d02c6105c0fb4e2784ba4e3a711c65708861ffa075c4870ca203aa3f8d24f2486083c1bb87f09b83190c6e04e1f81c6545a70dc0e527cd385e0cb922c9c2b1e941c94e0d8ace1992704c3f707d60b8a702c3a308a5380610894f90261253e05b8031129d37ee0cc820e9beb198c99088f90e3a493c9bf8df381e608426f7c661263a1fc26f5c4412a0537961fe83ed04620b8a6f0c30f062602f4aa94ddd883e54bc1b24dd9883e0f44118952f2ab9375632281f89b7b10fc2228ce302222dec07b8dbd209120e60978839249e08426e8c651040d370606681f88f431e849eb4dbd9b7a0c841918b7a9b7b4ab46714db98d6a598a29fc0570a7d36c626996a48c2f4b0c97d861692131394484490b80761aac23f490380d205340ea81bc89ef07ac0f684f692031c0c40fc6e10e611f3e1a6822c84b30dcc12c47c38a4e1c6a2a3c06f0229123e355803b1201009e3e7802700da135cb0f96a08343039c38d409b815a02bc0f282ba804f009c6d4848f01363aac75785431cda384204dc48f2cee151c04d874f1ec1026e0338e110112026cb3b848f0a8e0fe4035840300ce0c3403480512c3e3adc0f481ed103e5a3c3e18095131a048c29880f105be3d1c28090e70d3a068240fc46701123adc25784b31e8e3bbc74186b7269214c410c94150b7637cc43994371ca91f0eb478095020a2d422a3c0672c9d123eb0f96770136538c75b840307f2595440f8547117e01ac033830d0f86123c74f47c380ce3842247c06b26063a6ca3d82f5012a2d4204dd4e30f9e138c274961f01363d947bc848f0a8639b4717448f80ce598204dceb708060fe424787c305be22fc0358067061a026a3e1c097120622fa04dc0891d6e0b7c45f898d2d66026c0338b390e9e1f0a247d36109560224481848f03d207b4078850112161a740d0905a92171d3c7a341a180760682247cecd1e1600ec2474903826a59c4b274901a8860d34a3c47c38f863c4a421c6d500ca1ce49b3481f82764f723e7c0271b51188e01d94ac8a8f045c9ee898c804f538c013448f81123adc0f481ed01e2140416f8ecd0d56068623e92b72675021e0438b1102c62c9a043c16b02ca2c2a013c07d01123adc20181e907f2068424784ab0a62396475984b7097a37047a185470012009c02280471b72393c7698f511eaa0c4c34f8e2300a6047c17c92df0c46021ca05882f105a3b9c97d88430dd224f4965822d10de170c1b7815d035239ea311c1c3038a59ba2a3c46f01123adcb5193dd1dce04dc16f86cb1c463b4c4818533805a499445844f7843e011c012448f9d66068475b848f2d1214cc017802d09ee207c16f90e68a675a2424781a11d6e14cc2a386231202151c23784912d460124b0e8f468c470684247853308de188cb5180491f4e3c2a311c1a1091e5a24299854701123adc311881f1efe1d1478946239e163b9c31180571e16388c08f87cf0115207e35b94b48f9f3c2cb16881e8a8f3adc6ea80890012014403c807326e6242c16f81171dc61f3c7694533ad12) (ReplayFast.packedGroup 6 0x498e16c84088307107c0c180e90401419649f92431d1d412e877904905fa4432820d03f1b6e0a7c6e24fb1848a09ccaf182712bb61b7403a8fb11912337c5ec807f074e065c7dc503f9b663c241518f18a057091413995e304e2576c36e80751f62201c2fa96c29f630c8c7d88c9f2c7a4104a95837720c93ec607c8fb12a560a8c83047b78462107c20b87b71d360d8c3b6815924d24a7493847b78c8a105c1fe8de525021c3cb0e476380d206da13cc3fd05c103067b887b7083e09e43b1826308ae33ac55e8ac1022e030407b8e112d1d09e63db82310ec6107c22b8ceb04f20b0c36e92dd00e203dc191904884f3107c22b8d470f6e08c43b18ceb022e01ac13c8c01018203dc0cb903f2cde06da13cc76300d609e43db841f08ae351c6758117018203dc82b904b06ee076c81f47b78ec6107c22b8ceb1582045c654831b1d42440c74f87b70662102481583930dce09d40389262a057440c3db833100ea09d436e910b05320a8c86f8fc5047a51f4b3947b7848a09cc9e086dd0546442a3b1c41f08ae33ac55e8ac1205608c415c82bb0f6e351c1988391071e3a6c1b186d92cde01a43b186af007e009434a81ed2b551ede20f845719d61edc815541d807a02b23dbc2310576045c37d8d67064615e488190ef22120dd42c7910f0f6e3764a4e852f250140ae20f84571582045c654831b20563a848818e9f21de351c1458331071e3f140349673035655627f0cfe11fd13d0e3278f42a0d341a4a0e8ffead7f5afc66f56c58b4218bab61ccdf1a0a3424b60c4391d1e069c9cc56bf9abe5af621a9690ad775aec146828b1f9d5aee87c82a31f855ae66448c9f198a10bcb484849882e2124938435586aa1022b5bc88f10995076033941cace7107c03480ab047a59ca3a9c7531a8d5ace19887a507215abe6758725101a594ab56c03d05c15a9e08b83091c0207b4013898d004a1c3c07696a6aab3107c204955902fe4db2924c2cd061a4a94079871d24915aae11f8ddcad5355e4af187fcad470c4c18686e32d4301ac45d5699a48a5762b47c3311d36107cac4877d2d1d09e60358278ad2f0b0c15d946180d65182b48c72526c24914aeb568fab561a543d4826507213dd62228f74ad1320348905687883e5084077835b05c15a164f683af14995a0607482e0acf7065c1c041878c9e061aa9bc451114a490ca9b56798c82142c3f44fe19fc20a0c81056518662562418487df2ca159de21383a5089d59d620792389f0f05647c343e785fe0f9c1be5673807e0d8ab38d671075e0e9464f567197ea0e8c5e3561fac3e114ab37c333029a0d8ab34c3fd06d5598620887e6acbf1ec4401565d81f24162b2dc195041d594e39b915eaca30cc418484410fc23cb2b27c78303020da2b26c32b24713dd6397872d1ee9592607c87ea907315d441c5645aa3e3222b20c8b51e2d58fe0bf8362ac7b03dc644563984ba0e42b1ac427287158b67bf8958aa0b493c92187ef2a0a083ab15c6150c4a14f2b14c225282d55962169564a5d7575c9758210ac473b147638308ac3f229492793f8ac3b031c3f49617a53a3752afcc7a5032a0e4aae8d257109e19146ea87e9018e1c3ca4155938c26564aad8c32b082248e2ad5c7e105a21022ac4c41f047e1e041b25565927e252c3f88f7eaac3019c057555f81ee30daa76d4ed24e155762499130aab3107c2048363047a4db2aa9c23f0f020da2942d24f2a3d1fae942885e8c1f1c3c3f545d1aaa6124c30785d0aaa715942498550aa6b19143f45503a4ae1fa2700c1eb066649ca443c645082e540c0fb475381ee0c8c218841f0ad61c9c9958e01110e217c03e82c5107a221448f812f060a031c1228247195208c417482bf0e1e1bb43a9552fa142428c2a090a8aa57417caed9178aa3f03dc21a8210aa1f412caed90f0aa074a7493454f380ea09d2a78c17503060092a77c613041153b69418450a70710849c154e3803e0432a6dc70305c552d620f83fd06aa0b82a59d309295b2294a55d24f26554f9633c93e4a7fb01149fe54a3818e3752a4fc1a7182d52761fe83ef06c9526e0b880249ab72fd40cc8d5aa92f18f43f4547b866a1daaa3cc2692715206e40d8e7e926700ac0e582a31265516e19a877d0c39510e320864518dd50f61959438a6331e8c98c4d959e4e3652a1dc411085650e62289437914a50c69278f16a82f0ccc01254158f021f6a7bac41f24e64a3c19a86949e173dd40448f0a910f4cac21a88869f0f1db41b547af8f5e3e1aa05c30f27ce0c4a9ebc42927ad4fe62158f16a7cf01c445d53dda506114a9eccceb19520c6c8248ca919d6351caed902b848e0c6c877502781f2414208ed0272056442408e9048818303048d39280a7af109c66f53c3824e40aa9b9c33508114d8607b82109e973d2c1b55339822203e482452b7ad264cb27d1d25108953e5600d81bc90770c9418f8c8881134adc04483d107a60eec6548c011a8e0ca403f93c30fae4dca044d2b7011104ce38a915a81130f441e983bb195230046a3832900fe4f0c1e98c0107a232a403f83290fba11140448d6f1f2a31749b08853107a3e8a044c2cd088a0f4c60083d1195201fc194841f0fba1c542ba808924e60d4c17480c7026620ec4278dd5267231729e1cceb048e4f067e2936721dd4dce1e88ca90e1e02241948abd1582))) (q (ReplayFast.packedGroup 6 0x18046cf574583320742ba1c3c507215d0607c961aae7f35f41d58c1aae7b48e468e565f8886597ab9dc6db0d295ce642d8210ae6f0fb41c9445987ae1162b9ad2511ea957b637d82c0877b110412e83bd2e6a21844ab87ef2bae1e1c38e95ecae6b0ef421c96e3041e5cce07981952e535ca46f5573188861e9440387feae5f0f14890572d8862223c927837d04165cae12280f306195ca61fe8e26ad8f5b1c4285727873a357ab92c6011ae95c3620b970cae470cdc7135721885e1c949bd55838866560ab8fc15d02ce2072b8ec4391e2d5c5635c9714ae3709a41864047859a4a2c17180472e331acc121477b8ef61662b8bc60118e95c5602082429093493c921950507fa4baa1f2c2cd2536254442d92ea860b01fc0b0884886030c141f28300ae270b9c162887e87d3105c322885b10c2495c3f492690e1e0d1417382c507d15c4635982e4ae1f1c3c29c505f822e03e4088905eae1b213c92b9271069649a2b85c4850d811dfe3bf877b1f4d4f9e36e93e6ae130d349345707993e5c1694d885b2d955c0e209863f02d607daabfc64502d655fab80c8a72dff109c227529b882e1914427925725354bae21c92eaadfb214442b888d12960d3c3f482270e1e0b8ab7dcf0b253a3c9a7aac4311ea94a6e6ea929b0fd15be60279472adef069c1c0957b041d5bd6b7a8d130752351ab7ac39f07463472b79c43d08b15bc6006801501550116023804506c55bbe0908fc4addb30040cb8d46add710b4ab84fa78e5a3e9ab74c00903155b9e1b3804b06c958fe189830f00e24dc211bc2372c7d5b9621c820e8fe310e43f856e388720842312c64d0a7a18942e056e1a86e112ab41c1952d055b7eb6888a4adbb06ec84e5671ace2351c60083a719515b6e1d3909c86f30de449f56d98446088418756d7aaf60df2b6ac10d2c255b4e19887810efa3cb23ccc7e10f314aae391856b25555b4692796ca86f3490c1bc96cf8e3a575a1bcc431249e490c108837901e6226c1628312ad9b3f0c03a830cad9710c478b437988661fbc1bc820ea6e71f7c9b94fc386260c3437188ba9f833f3c7e182831f815b2642e96c79096074293dc76d02b249ea572cae515d20092b61c1e924fa194457456bf927e1fa2b5dc1131a11541621c9504a673045c99c55c78886571ab5cc3630d7a0d9a931d263049d5abe43083e8839b217442581ccad4f0aec161806b25b956d601f818a907303dc41c424f885a1142126c24f049a56d2b47c06701555a1e9378450ad0349bc9345673885e10dc6af55b7904e255a7f2c29922fd3f667f28fd905323f9aabbd6bb1f8e43c41479118aab34a0c22755518b1e4522a87c2cd05c54e6e2ba8323086e55428b8c63f2735459e8d3800926e93fbe195832919513f6e7ed91712aee3fba7edcfdb051e0a6c8b3547d8c7e103c9cdc16303ed498e92893609fc7019c035830c907706bcadb431b907632a418d8cea86a7107c1a992629fb73f6c1418fe2a55f107c11e9680a5331a1c3468730a0570044011818a9f631b8c3994943848e543a3a9c787032a4e6a044c08907a21d4a060d2351add022604480c1087a3dc42208d4707ee0fd420f875304623a6c1b182e30eda1c3c4a18c01265a216c92b87831aea18f43f147539ee20224060843d088a1d4c6544f0b882e37023a9c80d06524442060c75307a2045c04480c1087e1fb419f87531e163dc467580f70886351c6549559048e3ec40598fc32bb63eba7d8c3d30ea73dc404480c1087e33ac2218752928706040bd89431aea317442b863d082e252c3f340c19ee20304708d6af1af9250e0ac817b18ba1ede20b927081830f34044843b07ee0fd420f80c1128608c474d82e30d6a02d43e387b7058601ac96e86830e3648d463e96bd186d250e044843b01824d9c05a902b1f6115e62cd879d0efa51ea060c08907ea03041188e9b12860aea060c08908765ae4b5f8329016a440c8778375051a443c3dd910a81133dc419f811701824a640448e1128fa1fb4785857907764abc6a345799ace045c2bc830b2c7b163481352af873609141668313263201c46bc843101e61f740d3821110ba224c1be832d255e49ca708c0891ee24a6455e8ac1018251f43ee8e1104d25a9a708d2991ee20304044947d0fba2b046a384312c7a1c7418580f90ad63c5c42d885f109e20942a984f31ade48d462e841724e238440ac95531ee958f608b8f7101824a6404482cd062601c40798d470862107c108885b26e24d54940928b05c23174a05823f246a4172a3ed29927b33dc44c6c1131af902267b89299158203041668117131a4a94186871d01e658f43ee808927b20eec6b3858d1a8e15e42188f1710be20942a984f31ade5a1ca3e8eaf1ee959be079924c931b3dc494c8ac101820b3408b92a5061a1c74079963d0fba4f64037856b1d3e351c2188f1710b6217c42788250aa613cc6b7923518ba51f46ea8f75018e2632b1ed2491af94e6621c93992bad5876880837522415746391915eaab3020c03f8d670c123002804c4af20114a661e69298a8fb0024009841f047e0b8c170871901e14f66166841f0fba04349579371003e0b8411f8f74a49310e49245355882e574294cd42901813a7e198838e81833dc406083cd07a233ac654831b01ee107c08b8ea127b23a7c82483310772102460093552531) (q (ReplayFast.packedGroup 6 0x59f6118967c9ba303946e8579f88565e76331885904215e6e1448e8aaf3310acb015797875e0e9459d579591a219927cac0131f294bae921924f059a110497557938c9e39eabc8d703116a3d52bc7c1a704255e361f587feaf1710d46fd577385ce012cab45535882e213c92b8dd52a6a031cbb9578983325b246fd5787abb24a5e94b8f26af0b4a5c3f45783881a3daabc0c1af04d20e52bbec19720854bb61a0811725d9527e0be82089ab7527c6ad4e278862389aa4ac06729295de61e2825d05d637aaba4c6090b1941ae249906aadeb48d4bbe549f832e527a7f7d6f5193e32541ce8ca882f303a40bc820086830d0413d83051fde4442182c3052e5b10fcba457238016002408656f7808202aab70c2250042005c0dc8398aaab0cbca10c4312ded4d861ea80b4a0d306acb914943a4c23a3a446c715273520e63c195548bff069cac14305811217fc0898d3d198a0ca41828d7d081a10ac1d496e08c1f108ca104351832e5cb2182c305083a044c2ff8cc50652022469e84150c1e39b491a955b29f6367c6cc8d091abe4f743bb8839065e0e7c45180c7128a080444683508c1f044c182841d03d217fc6628329011234f408b8c1b00fe0eb44a182cd087a3ca47f98409065a183c6cf8e451fc602aa4a1c0891a7a331460d83ad00fe045c684843501ee250c1e090689287022469e83ad1abe4d841978197048e5b5a182c1130bfe0c141ec841b198a022469e955b29f634246af80f7073e250a182c113011234f42ff8cc518fa106c60d83ad060a065ca9e8d5e9c8b193c21180e91c895d863878f64ae8f065c857573f84125324170573d886e4d82b97c1612ec15c2e973855e9e47110442441cd839a083a2ffc5ff2e165cbc22380891a7a5cfc195840d1e463a0cba3572f81125c2c69e972f1abe17fc1958453114e495c7418d9f114a493c9968f55183617ac6d0570b8bfe111c044832b2e161044b9e570b8bfe5c261959762a5db48d497656d584324fbc12a567b914a591692196eaac2b10443f454e385de0df29a2c6e52689389e42e88931c4d4f7621884391abd389e19783a12cf526361e28e2686a305641a847f78e6e1baa3a9c5f10b1d17fe9be898c8ba3495c79345998882097421c8e270ea60e421a0d645068232a4613840f1ed50fa61d593dd1d990d06b2283e9068217447b881170bfe022468e8c5d15822af4b6f8d472eba35bc6ba96150fee1dfca7196cb1f4e216c2cc83ed25355856218832f088a4c649528d79048a3d540d3885b10ba5c34449837c86ff0cbc21396ff2c2a0dfa931c23324c5538e11a86f90e325c2a2e8c3e9068259142e85301803a005cb6a45ff888a0b3412e8deb2ed21e941e29743072a089403794e30bfd174698085d0addb4944b7f45d198ba19140448d1d01f22af45608445022e17443fe85ff1a8e5bb4b65885b109e5c0cb9245ff888a0b3412e8deb078a5d0c1ca83ed067201bc7d39371046a0b822e8c7870c8a022468e83150f4a35e46a396ed1eaa069c42d885f10ba213c41288232e0617446ba85ff1acd557e12182e487d35914aaf964501120fa4669943d9a3a417e21a905e87d30fa4bbc842b081650f2b83d70d10b549c6b849270a673193429e97070a750fa6b22955f07d20cac99c577f85c21c0c942c6b90e350fa6b228ceb086a022468e8413250a375493880c707d24d82bbec56b0b164142aafcc5d2abe49562089254addb351c21896ed1802082c45a8eccaef31914b22975d1aea5de4766860118015de66759285a50a2132b83c4830b195916b22834108365dd4613977d2e0d5dde20d977a87030e841c05645aeee309c322841b0682022464a843f100e116cb2283d910b65de45e3577d88360d04bbdc8072a795de64278eccaeef0d04bbac41b08b15dce38782e4adf705642e056df882e5bea931c0ed05c1116621f880708b10d061a08113198a498cb6f573981e63de2b6fcc7d1afa022469e84132e72357c1ce96df2dfd5ce66be842b011234f420982cd1bd603ccbb9970d2e715dce6be842b2ee55bf694d88a6a4c7044c1a08cc5011234f420d8c7d059a4a4c60d816124c6357c19783a12df95c76927971c87cb10f420d83e4aee750dc227577188724adabb7c33907215db612e976b88824922bb4c25d08824a92944c42d2511167e2cf876aaecf5d5c3f9575b8b1a4522baac74b22a54fd69fa82b8ac831f7c19d8408ab5f1a243478730aa6f006c00680f0a553493c92192eaa4c7106c21e95ae8c1f1ddc31e816525510d061a08cc52d7a32221a0c3410856183c684905fa86e3e3a307c341085602243078c3719a6103c322975917b20f6c20784470112334c406975b2eaa4482307c3410856022418f860f1886103c931460f868210ac206831f2a6d0d060898d7d18fa342421a83232c82022469e83d70836342421a8f1710b6417c92b84130c8a49c41a0834b0c1d5d9639295ccaba70f1420d95d2aec7103491c576182ca31d2bafc4151e4d5d76b81929d1d055d6e2169276aeaf105cbab575987565564766575792a225647bfd70d1efd5c4e10f822105750d0620a884f1baa49c406383412e255d56b8688a68abf13cc2af8552aea71c8c3938d08aea308cc07682e4ae9f00f407847338cf21ccaba6c19b2b055d2e19b8392adfb104c32296fd24e15d2620d845cae8f) (ReplayFast.packedGroup 6 0x94c74493410fba019436a8e8b27924d943678e9305da0dbc0e085c30bb23e42771c2b5054e0ac412a8f1904f6511439c8f371dea094ca458e888bc31d047c642538fc21f74030948d06e61b3c3618253303e3e4212ad44526821ce415882a704f60fec200982d0bc20e3c7718e6f0d964a9c73c8e0f30663a541ba93c904aa3a0417b84d729d23a32c19c7dd072e3a040328e8b26ca1b3c17685c30bb23a32953c6cb0fc21f74030948d2766095c3678f3d1e820bb4c154ee3854e3a722f0c27b054e0ac4a22982d1dc6244c96185e10d861b2cc1d98208bc309ec15382b1288a60b439c87df0fba60dc9538e6f04ae5064176836f038260cc37285e10f6560ce9a0827b0e721b3ca0c836f04ae0bb43ef87dd30661ecc36f8ebcb0671f843ee85c3093a60e20e0c36f05623a9413d94450e724d040478e3b29163dcc0e09364a54f60dc13d82a705625114c16934107f61004a458eed093a170cc1992a7307f0e44c1f52a78fc21f74953583f83b606eac1ec5dd29f960ee20083fb054e0ac41cb839108de1f843ef821f304a1a5477486bd1dfa39fc72485dd120560e6c158f6cb06f0a9ca458ead00ca3a72c1acef100ca3d8ac19c7451df560c6370873ab05b1ce47708f0927c239d4c168f2506ea4f24788948b89ae522ac16c7391e124f8473a87390fba0e5c2ef81db1e223a2c9e482ed06de176478f854d0a82387478a8139288d511615382b504f62444c168f191dc21b2ca228f210de21a749da8f0cb05f1d0c78886e11e3d60b648882a7056a09ec7718eb4b0571b7c39d58258fc21f7c10f846d0d7e1a52c0fc2ed0e753b8e02087e10fbe087cc0f846f28961afc34a86e10e961d143a78f9b1dc63e02a25c46f0fc21f7c10f98250d2a1b0c370944b30531d147a958278e8a3e6ac12c6b90d7a6094365874b1ded60963a594451f39607ec0f9821288a60947b787c91eed6096a2298091eae608e3e48f5eb0431b243658eecb03f01043f087df043e11b435f86950d861d2ca2284e3276a122c7ce85270e9e3e12c0ec7451ed9606e3a78f809e733ce4b2a8f32b0331a7434d8f56b02f1b5413e8e93302b4994311581380d6010415380aeb0234c8c317580f8cd652dac06c57130171c546da58098d3a12bc9c85807883a0802c02c34b1035600e7e0829b051e4372c00c6610a325bfab63c1632d8e45c2bffc72526415ff62bd80f72c0d5fee21593289eeb1f747ba57f988364a6abfbc0f90ad25e7abfac8ad11a224e2bf9c1630f6e5fc695f89388d53065c99683a12d9108be01b86a9045d4fae034803f27d55fbe1958b4c90eb3a4cb23883710e921c643893c8afdb019c056541180520a1ca084675805a19d2bf5c057050e022a9b2c6d526c95fa61768e8aafcf00ec117562dac5a1fba91bc42d246e093abf2c5770af62e1a182c30517255ba600a96e8aa67191420b9532afc7065c2188fde9e97107c1188f4aa57b191432e92bd24d15c3e47d884f24ae3754b4d80c72e1d22d63db88b5041d5f8676688b51bf55d36197974cafbf106ca2e57dd8db61282bedce830eee56e2becc41303ed5e3e0389630a9ab09cc138867929a95ace4578452ac230eecb5940db83d2036a834c4312f1d3d661e1906885ab0b547ac54438c6e510a71cc4211c711f3e01b87ce8b3f104cb08433b8676167abebc403004e1c3c1f882e6adb300b48734df5887237d2a23c06f288d3786b6c8de0833b016c0ce558f8822563a9bdc43326f555b6211956ca8d30654a34484780ca211a6dac6371b695f4620797d0ac8307acb2046af8d5e5aaa71ac4291c694c7e98f8660afab17749e157d386ca16fc1b155038822540ab27c3d32c9d5f46aac81f8a8ff05c4a3f57cf8b720d9abe6c42b1bf55f2e4278dd5018e107c17383fd1c5d5f267178dd507fa4902bd2c2f92dc54f0e03b84a6a2d345a433151ad8dd21a52824c84d109e493c47d82110246198a7d7d0492f4a3ebc0959050a357470425891c6a3234f0c244517d8cf2129a369d1911fda45f48d686d323555f1e1fa83eb06c95f16332851908a540c62879030af871e0c2e057c182a2062abdbc21f2f6d3f6e7ed83591e3236cc1478ee0a08310b4990503fa08240fabdfc41926d15ef61fe83312815061e210818683a702040e95041a0820a741508f36af7720a4b7157b9881e07e2bdbc22305c5093e208824eaf6b1c3c013547f8b3a51fabd9c6af0d660d929bcc6b109190e0e219937907055ec62169686af5f18e431a863318d54f0e02793c2af5b18d43198ade9f8b3eb47e256c58666100419a96c4af571084b14836706ca087ca7857a9832a3f7ab77c21f2ddd5e9e414820c81c30384012547f866651fa8f4d1e904195e96824811f02463f32b77c2210571526e35b8486a8a300fca4d80b0a5bf0ccc1b547ad88861eb4bb75173834e3f7a8b5c06d008202ba8b4c859041d412682496ef22113f7e8f4820e86b30d6496f4fdd8fba0cc4a284fd99fbe45a47ee828305363f628b4cfdf05460a347ec4fdd9fba0a3c8b44fdf9fbe45ac13f82971fb145ae8c182811ff53f7e8b9916b05163f7a9e1c41f009201347a54fad9f5a40c40928fcc9f5b04a40958fac9f8b44249e18fc4af471a142d04e9f80de01c474f541784fe437a947d28f282e1022bd0c06d028543f617c82f521f95a1e20896872cc1))))) (q (q (q (ReplayFast.packedGroup 6 0xe5cc1286e704ce099413087e10fbe1afc236935d04f63a8425b86c912224d04b3385c3122e20c40008dd78a823af2000c0591cf200a40158e03032a377c00081c3037a375c0a694af1cad377e08b811f1bda377ca5781d91cad380e7058e0311ea376a705ce0b11ea52bc7c44e79811a022c0e181cb0392045c092811f1bae37b4705d4af1d0937b67ca81bd021e05347054dd79bae4c146ed46f785660e5c3f087df0d7e11b49ae82a51e121d1479e439785660a9413d86f7072e3cac79f82311cf10e5e37b84b70d9209ec6f6802f072e072cc04891312224b0c9a089011e76599c31d95a69cf31af43ef87850b463946c048e25a56224026f6c6f71eae1af41598f0d0fbe1f743a58f4f0e8a3d4c94c96628def3aa413d86f7096e016401789011e761694a0789171062022c2db8ea1024a13cc31d889f11921d2c28b46f78d3612dca0642b39d3a0acc0e086f70fae373a3e5c4af1cfd1cee3f0874f0e96370c3e18dc685673d0437b82b310e64b0c6f687cb1e8237b4c0c8f4105661ce4488827b29761cea6f6cf410e7612dc159873912221bdc13d87d11bda503c7904ded8dee3d04159873912221cec25b87d11e8209ec9c8869b0e9e1fdc7c247cb8fbe0d7435e87850b461f2c7af89018d3a12f49e8473b9e821cecc1287f712021d3cc1749019e2a3d8c37092a68e770acc43c883110e64b0c7a0827b0e76240425f84bd1e9124064808f0d0e9e3d22480c0570fba00bc79d808b0aea3c547b187450e963e044808f7c8e771bdc3e882b30e72244443c883100ae3d04365873b0956133c78894110e9637c416f8f688e77606413d8e791e1a3d1439d98288567015c7a0827b056612ac25f84bd096e37b478687f71e2937b673786cf1bda1fdc7a2873b1ea537b67c08f6329d238b23fbc04f080a0fcca5f447f8d321a6c7ce8f851d923dba159cf410dee09ec15987f70f963d7c017847e8fef3d0415987f7270e015c13d86f71e820acc75089171062504448893410d9e39bc365941906de14fc1768f531c4a37b405e8f5b276639f4037973b1e8a4d949ed85c3022e4f34045802b1ca15cee3f087dd30613d6e7a987e10fba60ac7ad53879e820acc75087f7122e20c429f802f06465faa3fbd81904f6537a23fc69d0fbe0d7435e87850b4611fc95894de85673a8402b8f4104f61b3c159981b1e8214fc1769386856709ec02b86cf304a013c7a086f705661d2c3fb86df2cae3e6a3fbc74b00ae1b3cc12973b0dc21fdab9dd8250dd63b247cd47f7b04a14fc17687dd0fed1cee3f0840507f61f7437094e9061a1ceaa5fd4af2cae0b9a7a0c6f705661f5c7cc45e1b04a3c643708f911e8237dc16f85e09e8360943708f911e3210141f980c705ce3b24792c7471ef51bde37b8f411d691bde37a821f0d665114a5f86f70fc21f7cc1286951e4a592e3e98f769e4b0fec200964b09621f041c88f250df62a4c1ba87d31e093c967808f25080a0fec37d948b061e3e9417b8a56ac971f4c7af54bf9e8207046e287d31b9d51163f087df08de5cea37bc6f71e5660947a086f51e6d1bde0e082c1038236dca228f2f09623b9420283fb0fba087c3598f09297e1bdc36b830f1e7a0bdca72c72319e952fe7848ee50fc210143ef83fb0fba1a54a45830f1e7a0bdc3918a60a9171f7494c54458fc21f7c10f846f1e823cdc359973a9e83070437682c09def1b2c02b8911122e1ce49a08831279212740cd892a9d235f3ca5c4e79897a1bc2738c50f08f939967788ee91dda3b2477b4e5380ae2462724c7e11c7f1f7440f45d98dca1762495c4bd297d211e02b846f0fc21f7c3ee821f304a1a5434b88471256176412c8e9492571f7c3ee892a908f1f7c3ee8847125717647cb48478fbe1f7425e8f5b0bb3176c3d943978d3a539212ac37b0b9260e2129cf5f0962373a0e0c2a70562070412985d9108e0e5c495982508020fec1c787bd0f4e0954794492ba91612bca2242558fbe1f743d987bd0dbe0952423c5d904a6070425582b1054e09ec1f983fb0fba592c4238f3912563ddc688c66f08ae2032495c4af1d51211e31086270bc6010435f94b909164ed42d185bb0c1e211c7a08f011d2a39944738faa908f0fcc200836730420fec1c7892b1dca39e47978e4d1e7e0dec2e48149108e34440b08c4e925760844958e711dda392477e83770b920d2c688492b86ea394c7488e3f1d021a6c1a5875b12564f22729d3e110ee23c4c1f85c91ede239c729583f86ea4e8468887970ee2398ac1cc2f719b9592e129964b307160ee35f8e72b0733ac4c1bc74f1d41592e03682532c963a843a28ebc8bb30704255983d0bb160cec148f0cb05b3c54953c7451f01176615382b10382094c13d84ab00824a9cc1694b9275e177c2dd85d8b05b3aa4c0fc4af1d594a9e1fd8401254e60fa79ccf39096612e47a24f399ec612bc7a445d9b04212ac020840507e61afca5c848b276a168c07382e70e1e5954c0f84b31f12176479c98351de2395c7c283750eb650641a5892ab03f3c443a78f62a54f4a9ca45c7bd1eed4a9e25584af09664a9cc1294458f7a3d7a953c6df0cf210141f987bd04aa3c3478a96551dc7243417345d98d321a6cc0c8f852caa3e7212ac7451f51094e15a8eb483830ad412a81c11dc63d9a0e0c255056a09eca22873905623cdc1538ef51e32) (q (ReplayFast.packedGroup 6 0x12ca5245b98fba19bc40687d70b71176603c8eb48b730fcc1fd845680f3139c03c45458e2a265a129ccb50e4a320a03cc0010d66502475e84050a8a0004359940907f601e436e830f04a601dc7508e9d05ee5e3c64182871d39151600086b3281216e2129c6b30002094c27594090a8a04e42dccebd0a9a384a2a2c00104a613aca66425389ce36cc3598077000210141fd9409262a37246d7830f05ee320c1428252893f10141f9849e86e71bcc34a42539b6e1f546e741578fc21c6a03cc00129cd01de0ab807700025be425594b926a60dca03bc15700ee592c0ab80790fa6094a29ac62b0c3214dc16f853486e70fcc20087832d61055e0ab8eb484ab4d3c6e184b71ec5055e03c8157096e36aa0abc0771d5901e603b84ab000210141f9804100f20954b8c96f904861ae40ab8f671e720dcc059849f82760b9a1b9c06b00d23a0477680671c520fec200809306e5055e00082552df20104b8c807900ce01a403580770956055c24f813b01663aa41fd8405061a12bc78c8e311dea0bd40f285d882af3ce40ab425580ee01e412a83fb080a019c035830d0fba1cdc2dc8f631c5215147b645b987f6101418687dd0e6e16e471685411c6d16e63ee87370a9a150c7c0425580ee12ac000840507e616e4059813b1d5a09542578ea92caa0b9a12ac07700f2019c035806900023ab41fd8405061a00643f087df0c42189c10f82551d1239d435986950db21b5c2f187d90bc1095675687e10fbe087c12a8ef51c321acc34a86d70a9a3bea12acead07f6101418687e10fbe18842008627043e1b9c7188e1d0d661a5436c86d70732178c71d82551c6d1b9e75687e10fbe087c75a86b30d2a1b5c2a68ebc8b730fec03c806700d201ac00c80770fc210143ef8401043e024c2dc8e291dda3a043738f670d661a541868f110db20bd41cc8f7306f603e45a646e780f201a403b8e8100d63bb40338e29012600041fd840106e70dcc0f28f2e86e70e6c1468373071e03e459d45b980f2070c19f806900d616e42578729073621c43c483f308021b9c73e487187e6100477486e783c21b9a3c4c373051a21c2394c3f3080207940f08f2b0dcf4ed41b345b980f20fec033862100d201ac03b8001080a189c18685b91d6a1b6436b85e307a6178478f854d1c3917861fd840107321784746854d1c1d17863738e191c42178471d46e78dce3b947808efb0b920ddc17c8cdc8dcf153479e8fa50bc30a142e494688bb33a2477a83fb0802534479b45b980f200643f087df043e08fc34a4079808201dc00080790cfe090c25580b107e610042ec87c90f9a3e64c0f846d1d51096e7b381579e9a12b47bd40798956000402080b107e6100403c85b92df101e600084ab008202bc03c801b043e56640008041095602c43158405015e01e40ab81e528061f841f98619080214dc24f96b90e360b9a0abd6a50272031203cc001008212ac2008627043e055c01240778956096c03c8001008201b4058916b08de1014315821f00ee36c409c80c5004a127ca3f9434893f000420283f304861ae41734157a75a500c0ab407780ee3aa4255807704b601e424f98250dc2099cc1645b9a76a176224fc00122d63c3420283f31e9a609497f86e101ce3e4478c82e72caa3c9212dc0771e1a096c7a6847f9e1a178212dc077095612fc12d86ef08de124400087e10c56101c3108619043e11fc35f96f9304a52e46ef9345067e1b842d1849f0dce3e047d285b91f421d6c3bc89230e72128e9d984a31d191b9e35f873d0e8a1b9a24fce650e7a3bea23fce493065096e03b84910956096cc11981884b70004b7c94b90f0611fa03cc0771b7660943708dc909563c346e287431b861afc20283f31d923b8a03bc46f0fc2101431587df080e18841fd86190fba100410f84651e821a7425e80791bbe4d1434a86c30dc2372c028807700e601b424f8da707320c5c6d28daf1b9a37241bd82fd04323374670825b0e521e249f74dcb9e8212f410f80791bbe12ac25c8dcb1b5e1f7c3f0846f0d2a1b8431086190c56101c9a28dcd1b8600041fd84010946369c1cc837b0def37246d7840507f60c3c6d982890ded372e10f87df0fc211bc34a86c31bbe0004202862b0802189c020916b01624eb4a0181e502ae0094acc80c5027250d478a8ef11d0a395c79985c305124e822ecd40303ca0d9a03ccf41097a12ac35e86b90cf21a7423283fb08024e74a42805100ee01e40368da71b5e371c6e58da50d9639246e486ff05fa3d5c6e687c5071e17627abc2190eb60dec33b887b04b53d067868eb49e43101431584010c4e04e409d80c5004a51449d681569e1b087c35994448def0bdc63f45d98fbe1f742ec42b3a7e258bc49e400185660aa400086f71ece3c441cb981c9c1701540e4892a8def087c1598ddf0d721ba415486f71e323c6c3f087dd0e7a1cc478f46f7843e0acc6ef86b90dd21f843ee8e0b0ded39e69588e7e9c171d2c3a287311f35380e3ad98049bdb1d3c7884ddf8fc21f7c23791ac83831f7439840018382000415982a91b8a36cc3f087dd0e8a508c6e447c3a97216ecbe7400180021bde15982a91d690e5e3f087dd28450006159827b0fc21f7c36484b7072e11b435f935d00021f849de82670dce1d147c087c31f351b9e3f08f1b0f863c52133c74f0e863c7a000c6f70566) (ReplayFast.packedGroup 6 0x100479e82a308f221bc159838f1d1a3bec64c8377108d11e637486e51df6394c7d2431783021cf40ab42fd80821c7403b8001080a0fecc0995611dda38a418b82fd01f22d421adc2f70a7d055e031835b1e8a3da416f8df11e2200d40ab8f67303a000416f8df1006a055c7b3869d1e2201dc0ef85011e7622dc96188371226591c714945f1dda0a24a6f42538f2a5faa0abcf1105be37c435c80770fc21f7c3ee821f02ae094c6df812508f23bb436e93150d2a15fc94c89af0e463db223cc1250fc21f7414380572fd620b439c86cf1eba3db2129cf1100ee000420283fb0fba13ac77794091dda3db41878253050a3ddc3ea8f2e86b701dc00087e10fbe087c2378f0d06b63d347c682df0d7237dc6ef86951e3200d477a86c30dc23e4417b83731b8a010403684d322d63c841214373850e049402b94992fd50d6e3f087dd103e087c1ad83731bbe1ae49dc84d312050dce75082891d390d6ec198077043e0d6c1b998270d72377ca2543738d3a01dc3628f1e86b701dc48992c306b63c6c16f8de7006a3cec28081de86b7244439c846f0fc218ac20386210c32087c3a28f9b0d72377c9a28efb09463e920c0c7e10a6a0d6c0318f631e1a13b47bd406380c611ea03cc7e10dae0702031c7e10fba375c7ae80790a6a077c0318f8d0e9a3c62031c0790a6a077c6eb840507e60604920806283031f8420283fb0fba1cc439b86e30619018e031800128be060423c8ee105420a7c6d783731dc911e60318001051e0a241468db31e120dce033813503ca5bda0c0cde70512378a031c07900c614d43f08181250a3d3a0c0c07900c63d240c087491e990606359807900c63d243f087df043e1cfc7a986d729161a52031c0790a6a01dc00087e10fbe087c0c080630d6611e42838373195911e603180790f11018e0c0806302b201e429a80010c32189c3c586bd0b8225cc3a48f850b5611e24b9cf7b1f26141c2d58cb68f1706043518063007201e429a846700ee00043f087df0fba087c4b98f7b0a0e290c51e8cbd08fa1c4434a88b30e7e1b0c39c8f91120e4d7436f8ef51f2e1e2c9e4497383021d240c0807909db1d2c78a418180f214d43f0818106b74a147be418180c601e429a818112e6265c68884ed0d4e16ac0ef8f8d06b636c2688c15900020fcc30c80c70a12082465b8c230b5605ac0b18f9319262f0c1e98da4932f018c4b980771dae602473c84ec92e71f243e68f991dae3e7c16f8e06830301e429a80770002344400080770ab6034e2fe85f91965018e03c853500ee0004069847b00c61424688406388f600044cb80d300f214d403b8da70002060403185e10d72078e7c6874f1e35018e00094c909da06040f185a312e617f4031497392e6371c7288f8c92e701dc16f8da312e637da276cf9d05be37fa0f1c69d0d4e3e4a0c0c5a30002532402584912e3206046d584ed03c636c416f86a71f3913b6a538077000218841fd87dd0802189c276948f196a2f043e085e3072632c464c81990f1e3a526d8c07703c60b7c6e38f1b00b200bc9e8812b2c7536ae03b80011b4f141c688c5fd195925ce712940e86e7290c1b947898fa63e2a069c0d308f701e475844798e2a32da12cc0351ce1077e3f0928481a7265c03c85350fc2034c283850903be1acc12c871b06b71acc03b80010fc21f7c10f835b0d2a1b5c2a08f9a86b713b451d42598096000435980770fc21f7c10f81e305be371c78d812b0a823e6c36b8695004628ec4b980e30c12062a0f1c6b30fc21c6c6fc41df8a12141c000807703be078c657847908f6018c3c48df71b460164c0489170b6e535a031c00100ee4fac3c48de91bee018c6ed41e38a0e14240ef80012992012c03c849100ee13bc0f081e32666062cb788d111bd237fc6fb8ddb0d4e018e03182590a820d6c6f1945f1bf9344616f81350a8638ca0f1c5090a0e000402581e30156019c1ad878985be3ae21adc5431ba5078e30c8e7a83bf0004a648079092201dc2f0835b0d723e746fc878909de078c0ef80e30319034e4cb80790a6a124403b80010c3232b465b80d3294e0d6c0f184ef031a39ec0ef40d3932e01e429a8001148601dc65694c9009612443f087df043e369c3bb8c930c06182465d8bc32fe6308c0698d1109dd034e3018cbb1486034c2b48b4081a70fcc30c80972f56034c1034da7932e000403c853529921f846d28f930e924a147ce4da59e7e000452187e10fbe0fec200821f0d661a5436e86d907223bf47d58375193534463598372932f34444cb87d71ccd344603c8e570a6a186431385c10d7a1f3472d87e10e921c6c72e499780f214d472b89971a221f247334d1180f2395c248807700021f843ef83f30802087c73183670f12090c00880410d2a13bc2a086d71cc1265e00083f30c32100431386b90d7a5ae472e8e630b82141c65b87771925240e6e382a11e3521c61b785c31205173e4898911122e4b0c9a088310d9200bc9e88e0b2cce11f42c984f30c76173a3c4ccaf0eee32420efc04106b6077cb78818e80f301e43eb80790e530fcc1fd87dd1a211b9e1c8828b26791766032891880f3176403c8f991f523d7c3738f9f0e963ca2373c69d00ee00043f087dd05be1ae438d8e071e52140401a847d116622dc39c88372c8e38f4a2f87371e0a0bb4bcd45d98bb216e43a28f288bc3))) (q (ReplayFast.packedGroup 6 0x1552362c3870d8a23ec42792571baa143cb4d46c588fe191433144ed88fe19143318387093e23ec27086c4870f127c2fe86d909da11fc1c386f715e51b66372849f0afe13b423f84170c8a07bc343802300320044238846d09d2139c30485fd0db219940c589e5133623ec6da92bd109e1c3c3b68dd51d9a031c53c853d1e96186430d8a45299e01fc379900689db1b9423f8387093e1914343801908e211b4bae84ed0afe173c33188fb109e495c3db8dd51c5649a4b4d8159018e1db4387853d0c32186c27484e70c1227047a589b9299e1bcc80391f9051e461a379c7d72aed13b623f849f0c8a1bcc33188f911f6213c92b87b71baa49a4b4d85a9113e141427646f78a6a2b7a379c49f082e191436c4535882e60321c3c3870a691b9e0ac87b68dcb11fc29ac46d224911fe24f84170c8a11fc29a86d98be2180c30485fd15fa27b457985930db119b6336866924f91b668b881630d33214447085ae8a6b191434c853526851a6632293430aae11b44278dd5018e495cb4d870f0a7213b4362462188321172276ce2b0c12277a23fc49f09da155c310869908fe191433088fb24ae5a6c236884f1baa031c38785390d8b17f456f46998aae17dc34c8ade88ff2bcc574864d08fd1886276849f0aae105c322846d2eba138447d86030c12198457485cf13da18848b846bd885a113a34cc64908fd188642b894b2d361c3ca4045cf93520224542450b8a1644a229ac417109e495cb3c8dd489db1424283847889d74a74b4d44e1909e495c3db85ab24d112a63b68159110d127e254849f158e105c346867f0e361c54c068f271d6e2b5c49f84e115b61324336915a89c3490caec8e8f14ae4bac54944c98fba195c93e44a9893e2b1c20b8ad30bda603456b44a38cde3b14270449f8c8a128c2ab849f0992138456b8661257a12a447d864d109e2b342d587b689c319bc333866b1d8e49f2264c5570c3612a456b866f1d8912a6322846d08e6198495e88fb0eda213c3db81590b561704566449f893e128e322846d08fe192456b970f0cc1127e24f8ad7070f19bc1c3449f8aae105c2368665257a23e447d876d249e213c92b87b71baa5a6c0ac80c70e1e1894566975d22e229c44eb85f507a62b4c7aa8a930662107c1b3447f88e211b4b07853708fb1c3c23dc0c708f3585cb4d438788da44ba1c2c5ab09010d7625e869d0b9d0c5e1c3838485fb1c0c38383128567014c09084bf0115096639c9341287e5062129c6a304b1034e14a8291223101de38187330e35018e02780011cbe534a000c00100c65be41f9840104a601dc26d87c280ef0acc06980771ef50ace129800100c65be41f9840109c24d4c748407781a60acc7c2869b00ed0ace06987c91f1501de12980d31e66018cc1280012df201dc1f984010eda0d9cc1d8f631e2a1d147c086e30dbe3bc42ec8f8884a7034c03186bf08da1f843ef825326ba0accc16806304a61f8423687df0d7e4d743eb8fa900c6013cb2b87d705661cf47cf42b380c6609412986dd1d69094e06980630fee094c3ec8f7a84a71f14069800100c61fdc7c496f906ba3e143ad8ef10d7e178472b8f15304a1b0c19f80770d360a24a6f89131222245c4928739268220c43bc8e6f2766168c7168e8529724d240ee84c91b863d8cc1a802b2cce022c0abc5c3022e511a069c06300025be402783f30802155c069815709c64ed42dd92ff06ce079405880b300ce039c0a041e3882e4a1cb4d41df899a50d20abc0630d7e4d2406941279b9a0dd437b40d381a6018cc12812708fe3d9c78886d70e8e3db2093c0d31bda018cc1286e104cd034e3f0806308da1f7c35f80d326ba609436e826703c5034e03198250d7e034c6d9873b0e8e371436b8dc881a7055c03180770002049c3a7874703be3e44159856709c2034ca5c41df80c6609436180770fba1b5c7c68ef505be37dc01482fc824f049c02c815700c6609400096f900ee1f7478d8ee105be379c01481df1e32099c129808b105a1ce4bf4873683bf1b5c0ef42fda7520dca093c1570256049c78d82df1bcd0ace78f82871df5094e03e8405080e0fec81f82a11fb5078e2a08f9082af018c0ab874908fd055e0ab874d1e22077e2a08f1e82af018cc1286d7306e3ad2031c4a300c61ba4254406383be128c786806302ae01dc3a48f4d1e323bd401786a30a0e04ac129847c83bf128c786815708f2078a031c06305663c3478881570aae14d43a681df1ed10ace0ab806305663d9c23c87491ed10ace15982fd062e11e43f08e3f1f3511e60ab85570a6a077a18bc74302ad0bf6159846f02ae155c29a80770fc210143ef83fb043e3e347a68dc505be1ae46fb8ddf0d2a3c642848ef50dc23e4418782f709ae33ba159ceb50e92055a0c0c1e50161055e031818102ae1c3c159831705fa3d9c6e28ea10e8211e217ec0010d663c346df84eb2812127c17e8f6c862f0acc0c08063062e3d9c23d87d51eed11ee031847b0de6018c0ab87e10fba3c443a087311ed911ee79786b300ee00043f087df043e11ec34a8f11053a28ea23dcf2f07f6100436c86dd1ee61b9c77643179e820ace18b8181056611ec251c0631d5911ee23c8e491b9111e626994251d790ace0c082b302ae018c3a58f1085670c5c1598e490fae3ea2159c3170302055c34c8e49099e1bb403b800107f6) (q (ReplayFast.packedGroup 6 0x63c2f884ab0ca21dcc3e487d70fa61ef407a868d0cfe094c57e871b0681094e3188661055623e210bc7730c1217c425585a30f921f5c3e987bd004600442368217225216ac842902b031e19441a08ae2842f1dbc3b986090956168c3e987bd01ea18c430c861308de118c2368217224e44cc8a885ab0b4a1b44841902b03fa1944b61903312be094c4598661120e23e4380889e842f18242f884ab0b461f5c3de80f50c621864309846d071a085c889911f0b5641ec81586512d862b8c4ef85c90cc24c6c0e8438d8ede1dcc2d1846f08c611b4891913b0b561b1c83f902b03fa1944817895f04a622cc3888906842f18242f887c90fae1ef4364876f0eee1dcc25585a301ea017c231802300221c443a482170ca2256c4da818b1406241c20f891106ce4ef419883a7140d085e36484ab0c62186c30c868708c6008c00c801108da007c572895f15c629d44ef8663120e23bc2c988fb11fa244446188df10964ef410b827b05460a342d594cf039e23d487f43418c361864343846f0046006489a91592296446c2ec85c921f6429ca6781bd071a3a6a155c68d0cfe194438d863108da1c5489485ab0b4a42140fe8ebb2069085e89291130b5e13a40e58fc881eb017c06980f50946180c069868d0d0e284432584c915b60aac10b87310e46450a155c4c915b61a34343846f0e621c8c89b421781a6132456d85430a82492a0adc6492c1d03d60f486031421034e23780d280bf11bc07a805f01a7034c10b815b1d5612b436c421788de3ab4257878b1d69056e33687330db1034e2368ea9225e3a9c336405f81ea12ac343867f08de0064008846d0f121e2c98182ab1d52448c8929127096e3f241a083b10cca23ec42792570f6e49a4b4d80310eda017c0e181e503b6444c84f88e721e6056ca3a96a121c60dbc88280d3112d056e23682ab08de448c07a87890f16449c1d8866511f6213c3db84b71f9212ac892834124ae5a6c934876d00be079488981db213e239c87982a72a69017e387803102b2031c236846f2246118c00c8011015a02c409c9105209a017c05b84f5042e20640ae815b1e96270210bc219042e13821d8c341055611b4237912301ea1e243c59127096e3f2489284ab08c6006400889630762173c09c9105209a017c05b8481016227b427a850f20fa00c4b19450f8022006407a84ab08da0aac23791230f16449c25b8fc90762173c882848101622a141a080c703de40ac2de86f689eb21e44368e6f2986138687982a721c5120623681e50146444c14f8a4c87630aac236846f224603d43c59127096e3f240f7833f2eba2bcc24083b120f91206011801103c206221d8c1610c0227b21a0c2ab08da11bc89180f50f121e2c89384b71f924494255801900223754816884f10ae04ec47d894b27ee02b4332926920fa07942e7834b22250aae07a87890f1612ac00c83b1096212bc89f8fcf055644641a080c7027637549fb884f10ae420c47d894b0cca49a41a585ce868303d41d884af0f121e2c255913f09623f3c155911900460064008801f206600d427a848127ee4ebc0569083214a070c0a484e111f619942e789a915ca5d741a08af289c31384b8688b90a1d120607a83b1095e1e243c584b11f9e44fc09c9053221640cc27a80350d1a1a1cb238837116e143c47d891d0cca15348a687510e6a1c3c351948309025d74542450fa4ae138493486a7090113d6346867f0a02143c38d914a8557006400881e5015a02c409c82b10556442c82990e9302e43e21d8c0f5095611bc3c491310f1644cc89e84bd1f9611bc00c80110f7a1f5c3e4913b222a44e41d880b12806180483f91070b560a7c52243b18eb61b1c34e81ef08de008c008827b0f2a4394153910721ea0dd427a80a307620cfc1a5818920fd13d6237801900224fdc9d7907f11ce42821d8c2190d3a19142378463027604e4817904f006a02dc02e82f51d265b54439887709ea249440988990ef216543a5958f07611e562378023002200ec1a4870d10d6249ca03877922de41fa3c5c46f0f161f4c89e478b8f1612ac343867f09621f4c7eb87c10f9a1f648b291630dfa448413d82b5055e43b4880961d00764f24932870c8f1711b43e9912e8f1303d43afc7330fa61cee237846d0e76448c25991268e7712b425c91328e6711bc236912f095a44f2379c4bd20110d060f786f30f920d0237bc6f71292209c3db8159083e08c4b3492808def5a6c38784988de711c423684730c9a170429e81590e1e13ae27587b68dcb0cc420f959e8d8b472c8e184af23b113b610d821d10fd127e21a97fc88ff26bc7c78ac4870f0c8498440f589da03d4372847f093e07bc1c386c52102182481546c595e6058c30489ec870f03d437284ed15e65d742e78387093e105c32280230032004400f857f15ca13cc3628f268dcb11fc36cc4a31d5e3ac433691488d8b24fc4a488270f6e169c44f44ed8bfa127a24cc23105c903d623f86450cc61b14276838708fe127c231847108da23e447d88ff120a220c962884f24ae138441e891f0f6e3754934969b02b2031c129876d0e1e22cc45e86250a7214f44b0857f0c32186c4cd8711019203d43b8875f14f23d2c5228329093203ec393830102620a3c3ab4499882e296c40897f9061222845598427153103d6353881b120e5c7c38f80f50932) (ReplayFast.packedGroup 6 0x544245bc00128e922ce071928a8b9f1ddc84441fd8046004421181fc8557039429b41fd81c65e4c0c78200837b06f4346867f00be28a40fe8411082a2b0454285cf2576038c38d82ab210a1206787947083fb017c514868d0cfe008c00c8011003e22cc0fe92bb15ca1c6c1558f2722b624fc40384808d231574ade4481a486017c514841d161254fcae18a9e83fb22cc0fe84811166017cbc98a2889030cfc02f8a290d1a19fc3488af30f0a1ddc24085c18ca239ea0fec8b300be28a4238846d150a07f47938ae90ca2039429e81870e1e525c57941fd950a22dc4f68ac100be28a44a588af10262a7c0fe8e3915e507f6542894b115e2b0445b89ed10262a7c19883bb127e490c02f8a2908e211b445c89030ca2039429e870f03fa1702481ca85158222dc4f68813153e017c514868d0cfe1c6c15581fd101a456a0fec3bb003221f49c587dd03d2196499781fd24f922e621081bd0d1a19fc3c483670e360aac3e49096916f017c70f8a28916726a402f8a290d1a19fc01180190022007c91a8ae50e360aac2ba858b2281226623b91248b835bac58444818e360aac8ab4253832e41da0dec899090227b40de864f15e6059454284210b9e056445c41bd890227b40ac88b302b24f1456081bd0dda12044f6846d08e617042fe88b70fa21f2456b8a850756094a0dec48113da240c0b281bd15e5240e48185ce837b240c0088481003206f42fe80ac920712044f68903150a05840b28a292f262bca481c15900be240c51448b788da11cc32797c2837b06f444c43c9879202d20dec159116e26a424089ed037a2bcc0b28a851207108445cc0e3040122ce579816511651e2632880e5041106f60ac847308da193c2e08903090227b40ac846d08e6072c0de8af30c9e17042fe8ad70f9a11bc23687d1235506f624089ed02ca2a140de8a4d039622e44ad848113da059454285a3039611bc2368ad707a246ac3e987892385256e24089ed02ca2a140e5846f08da22e456b87cd07a246aa45cc6fb07a2446245bc117090227b445b8af302ca173a45bc48113da0564237846d08e6193c2fe85e90b822b5c57e87cd0102124c80541bd890227b40ac846d08e606f44d4807f116e28a445c816515e6193c2e089038f9a3f3a45cc1bd0b9d22de24089ed02c2173a149d0b1052642d23c4caf30b5644720dec8b7090227b40ac8023003211b44ad87cd0fb2240c45c81c5010a2b5c2fe85f109ce2bcc3c4816514522a1421083670662183c07181bd15d240a485d85092179240e13d848113da056448148b98fb21f342368ffd11723fd24adc95b1f9d22e62d58af30bfa17a445c495b890227b40e581c5010a2b5c2fe85f115e605945429119004600643eb83bb037a436a45bc48113da11bc23688b723be402c0e58085238e2b5c3e885fd241a16ac57948b784f612044f6815908de1f343ec88b71fee240eb4283ad074e2b04542881b153d22de3ec87cd090227b4237846d039602148e491bd15ae16ac2fe8af291673c0c542481b8832206a101c651040521f619884431c29120643e85f50c12180457e8ad715e622cc0ed895b090216ac48188b6890311b489384812209256e237846d0f9a1f0445b85ab213e448c2e4912c9167182456b85f515fa11bc23688b30926448a459c60915ae180457985ab1166240e3e4878a917b12c47e748b388de11b47e988b3227121f64d4887d117a0cfc0f286870cfe00640088609078e1f5c3ec83db15ae293412188bb01063f8245ec3d3150922e656b849315f921f643e81db0b9e1804579860915ae17d457e867f0d220cfc3c28777116f11bc23690ab225644e425785c9229e1f048b0487d8bea2bf43008af30b26182456b89a910fa2b040ac867f0d2211b40f381950856173c044820f10ba208c2e687850eee3f4c459c4b1225521f643e889980be28a243ec159083a115432882ab0d1a19fc38d86130c325b0cc038e6d15e611b43048ad708ee15bc8f580e30b1d21ae208958c90a3105443e8e82908f379474d481fa50607da40dc331076a0d9a409c4112ced1e2e237913d0f1612bc8a947f787a21f0e11883688f2b4afc332478995e6058c4f6477395be058c4ef473381e60832398c57b0cc5157e2af92c510991c0602f8a2e8def495c741447f8822111c02f847f13f225bc1928f1c88ff0cc4343867f003200440f4842102f60d8c000947506121b1423f8a608d8b110cb0846a380be283230dc2b5048517660f4864b099116f602f8a108b2b006400f810d2cb9143e2a6907289eb03dc53044e1803200449be80b088c70ad437e43b181f225ea1c6c43d26990d06352933a85571c54574425388de11b43624217886245a20fec7c90d1a19fc32881fd042e1c6c8ab41fd8ca2168c3e987bd01ea18c401180190022007c0fe8ac715ca1cec33288fb24ae3a0c3f18253068107f632887d701ea18c41558ad70cc223ec92b87e30fd20f7c2088aa7068207f41c642ab8d1a19fc236847705550e36346867f08da201c38d9129206a11dc2848adb28525ffc52b42538ca203d4318861308de008c00c801108e6007c5638ae514ea1cec0bd86650c1623ec2f19257032a1fa41ef8fde842f0d04328868d0cfe094c38d821686831944346867f068216ac38d908486831944346867f08da0aae38d912884a7168c01180110c12)))) (q (q (ReplayFast.packedGroup 6 0x4c6194807f02612b5e0ad801f0032043423681bd0ace11bc91a858b20a2450c2a69130951f10ec54746878836056c3438ad7087a0b349498a2328152b5e34380192fbe4b72563c43d25492b0620d9292953f03cc0ad8297153743f48254a9981c60b82549c197042d2a3e1da94a0948b10e46fd427fa2da09fc148829504fa460a13fca4504fe3f92542c70114f34aa492f49c78fa60b0a4adc46d12b526e641087e88b7b1074a2e44e188da159c0de446d901611b2251c405138d11b6303860309c226e42518a7908da16f253cc7d9016929d6073853694e348d438d49b9aab655bc00f8019021e056c2308a71135e298427a8727137129c600c801f021e1c8c4dc83b1820a0ec24dcc15b20e911b623689b894d717e40c74a598c7a164c0b297da948b45e414191929453181c0de49918c062642511c3bf2851285e2ad8561158d279e7d197cc8ee747348df84af238917665458e8315f1141ebc295d68993031c0a044718a12141c81a415ba532056c4ad42ab88e211b4155415b93ce155c94c85d902b61dcc2ae8a1682b713240ad47738c064a644f386070bb211bc2368a230ade17e43b9902b20fa12b483f4a2393ce15745634a1d900a19c2264c68d0cfe1c3c38d8649004e1322503c41b2a59279e94c80110db206f24efd125206245024e3c00105c526ee21c931e9373277cb0095fe83eb056406381f4936b0f7c79342ab8ca20aaa4cbc41d08ad256e00881bc8b2b02942c245458856103c93b4011803206440118011036e291450341ffadda3d52008c595130a15140c8844300220c540ff473baf9a4944b1246a393425f322eac199215d14ae1e295f2802316544c28545032200440ffc52b03fe104420a8a6a83ff07fcc068997155514ae02f8637136a1a8c51184738ace266a0ffc47108da0394328853d0a6e1c3c2ab8db4802311cc23787a50cb2178c0ca80110b2a008c0c885e9031e1f243e987d70be215143ee865b08da07fc29586310cc223e492785d512b6159c2c29081228e445c89291450e76380a2eac985245a1a8a295c46f08da49f422a93030b7907fe239846f0cb2178c22188030fba196c23883ed07e20e442ea852b12b607fc00f8ed90b0a0502295c68d0d0e19fc00885bd0ca6039c39d852b0e6a0974aaf473b8e7611bc2369125226212bc89f459583221f7434686870cfe008c00c80110b2a0fac1f8842113761e941dd887d261a06e432c932f0bd2200c3e4818b06d24f1ca3a49b580be26d22cac191130a008c00c89b90b2a1f74343867f0046006400884430f4a0eec43e930d066206e42f487c906ce0d94b32823128e926ee0c88985004600642cac1b7148a16524dcc191130a008c00c89bb07a20eec0db8a45137200640c88023036e291451480190322008c0db90ae9373273c4e389b913ce0c9cb9a8e04937726140c88023003228742218445036e29144dd8019004606dc51490ae948b11bc23986590f46178a51dc63708224c9a51bc6372fc526ee01180190372273c4f389c71376069c19090b89453065c0cc8a9a943b06440118019062a06e443e8a07930a16562b385949343216470645958c6e198c47c924f0b2a279c7aa89c68b2b4cb42ca842b151d2616403972c92d7069c8574595a65a37ec54d45458ace151432d896b0b16165440392350d4516562b385450322008c00c8595131210fc18a81b9134225bc4c296051ea9280e47c866492df10fc3d283c107260fb4bbd496b803e00640868a290ace15140c88023003225ac4c4843f100e0c540dc89a10332428a2a2ca030822017c6da896f246a1512501c32b13f318dc20897fa8ba3174445348b3ac165c0a3c5c46d0f1644ba0c8c1911166559c02f86a3142e27b6208980c91670644346867f0e3627b43048601098a27e431b8821116527e62368aa715662aac23b8715225122ce346867f0e3618dc20893951e4e0c8452c8733884622ca262c43f147506464f685c10ace17d40c8805f144506463008a5b0cbe23e4927819126560a5e02f89fe8323180452d865f11f2493c4718f550c121a1c33f846f0046004450387a5078e0a5c5088a1d0926164c53a85cd140606440ca95f30dfa27e412186ef098a423a14bc3c70f4a197c47f88c711f6213c47c88e3249e27b43048601052e2b34249873310fa57540ca922d15651cce53c84132fb207e40638a37014657cc0ca8733027928de53c8acd0d0e19fc23780110dfa090c52286ef098b471c1a39174852f0f1c3d286090d0e19fc23780110b265c0c53a8a71092617340ca95f30dfa28dc12186ef22ea471c14b84c494eb0f1c304887d2baa065491685cd09262a9a503c05f140d296e31c86331439295e2bd8577132129362b897e493bf11bc23689df202612bc521c4b7200128ee40395dc93db182432d858d0bea006400f810d13da2684514c567204d27b64f6801f00320434304865b0b1a182423785671476201c5538a29131128ee237906d240e03e42498990945303e483549ed8c0217d44f686090cb61634304846f141a26442b3955c941b10acb0449ed93422bb44f2c0f90c665e624efc46f08da477437991fe9383515c32f49a9919e23fa4cdc8292f99265e215863715c6277c4b9c1991fbd258e2158519089d258638e854e92bf0594354495b83d2194493e4903886a5f8245cc55d09e6) (q (ReplayFast.packedGroup 6 0x516440785051066591a514d60707be36d250bc411064e3c724dcc6330cc1253e3db894f1ba924b632485810ce123d647a85c91259264638280bf09fd0046008962892330044947482b802253c23f0c0112da51ebe0088fa68eff00443bf47a980223dd23d0c0112ca11ca600887ae8d8300446f046b780221e8234ac0112cc518ae0088db88c37004479645b980221ea2202c0112b3110060088ef287f700449b642bf80224d72141c0110d290096008802484b719643d187fa84ab01b4a1341d58082186a093c5bb03b24c2a047cec70f7a023c12d8a171536075414186ed00020fcc1fd840107220aec15f8e9d024e019ca0183631c863a647528c8d1d85049e12a94e9024e12fcc16412780021bb415d840107f60e440938db6857f16e4763408f942e2a6c0ea8ec70f92295c00087bd05063a7474c8ea51c263b0c552805d011e21cc97d822884b7075454d8a171d8e096c0008e9d1d323a94709869f00ba2464202425b942e2a6c0ea82830dda000412d82bf1d8e3a747528991080b1ef476142998c6e26e212dca171536075414186ed1d8e00041f9840100ce0aeca01836319221f2454241d595361bb40ea8a2f1d4107560ea87e10fba3ec20eacec7142e2a6c9dc86ed07e60fec3ee81d508ae096c81f880d000210041f98a171d8e1f241b28a9b0cde181c2f685f904aa2f046588caf14b23242133c59304c318f4bed425b87f6285c1f9845703aa3b1c0358001080a0fcc3ee880d0c0e5ab405841d59d8e285c54d825f04c2075420283fb06261ca437680010586097420083f30f920d9430c845704b607849fb8135040e06342fc829884b700441fd8a1707e6115c07987df0fc2088434a800108023b1c3e4836515364ee43158619150a115414c86070bf2096c35b8043015a28a4244425b8dda00043ee86c104b61c3c6948d0d187a10cc20b826710550a6676387dd1019075600887df0fc2088413081d50d290a36021848883ab1f7494f403f829a075401f86168507000414682831da10a360008299051a3b2a553c39d2dfd0a0e14c82831dc92a9675283491d7d2a6e54d8eb4953f1f84b454a9b8fa63b1a545c3a52ee12a160008a851da23b6c1a58e46950b4d2c1a4834d1c99298636e82af2d41296e0e38bdd034e2f924fac04d13e919d602b867494af000434f869b1db5096e79c825a94771914be84a2f9d7a1d1475a4a29826a14ea50bc7d71d8d284639387231a0d280e39394e493ff04eca0e49f58b76063a4d7c03f00d20754056499187f610043c3839126791d7e1d5873a8e033e3c928973c8db3004417382e3017a4b52022c01108820b3419883091c0207b4beb8045004a3a7cb8d43ef87fa0fbc1b145d9809e520ca3940e18022035c07044f7a13a3f1c0e2907a89eb004435c9662837b004427b88be832300349d240f580221eb47d34019a49a31f2008c0f5037a00640c8801080bf5764922932a80230064304801111f213d407a81bd0032017c5088601159a18cc3318a170b82295a00fc54b28b100460089645003d13d63af801101ea06f44ad801e88ff1034ac5401f803e03d40de80190c022be4319866111f6495c3808e1f0bb1007e00c85f5160603d40de80110856180457c86331fbe069c55283c70cc2241445788fb24ae5e640798195135e13d42ec972908fd004600f8011158a006421c8607037a180455986330bea2ae42c994592c06152c98f446d8af6034e331971d11f1004600c80111451006623681bd0db215ac23681bd01a600644c849d7914a58924c4c57b06565f12236c9d7003e00445628019131215ec33288f9248627d423687f293eb007c00884391589275e4e78019002228344d749cf885a25ee31b84110f16198498f88fb24ae1d043f4495bac8a280a0adc42d02b51e2e2168a3a82b715ec0ad45198c72198428c84e08d7b15ec332468d885a103c31c868786564c9a336d44d11f511be20683ab089d008e45784412c4a0e6c4244019803e006401181bd002220343c5415b8d0e1992011c0d30033008c00c815b037a180c2f689d715a606e40cc8e691cd619b485742978cae1fea0adc01f052e2a9c00f8011158a056c2bf8aab055718d472a415b8be2007c4e7815b08de008c00c81b915720664a974297852e004456d801f0cb6056c391880d22bd0a5e2fe82ab0be2004433088f9249e490c14b867f2f9a2c0a343d59b11f119fe2b3872320810aaebd68a5b0afe0aaa270c40f0d7911b600f872315890a5e00f89cf2dd627d20fec541228d007e0ad895b03fa1a1c563801f052d0ec60798a9a852f2a7c14b401f83fa007c346867f01c64aec38d83d928e107f600f841b0d1a19fc1d880e325761c6ca3781fc876325ec27083b108da06f44ad866311f2493c517932b13fd28be27083b108da06f44ad866311f6213c47c924f1bea27d4996859f154a48f454549ffa486568c530497b89c20ec423681bd12b6198c47c9243145e57646fa89fe876311b431b81bc83fb007c346867f01c64aec4cb81fd300e1c6c78742978e020a5cb4c96e2803f2a1423681bd02b6006400f8567021a4dfc4bd83b1086a581a542cad708da06f40088adf087a0b3431b857b15092b7e23681bd15ae004456f89ff14c22b8e31c8e5495bf2b5c23681bd002211b40de843501ee084492788f90af6198cb488639145d) (ReplayFast.packedGroup 6 0x5d74577438f8bda0e3a129c44704a60f4c055844704a61ece20f87b28f73089410f93fe871f0e3c2238253100a195c30387b92f1a1f423dcc00f0042087c30385f903161ee23e8cdb3001e0084112821f0bf21f449e947b98f8a1ee41b44a05876e368a1c7c44704a60e3c1cd8607110d1ece112821f0d270d942548362871f181c22382530d12088400b80210d26089450287b3077636cc1f581b9071d28162238253140a02ac20f844704a6089410f842b14262bfc55089f1033622d40ac816306d61e0c57a4a13881e089410f8645151a3e1c40f4a0584420eec564839494035c1c10749b1874a4ada055c86b088e02ac1298a011432114c452924f1362107c6d983bb265a2812500c32713ee107c1e88db2815702ac43589b10822088c10f8a25143e0c9c4fb842b301a284c073928105ca280438783ab1dbd287e512863710d626c450f8a01075659ac2294a1f944a18dc43580ab0822088c10f8a1908a6229c92b8f272c2a284c38780e7083e0ba250cc9b1044208941cd83af074a36cc4fb8a0507d65d0c3628787246e28aa055c86b136208844b6832b0156289435e8905115e204c229824f140a0eac51586c5140102ae43580ab088e094c443c41f1b6502ae4b6832b1362104422386890d02003c00b839b08a6229c456925711a23c9c50986bd144a094c1e889f7015601fc44386fd0faa15f42b59018910f003c00b888690d73704502886b0822087cb278a01073a109c58181a70bd2287a435ca19044a087c435876d0eee28041e9841f06c921ae50c863d0d021a4c43587851b82281421384110fce252c457844f07a6370450283a313ee10446f28dd712d921ae6e08a05084e373c1cd83db13ee0c9c4354dcf9b82281421382251b9e0e8c1ce89f71d3628026e7c411250e1f9a6e0c411088e373c6e08a249b9f0f1c21586372f5218dc1108225071e4e3c1f5844313f65edc5158e350e1e58526e3c6370856088411286611fbe23ec0ca9257071e58541f5870f2f6d370611083c71b82287c112821f04a6107cb27836306ca28640ac876d0c7a164cadc87e69b6f1f5c6db4dc58fb21f4c8904db78fa65c4a557c6372cc12a36b40844e9513103caac947c94db065cb63418994da06244f04a6d9b8a373c53b49c39b6e298c54683ab138529ae39581052b99274e1e68456933f1fcc39f86628b9f088c112841b2f6e5ed42044189937a05ac4d8408184a6181c0078021083602043258a6b08a902062e780210c0e003c0c4825310161a0400b8693043e17e42f686030f0a274c24680ad14da267c040908d1379267e129880b0c0e25f44cf89668b9f094c20d81a18d1e1a04111821f2f6e068417042538c0e094c2fc89cb14ce1a0400780210d261e140c785cf155d094e303800f0042094c3258df084a7181c340800f00421a4c0c485f90f0a371c1298a0114ee058c544425384a605946e7c1611431094e00b802121121ddc6e78805150a06dc1298a949593005c01081b894db087c7e48fb5272e3f4c2d58a7693a7003c010818f0d021a4c3c289d314da2b242e7c1650b9d37c62fc818f084611526e3c6071b8e27826f6c6030b11221e0558221043e221a6f4c0f920e92aa6533975f1551221ec018fc121f20a048744347a1da44841a388869bcf213c92b970d24e243826f2c42b24ed378e1ce8dd29bc31a3c340923508461c6cbdb4ddf844208949db4ddb87b6375e05196ee9ba754d4b8049b7936e26ae110800f002e087c9fa9712933f267c4b686452fc210e421889ab150a26026e7ca19158a2bd26e6c32f2afd37262168dc89b9710ac6e4ce8324de11ba6dfd7572b45221e1a48886951308846e38dbf100a372431f975d14ce2a24215881f116a0e6c6db81950332298c9f68a7a9b9328045048a2b1d0610341d5863d0eee5ec4bb88321127e281497589fa9b7f371c34086930b461e14010800f031236fc5008777213136fe6e48a6728fa2134427924f114e5f3453d8dbf265a298a6dfc42b150a36fc544839b09c137263bb86810d26168c3c290989b8f26f4bae89b09b8b058c0b28a009b870c9c91c4dc183624fb26dfc2212cb64fb26ddc4f3295136e620997589b6f36dc1d0839d139536de4de83a514cd36ce0078021044a087c1b283630f06062a6d8c7c1072136ae6d58dac823304647eb4daf8f825d0a6d6c221043e4384878827d220536ae110821f282e43ba1c0c32f0701369e1ce955486271104166831303d2108c2048337067213d406c80e9004936962ae95568143028411982b89b4709749864d1186261a541864c8d81122e2a47ac37711e92c2695488f88c570cc402287df0002128c315836481e3004c00480f096075a4c1074afd86620ee41b34af98c7a22022afc55f1b812bce249855495db3c5c2b49648943b195c50e485990b21cc2574c3d7132d2b7e208958508a12b6e319882190423a0a27ac2cd09e92b5e16692d309eb0c3494584f505c12b4e32b8809087e1ffa40fc40f103e1382566d24f24592b162168ab9881a1914bac4ab3ad92083a555c42d1bdd2a9616c82dd08112a6e32b873694b70d1c52d492b850e1b3a147c69d00ae0a3ca70892a821701c40854a858f4a388a52bc6d7285928be0298dac8b5301cc97945059cde4d6ca7b41698c7a598420887e90cc223ec427922f1baa057c2d48169016e))) (q (ReplayFast.packedGroup 6 0x9a40b497d725a618ac1358deb192e36e45e4813d25424a7c04e8d11116e0b9248ec7b72df21934b1596fa82d31104b0982cd061a09a44358397080a07ac204841b0816039c063831325a618ac6f5891d085624ac38a81691926308c65d86452eba36e465b85fb178524ae48e842b088211e46118c1f1e4e24fc4a58f23115e30a42378ba30356385248ecca3184222e638a847890fb190438a88b90fd10e5e22082cd061a0e5c969486b88820fb419b8339080a2b5a315c41f0c5505a621586370cc223ec92b8fdf2c06016c10a8cb7147a2904208886b2c2a1a1c9ca8c930e1e2d041908169190a308c071948290d7085456d8cb6842b085465e87e58c6e395210ac411042a2f0c31b842b0d0e2d043f28c9b08860f1c3d28839245a06541c983ed07fa159cbfd8663064223ec3f08c852536308a41cc41110b6493c92b88a511f25854228874d0cc51f96208863708561f94916821710b6493c92b88a52c2a1d3422847e5834e17a465c42158c6e10ac22387e50cc25f8c7ef88fb120a326c42788af08de324c19888392cda103c10a8c2290730e6c0e39383245e308a3f2c76d0f06324c23788a724ae59821bfc40d06fd173e1dd85ce8fc3387cab647b380022a923afc43d15d10e16206875e807300e41c246f389721bca3d0c3a12e991d4600093ba8d5f015c495468f88365bca344c3bb10f90d3635597e6845f0d341174523900a2a12251c5231321075635981d487e70fcc25144f98e2e13e2340c4d32849093613e94f484330864126461b8882186a1bfc39d06fd183620992708bbf108cb9f45cf88821f822a9d49b232111261ff96c4871f0fd4bde435380020d4a1acc3bb0f410c7e0198ef884a71ab4357423780020d62112c3d3107108861e78236842b328c215846f1cee324a0e0cf23114906860be860e831310fc4038314810310a43068553060623641f18f60802f52ac47c400f802e020400740ab8ae6085a040c68f0d02106cbdb8223043e0b841128223043e106c17080c72f6e1c3c23c89fb03420c8c4b6400f802e088c10f80812f6e0b9491d840b0846003c2e789f1130d003e4ae80c701560e3c0c4831f08520704073800f018e088410f8dd5109a215c4a5926906860d2444d82ef21b907061c780ab043e269453d8a8083130e3c055821f0311020600b808103820c844f889768383087c1118a630342107c4ae83210342107c10f822314c60e3c055818994ba29ec0c48a5081031c3c34786810102094c38d40818e1e005c111821f05c2108c20f8a0914ce1914b4d8949104e3b344e58a5513e20c744c38ddb1471005e111821f002e070410a844914c628242ef80e705c254d4322841f11f648c40408abc8bbf29dc2e7c21f0446298c50482e52476031c0738dd510ae252c55444498446087c4c384492f6e48ec2118a092a6a191447d80810e622af2224c9870e1e1a3c34082210446087c38d83291472094c17083eb08460c3c504871d2a6a5a6c48e8949104e375409487510dda0f6cb894253818e03bc23c8a088383005c111821f038208544e5953511f6094c42b894b2d361c3c91d808112722af2129c6450446087c6ea8ecd018e49fc533421584422b1c2e787dd2b5d070634786890442085456381c10b9d085600b868f0d02088c10f82531411005e111821f042a005c2ef839b08921ecc05584232f6e0b8438780c701de1f944a388cf12e2259c43589da92e31c3c1cd83af135625c451f886b8c823e0a3d9c5df0736005c0f787b30736111c4ae83a9075626da2efc5df10d60fac21297b7110f1c3c0f1486b802e4c022efc68f0d02088c10f80ab04a7108cbdb82e1044b03bc38d4021aa06229a00bc223043e298c055821f081e005cb129535114d005e1cd821f0446298c2238221002e008411282531386377c9c785df0371094e1cd8886842b0854129821f0446298c435401d888a1022007c00f002e008400e97d1143e18e45724253843e088c10a82212a6a068442d83eb2e720c3210ac327043e3784435840f042a0e6c6e9832b12e20f0c4c0421584a621ac10f87b3042a29ec19589a5150306244c04a7b881e378a53bc68f0d021c6a3f2c00f002e0084112821f003a1f94b0a876d0c6e19041b2808115c9298e2118a9894575b8c17c95d6944b00cc99b933a85ef0ec4825905505ee411a50fc6432fa10a46110821f05224404876827d22210a461488221043e1f5499f42918442087c6d68dab05220a1486e48998ade22621bac375248d286647d87308b9f10f42e74a1386461faa4f8c32b06462952400c657100127862d095128fd7547c07b87ea937b103c32181f692fb1c949cc495d842a299a33bc7750ee219da3e8c4170746113a0c4c0ab0c72085450c81890bd2088411287d10f4a110cb7083c707211f460c487d10c0227c23e8c215015610acbfa97570fe618e4207844f08a25c3447d87470cc508560c485a3071e02ac540893911f223ec927884f0bd229ec10a97cd137908564ae8215038610ac108922d00b6067c4a7418981561f444f08a7712fa0624917884f11f626e24bec40f08565fd4227845107360cac4be8dd714660e8c6e38a6293c35d74509863913c228662158db89427284c50c970d11f624e250cc40f2c4a103c10f8de7114d284ebae840f043e0e6c1e38dd315291f461c780ab1502) (q (ReplayFast.packedGroup 6 0xc401590371faa026c89d8543228e137c486405d8d7e013c76080651faa02c4153806b00c6017445b40b180ca3f5435f802d22a243fc7378873106a026c89d8543228e137c97f890d0a02591c81b409b805a454412a86e10075019635f804f005a45448458ec11d86047c15080650396071488f90ad013643fc737887910620accbf59147095612dc1d9913b0bae53f204dc389054a4b0403a88bb00bb44ec371805c80cb0194058809b227502c6027874b0a864564b2b914680cb0a8428290ff25fe4ee489d874b0a864564293914680bb15348ae403da276150c8a340338302447a016c7d322c9000e001913b005a3f54019912d12124544046802d1faa000c89d8033225a242401e403f8d0200ea019c033007e451a019c03320ae00b47ea800322761d1c8ae94e909b20d2201fc03320ae00b47ea80032276134401ec68122a200ee3a2915c8067000c89d802d1faa01b40198123228e1a048ae92f90e8a4542019c02d1faa00ec001913b00da00cc8a3874f27e64542019c02d1faa00cc81b805d05ea03cc001913b00da09f412284d30d0227fc09d915d06221b3c5a8887325f60d048ac852f16a611dc5aa85eb286900ce02e86ab005a3f54001913b04fa08ac08d80b710ca289439c85090d9e451c340915c805b000c89d802d00ca44b401f91510db602c425d914710de13448569057007a00cc81b40b1807e4544032912d0d5600b402b8003227609f418f9037007a415c26891470256219a01fc00322761d2c01f874522b20bb49c6915c80cb015c001913b04fa01948a885330d9e39bc8ae905729d2026e263808d8e9e451a032c0032276132c35886db00ae09f4032905709a253a48a3915d02561b3c43c8e732faa20c48458ed321590196001913b09961b6c01697d5215a3b9c3ec911e807b000c89d827d007a188a01fc27d0a6614fa01ec2f500ae3b04761886510da1ce441886cf04ae28bc8ae86c3095612ec8a3840b094252dcc07852d0b0900ce01d82f504fa08ac05b819d10c9000e113803d007e12ac0018fd5005a12d42589147225a13743589353206e422c09287d91faa091488f82b903965024775915c800700fc255803d0daa019413e8003225a00ec256914700664e7c88f808d10e64bec3868870811b095c749948d05da415c856806728364eba001c03f095600f436a806504fa010c72c86b1091a14042d1808d022e00cc8a393b526a6458484580370f9e21944348739106e095c749941905e60bbc82b813500ce40dc06880cf03e207cc0018841038602c415b911f06e222844a5874d0fd1023601e86b1007e12ac021848d0b4609f49d7939f276a4d4c856911f22c2422c01b8149038e210201fc03d044e02347ea8229228e00fc896965509ba0b9201fc03d011a3f5411491470066124413e803f10d5023601e86d500ca00b404d9147011a40dc18f812506e61a9435782ed22b251548ae409b805a00f436a806504fa1504095915d0cea1b5c417882d25f61ce41a0825722b20bb49e7408d805a00f413e84dd225a1aac27286d500ca1ce412b8e9305da23dc82b403d80ca454434f809b007a3f543a7831f011a451a01ed15101361d1413e8229228e00f4a61886510da1d2c39c934125fa456473793652caa44b4b10890b0a1a140c6d2859311b5026e8a886d504fa089c12284ab096e12cc2578fd5228e44b4019803d0086026ca61806710ca415c39c8e92807b45441138245206e023425584b7095e3f548968033007a14a404d80f1298a193c21185bb08a9023681b869f0daa019413e848f1faa00b442187391e6a14fc82b82ed026e02f4087806f215a0964126808c908700b434f84e590ca4cea247c69f04fa512439c94911cde415a114c22906931d3c8a8422984fa150c82b8067091e40dca48813510ca188c89684e50a6251ac8ac82b70d4a0d0488f80370452422c1a485bf22c1123e2a0915d0e9e454436b827d0e9a45648b287030f8e210c8b0886528ed00ce36a827d027604e481b905700663a4c43a981710e6140489692fb1cb222c48a8403f807e422c24788718f9a458201fc6d500ca00fc43988c1283221c49b2486ba2764e7c856827d223e605447947f5a5f6188a357c67526b61aba0fec4d709d207f489d477f8f3e0ce41c9462b8c8213cc308452580124bca205c0bf0a3e4c8a1d9c48b091a149428d85b30c5d0e5e0f584052fad05a6bf8859e800f1104b0982cd061a09a4435839702d25f5c204841b08160c4c969862b0e3a37ac0038c8f184219141d985231952159c918975d301a36d447d8ca519461c3c42795350efe24721d9ccab273232ac1d98bbf087206541c987870fea254442797030c0232921d9c4390c8a0584bf088b52d06329a003c4412c260b34186826910d60e5c0b497d70812102c18992d30c5637ac00383b32bf224ac291842b192a2804581492b8c8a2186215883924590ece21585230f4a309c1c986371072596a003c4412c260b34186826910d60e5c0b497d70812102c18992d30e3a37ac0038c29273254140ca893f07261e1c1d98c2702823c9c2c08c22876718dc55540078882584c166830d25a618ac134886b0e3a37ac495842b06de4e64aeb950512ae5d5c42688a510c228c451a8dd50f6e1384b7180b7029200c40e383b300b6001a495c64508561104b0982cd061a) (ReplayFast.packedGroup 6 0x137413084050a22134c32485810bda28742828b0089a7131c50a85f909a514462f6851089a7134c56e45118a0a180c2938ad08327064c2e6440589ba131c4ee85810c92180c4ea8a1d08090986263846b0a2227741018dd102b210844df85f904c2278a202c563080a27ca288c5f90a4a180c2888acb15ee149e2b184048a2317b426385110bda374421085051b9629f2292c4c70cae201449685ed0a231414570450d8c7a2b7a26ec6070c06142c4c789690ac610144d685231306109c301898f0ac6119c234850d080a4cb44d6885f0cae201426e440588ce11a4202450b8ad6142a245c4a125e619e4004848a8a1b137c4bc450b885603e423845098522531a263c55d08ca11a4263450585e6064cbe6438988ce11a42ae83892ae1140e190923889cb149424444df820a11c226ec82512c257a226ccf272c8a24fa263c4110c82131a265c4110c82132a269c46508d618fc0b1869928f9133e42794a2899711942348575098f1c5428844ab86160e62248c55d2a61123e14888e50b9911c6233846925d208421b9c43906e637ea202c3892dd50e5ead183898e46235a1c0c5750a250dce42e882305e50dc6208962486bb5b94107842b15850d6e19583598c821c5456f43498e1e4ad21a0c46508d611a4320889f119255f218fc7152d350c4ea9288ea85e711ac23381990b990bbe20c93628567047ca5042a79b3e31f4bae8d3c854b493c9218a2a852b3b34b5b8380852311a4235888085171104af74283882e36d204dc07312750196032809a84ef1a6c49942538dea08c491d82531bba0b443be810a84b3149ca4d42578f2a38aa12acff305164602126cc8d1a4d08ae19391968453108c103403d915a23444529243085a18dc4cf803c844f280c8af4223900a0a5a10fc21f04462eb40b58c04844705840b28c62843f30f45f081631a45003e007839683fb003c1894045801e01120f9c00f0db1038600780e081eb003c07a41f1801e51120eec00f1055067600785ce8303003c3d74157801e0d62095c00f0e51049600786b68247003c30d411f801e16e208cc00f0809042e0078282804b003c012406180c24f2a007c291001d02362bf8144801f02346db800f22210236111821f011a042c51c408d8856104410f800f1bc2437c22889f7011a229a085c10b0836378417180c713ee043e38784788217088c10f93e881a310846e840818ace1c9c08280812f3d02c699692512455026e238902c811b495c42787b70c1a49a40ac8a330eda1ee2045c71503c501964ef84710a15018e31b92d11d05017620f8fdc80b34d643174057888a2002029c57b1b6900fea568450807b18dc56f403ba0b2046481c4033aaf2578c3fd402f885a55c41939260802308f4008402d8582010415d4003a21e00b48a88003225a00bc25e8fd50972451c257803f227500be887805321fe00b48a8874522ba1b8c03291590e0600bc1858734805f00b48a880330e9e451c267913b0d9245943378065000644b401e8fd5005e00ec82b8a2f105e20b496193410a92240479d96670a0218ec2c9858b2952031c09e4053805a45443a791470066014c267913a80a700f47ea8057005a45443658003225a00bc01d80531222245c77b835d0e724d0441890ad223e39bcb33808b03ba055c82b4053805a454401d8062807b443c01691510e9e451c27480328077014c7ea803b22b200cc01e81fd22b900f6887802d22a23b0476182a105120a5414f8fd521fe43ac88f82dd04ed00ee13d802d22a2000c896910f05420a2414a829f1faa43fc875911f007640dc498874120ae517c8ae403b806600b48a88ec11d860b6c13b915d007a44ec269803a807b00cc2a084e9228d00ce0198fd5007a014e01691510542443a01ec03d221e245c41889110e72014c89d8003225a00cc7ea802f005a4544517905729d24e748ae86e906b643fa029c003225a00cc7ea802f005a454402c98091226245c96188311e76022c28081170b6e017201ec003225a00b48a8869d27221bc489d802d22a21b2c01e4033811a43fc03580b12806422c019809b227600b48a88003225a602448992c31cfe014a058c033013644ec04690ff054e43ac0169151000644b4c0487f5122500ce0169151006643ac14a910e8067023487f806b005a45440208033221d026e01e808d805a45440468289221d0236001912d005a4544887808d20ae1a7473787391222537a046d10f011a451c09c858d0cde4592046c02d0691018e001912d0d3a537a02ec589228d000e001805d26a6454202ec06309b60172031d1470e9e443a02ec003009a16ecac8805d221d000e001910e80a745843e49164807b4ee487f403b8e92451a019c27b053e00ca001c02d22a202340169151000643ac02e804f2cad00ae1859642800700ac82b802d007a018c8ac8fd5000643fc8a8803b227612dc3a78059228e3b743a2903722ba02f409b810a8077000c87f915100761ba418593ce807b454402e9655011900ae029802b1faa133426f803c8057014c255802b21d600b48a88295211600dca6c8a2e80cb00b4031c74b22a1014e01590eb005a45440318fd500a61d2c8ac8531206e3b740328745096e00248ae93572275018e021806500c640da032c2950d3e046c05b8a250e9614049df915880c714c402ec74b22b100ae84586bf00ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x103c6e144dd879a5efa269c41f059a11f6118928108fa543a233c42b064e2d142338b670462134c20f950f110e2cca269c327168a5db45ba846716ce132c58e84111515132e21182312a1e0b34957928102f60f3c1b4836307ea0ccc19a86b524921a5436044c7885610442638b672bce2c7429189b116e9131e208852316ea0e74b1288a724ae3a0c2fc8b9688d70faca824469901654f21f3c411064249621dfc32716890e264478883084e0c6412383e686bb0efc085417d8a0a05f2130c7a70f3a042a0bec17d0c8a09842638abf07122c1c0be846908d622744ab95b30f0e1844431889f114a1384265835d2dc60e6c52f819506ee03cc54e9779290e292c1d48a82899705f413084c7157e103c1c48b07085a11ac234889f113a1844452895710c61144bd287f2898f09841c48b0702fa11ac2348645113a255cae18a9d091f106ca9f4465881e069c58143bf8b3651ea1dec71506422b7a1c4c26107122afc0be84170c8a11ac234889f11022134452893f10b65ee43db932b018e297cb3096250fd20d2c387948315050e260be864504c211ac2348189100e2bec440885b1eaa4cac54e8a5f07821a3a104c42301c608221b9c80725d90086010846e86271054c06417d86e605f431b83be85e71db440d417d85e60dcc0be826115f60e244f585eb15e20c4c54180891c3e269a1c4c26108ca0e2454183ab07420eb455f8a9d1496017c1de8a5e871311941cd8261084202242bc89a707122afc1d283af153a292c3d5833101c64a0424c95890e0e0bac132810a87130e6c13092bb26d22b9c52f8437071111961308465157e11c6af2837088cf1034946446584c211942fa89ea88cb0984233847115e211940b28a830112269c071980688e34ddc233c26102b211942f48af088cb11ac234863d291211942358526880b258c332437385e605f41308373080a141457d8189157d1016130850b0a0a2bec4d38405098e2b9a202c26108ce27ac2388381080a111452f447184c206540cb85e9153a2bc4344852488cf098470d84d2880b039421584110fba07a413084230c1e0e0452f82cd081252d458183ab15050e0619094b286e709842828b0685e70bcc21c82f304c2289c23384690e461fcc4aa88250ace153a179c17d144228b4179818914150bce516842b04c2289c23384690ace123c332847113fa23e40798445258a153c38e92d282fb05f41308a27080a05f41308a270c66286c30082f282fb0bcc26e853302fa14fc202417d82fa09844d38ae709962afa0bec17d0a7e09842328469300e031c1b989a715ce0e041308e6d15e2119423588c9119a490c47085ad0eda1ddc2628a83160e206c7478a9c86e705f4c0380c70a7e11942348509132a156c1b945098a7e14420bec17b02fa14242968add062629ca284c17b02fa1422296c17b02fa0984296853f08d611a42b989c08a670bcc96c85328a7f098431b864115cd14ce1798e1f0a0a0984296caf10a4b0c4c54144dd85e6141426e45138e6250c447c451188d611a44408a188a132664189897e8a0b11a4235863728b1137613081a109a72bc4189946715050c4e232846b08d218f43bb831285e7098417989eb0c6e098420289ea89871074bbd440588d611a4a2c43bf88ce11a4391856711a6153a179c19905e50dce32e89a90a250bce179863708090bce1308a270a0a06641798abf11d2218c1b989a701f208321b9c41d04c2374426e8ae6868301b48be934685230eeca50426184c217b42d1829106e60d045808a2115a610fc1cb434186e60d021cbc7c52b7d0dce1cb85ed04c20a4458084610e3a15041b9846b08ce11a457c88d50a9d0e5e148839709860efc0cc89f2877f098414883970986069c551843b032a0dcc31f85a3077e53ec1f684d30725130e1b9863f08090e5e1b9863f0b690a461cb83730a2218fc148885b0a5a21342d182610c0610e46fd84c313aa3d54b818a912b8a29ba261c51108720e5c1b9863f0522216c6fd852d11ba23140f7854104c2119423584670986101428485af00fa06540d3878702b214fc1ec81e68a230e5c1a0c5b70682181c288434184c20d0432493c502b216dc2998372868316dc1a08a150c9614921a0c541068116de31e83728b47202c130454186e618f4130880b0bda180c2b18ad10b6e2b642d185ed0c062b443258a0f0c0e15022dbc5ed0c06158c56885b584c2134c569452584c20dcc232846b0a49168e130837308ca11ac30385410a2214969e281590a49144628889b28a8309841b985410a12101421d83c12a7a1e1c2a1c1952e6d1506232846b08d223ac28488e10f1e16bc0b189c48a7f09841b989b3138a05ac54789be89a71e1c284426184c2134c30389cc89a709842698a0b06e618fc0b1853388ca11ac292c5af0a4a2372296c46b0a4b11a444f44d386e6119423584d30a4a239446f85278c7a16ba292c5ed04c20bcc55b44d38c960dcc130815902ca3c0c534437384c2134c2fc83728a230664202450988d6119c28443738c0e278c2f6837315ee144450d864515d6148c54b819b080914461b9841d0bf254b457b44df8cce192c9e2950103d21f74230840b0b6913763208404872f17b4301839715a10dce30385ed0bf22bac1b989e289a717e4558448f886a137a1cbc46708d2158c1cb440588d6119c24742618c0e) (q (ReplayFast.packedGroup 6 0x15cc38a80f9145117de42797c886e70dcc01980852ace150421c85f70c6e28442b493208bef5af468243739af20dcc04245418a8236822e7c49f1869157e0598fd8819b1a843bc8927019914fe3ef930e806700cc2088f6b010905f60be867689bf05f44a7421982fa0862263c17d1039102e0be880e800b05f4002429582fa23ba069c17d26d503360be88ec810705f4483404f82fa2062019c033009e2ffc28880d2809f00cc0698bff010a2f5c405853f183210fc32b8ad32e62180c5f98c072eea2f14b5480b3048e020c37787c11fcd00ce20585f701a6131c01980851016013c20d868f07ca4a6c1e0885b09bd013e569880b0f8a1a3a019c0cd098e034c042880b0066044439b8a111bd100ce042880b0c92195c2308ad32e62180c1b686df2d6a54ec9e7870b0e1200cc6ea884d249e0a52019c111018e031429e9731087e1f7420d977505d200cc05996f9009e01ec798891889bf5b2c6ae4295aa3e137a032c06513bd033604284c701a6033432283e50b9e195c2308ad32e621c743c3855f1aa610c40cb829509ba34b22afc41701f2157a066c085098e18b4b5e84c7019a034a2e7d6df1b2d0336042862d101603dc0668ad306da195cb9881112086065cb6f8d52819b173c0668d968c5b5b7c67c462382c2058c69944c781a602140898c7b0cae202456987870c465cc426e8c4f098e3102311c08501f230d4088832320cd186e38a8575064649643aa83e307be49722fbc5f701a5184621881970c1b058c45a45f7810a17dc0898d7a8bef20142918d4503765d1a2dbd2331ba9102e2db80d3010a102c20e880b2a7a06ec8578197022635722ebc7150c823e0c46488cf2486251c4da95708b9f365c2ba8a131a0d16de06985b7010a173c0898d7b088a195c29188051a8a57a4a75872d0f0e049426387191a3603bca4145cf9ada034c2db8085022603e46bd86570a4620146a295e9265a1c74b8545b9a98a4c949a845b7810a33a4b5e8d7b01ee148c40281bb1a8a0444bbe43e98c8a0cac1f445b58c8a3b32179c8fb120a5c34b5940d3810a0bcc0698c171af202242158d39286e11ba069c0850c6e5fdc04282f30b6a034c3ee863717fe15ec33188f911f6493c427932d1a8a03e478b8a2907be1c3c38a8d6d246a316c2cf81f922e2346c0638d73061218b499c40d381a618dcbfb808481a702141798d7b0ad218dc06945b5810a18dcbfb83728b5f10443434373893e33a2179c08505e616bc1b9843d011234e420a8da1059a0f949548c79127e48d46ca45af810a3414b5e83731b410bce17985a3010a0bcc2da85af183116d6179808528520f0431b85af1aba15ec54945af8c6e16b62bd8df48b47201caad4599a53623ea179c0850c6e166417985a30af6198c91a88f919f2493cc06932d082a337491e8cd08b47127c04242f38b3218dc24f8c350af6105c33188f911f6493c4279257265a07dc766926919ba05641798cd08b3710fc40395c889eb0cc47174339a5160b8427a83390f65166624f8bd68a83127c683453fad7a2f5a26fd32d19b9102ea9095010c9607a43ee865708c22b4ca00840b09be573c3174533883a5502296c72b0ab654e2293c85b10ba21fc44994e28a1706ec84d44d38e4e041499592e71b49131e713932c88fb107c11883310d250efe16697691bd61c740798da4807b0c8401e8386872f0c84214932881030c84040403f864200fa1c5c0171c9502161df84d3173a02142638b8106ff10fc404839715a502161df8805166602145c0842b07022d5c1c583bf088a53ac3c3837e8717105c42d924f109e495c45287b71baa49a4b4d844f0696031c387948316cd0dfe16683bf088a10ac4ce8211041e03cc07f81030996229c50b8b45061a37ac1228b7506fe2d9c20f847c810b0efc40480852ab62d5a042c3bf10122ccc322841705da0e2c58e932b10b6213c92b87b71baa45c476692692d3605640638b9716ce1db43878f4b0bee2d140888b89016604140428fb287170efc404841b0cae4d841c544d38a162ccc2698b810822603491a8b908a1718dc4ce84d3170210ac41c922d0422016c31b92310a1303fc26588fa89a7134c40383be8a0b016c07ec0fd0997213c92b84ca89a7134c22d8b57059a14145c084110ace60346da9761172114161df84452591134e31b899d1666134c5ab856724620a0c47c88fb0e1e493c42792571baa031c95a8b812f3e48b408180b70995116e21a8567020a581a1c5c43f0ffe2d14176845b0716440412395c716e9134e1768105022241621dfcb9f077e017c5ab44cb82fa105c32287b703f23c9c0a480312925119e19883b70b310efe5cf850509a60efc5b384150a122e042658467073a2dd2284c2cd087a4aa449f8f27172203bc28495010c6e2e72265c2cd08721104bb692a9168a2294ac543bf89ba2e0420884d303d2055c5ba8a8b163a132c1df44d389a62d9c2858b8108ce0c9c1ce8b452eda2dd2269c50b17022ccc26983be8a170f945994505973e14142858b812ec62d9a292c8f91c95142e2858b9d0a23202caad450b8fca2e7a284c43d059a3d94954870f2d7d14165cf85050a162e74af38b1d09ba2e041278411151622945ba844106621424a82450b973e13743c58b808a0b2e7c2828b328a130eec1e683d316ea2e040588b1c8a0b134c5a284dd1702) (ReplayFast.packedGroup 6 0x44fc8a290810d361b1c3ad8793125e4b0c97d8039045e4494a5c90e68f9f196c002858d229220343d180030fda170c2fa87d30f921f5c0c6913f228a445c84086c70eb60d2c3c9892f25f62494117940721ce4bfc89247cb91f6241445786ca8ef31de45cd47af80864efa386c65b0e191de659b975d16d51c3652695508e0f1c1c38684af11791c3689984bd1f951c1e8919127096e3f22375c6eb0f711b663bc80dd0049021e0438b31163605845b246cda292420487b90a30fa61f243eb913f228a239c88b401d8fba0b3400e40058bea0012202c7152c2900162f4800481d72db45a681052f3100162028005246a196c2c586590fda170c3d180030be2159c85191490f921f4c3eb9145227e445c3ad86c70f2624bc49b893511e24b0c43d88c3122a4f8487b93b90bc644c4383805101d644922b6c2e705ca012c1fd4405832a101432d92350b161b342f885dd0ace26bc2b646cd8cb648d42c580050f46000c211820101d217c42ee8567298a4ebc8a490811f9a44c489287c90fae12c48a28e03222d0cf633c833c8d430c4c5c7433d8cfa19ec19e93348b0f01bc96d456da64a44c47e691250cca12c447c8acd16f510162f480050f461fb4211865b0b8617c420285dd246a000c2b48587229244c43e487d30da2451489f875b0f2624bc49a88f12586230c48a8051224a4c94a62820080a312bcc0487cb093a599c13d908100a2500c7e644058be200143d187ed0cb6170c20293b9246a000c2b4858721ee4524851837b0fa61f5c339913f222e24dc43d93e0880b17c4002840501de531432d85f10b0e15a43d186d92146449489880030f921f4c3eb86d1228a44fc88b875b095e23d2202c6590f461f3c2f142a58e12030c27f40d3915a23447254005a46a1c342f8800501a62e145ca8b8d16d610442b682a50bd62c841d58404854b2dac0318b9a81a7001438687af0bd218dc2e185f5085a1984555931f11f223ec48286cd24ae22bc12784110fd60a64b3082a52cda0dbc37f86a10eb60e6c3cb8f23125e25d406947eb882210b4330966d0ff6241445787ea8ff72dcc56d8b5c8fd7204c1ce8b108f5f00142f8870d246a18dc5bd8b7d0ada198c47d92570bd21f7a002c5f10e1a48d40028b85172a2e34208856d301500160f4870d0be21fec31b85c30fd60dbc0ab83bb0662198448288af11f6495c216931f15561044b309615089e1db43ad86a11d361ebc7ef9603075e016c00247eb8c6e17d43308905115e23ec92b842d08225984b0a844f0eda1c3c6ec87ea8ff7196c38692350be217a40758b7d16f62dfc23b856d0b0e20348f847f58ab6085a3f5d79716260e8c58647df96fe3a0c5af47cf8c2a08a23e1cb9b15b62daa3dfc3fd1e8d1ee638c871702151de63bc80248f6b0b3417047af96922ce459e8b3f0c6e1cac2b0904081d7108c07585528f4f1f243eb83668f3b1ed43df836686ab00041aa46f3a0261bcc52191dc8f2b1e545fb839d17d11e561d283ab1a291e1633c87848ef30feca174755878a0ae2394c2cd25021d4c95787288ea70f3c11880992bf51ce62068aa68c7f036431f46d58c661b52394c0d900491c362fa8113141a48d40f48c031ae215cc31a866311f223ec92792572a3e4cb46768d4902ae17a468f8e831aed1c1e21186150b3a08a422a80e9031d1bc62c788988dd3490c3f7924f245a2abcb0a83710eb61a843f880048dbf35ac7418d168db31d4c8a446d58c6a364a367c24706f91b262ad8b948a5b10d4082852c8d870b8417286ad2a15186e38e861a8d6f03e408890508d3b0054004818e86231b5c188469984ba0f0cbb746778c725fda27cc4f9021518fe07480248b9f1e6c0c045418776521a22cc6350cfd0b2e206850282531c9c6d2411ba5420cf2019c6990d6e0b2c01980850d3a1adc01980850c7e19dc35b82cb010a106c2e786c3023611642a0411b8c6e10e48248dd50252046cbdd46c386460ca464346778cee021401986b705961a7619183731a0919de01986b706e61adc01982cb010a48d4736869d0af6198c47c88fb249e495ca8f867719fe1c541948e830fc6321c668876d07aa1afa35bc6c30596021435b832b0d911b2e208970d2c491b266bc8c5b0c6e03e42b486bd2f4e23e447d8195249e213c92b929b2a6a5b2c78587b724d20fb420f82db05ba35146b681590eda346cb818d730c4a2634b7c46b78d6e0212361c2cb010a0cac04282cb006635e431b83290af6329c33188fb07b6495c91a8d6d0e2a60343f184150eda346c35fc17b0f851ade191832b19d11abe20981f88d5720a4a8f46a58e1e58aa34ec63d0c82363a165c2cb0d33181c01946938aea1faa165c08528760b2a0bcc42302f119dea8f8cf886e70f64a1442cb86e60b2c01980850cee4bb44038da107b210f44cb83e518f119de019863f010919d602782948c7f18dc1ec843d08361a3c4cb88070c7e4a6c50c463f8b5a31ea165c63f1af218dc55a837305da00cc042857b0cc623ec482884f246a316c20b82831baa1edc38880c9019619d41e383d31a8a346c2188217065e0574b0388a100b60b2a33ac6370cc623ec17686751a365c3488146758c6e198c47d925724d21db442787b702b20a0c3888417120a2ad420f8e2f2b2a0cb46a28431042e581c450805b02920b2e02782ca8c7f02146bc8d6d0c5b))) (q (ReplayFast.packedGroup 6 0x3112468c84f18be3b3494d841f1a3d149600b843d0a4a233696487d7132d231616688349033038c40c4525802e14d40c4843d059a137429283131889149695485249183065c45ec4310dd122de08c8552906b10740718a632ee6601a00bc835002e1f9422d818919f920d62ad8017031220d431a866311f623e4921924f116e227499695a319c122de00b818924ae10ec1e08997083622dc41bc3312a0a0a7461c482d905a4cb418f8c2c85f3442417c8836916f0c7c1898c2a906f03cc41b910891671b8ca79483785ea20da458c7230e4e2f6a450d7e319c1227672a8bda8cdb071c3364501884614021c4c3a307111196218846484a70f4412948998af628a238cc74d0e310d561af83548f7f107c3df469988821a62443c41f2b591afe1e786be85df10ec17744cd800a00ca1a0c4cd068121ee20c859a90eb0b346f548718882281240cd429059a10f4beb841b103121be2078a8c90db10ac58147d1884e1f42022c41f008921ae31b84112cd91b262b486c890cf18e4207966c8f030e943c046e982c222d201ccd1715b635aa00bc5670b86005c01c88670c6e1ba44ad842b0c6e198c48288af08de23e4927932d11f6495c6708cd5066259841b8876d07360ebc74d8c8a8dd32f6c21690412f3e198c47c88fb120a493c92b88af041e016c3744869864e3d42433c039002e33941558cec8073020401c4865881e48bc0e396248073005c01c863500be35c2421c0e3030d005e00b842b108618dc33188f911f624149279257115e083c0ca88651c2e11bc82d8cdb0d123332432c6370cc623ec92b905b17a5210e04080178c6e005c6728bcf0cc623e4927932d19ae603418983df1992083c0ca868890830c4c5ef473597f64cb46a04265876e08c498682650e6920de0a1914328c243da41ac635007310d401c482f883e0a72416c31f174920761cd829c8f8730b439c8c2a8f03103cb7f46b782324a022fbc417252d0a3e2bc8781021503ae25e828e800b17a4002881d09ba001440e843d059a03ac0c486370f862c24918429da4ae17da12ac255232e46141438ffe84ab095414e86b68f0b1e143ed45f7aac617da415d389048520760758005031218dc22d8828802f005c3324735903a1cd2414ce5516b5140630780ef0a010fee1fd82e086d71ad41b5481d85a2536a0e9d31b03a5206e1ea82c0871b0b3493182cd2546097c0c096410db107f61c6826903f9206611b82e0901f1ab4b8846f18cb2597a366cc132fc6355a355c7452285178611882e987de4a0215fcdd51749047617385530e3503ae2f880eb000a1f5ca1480050c6e1f4c3eb85f10bea106c32d84572a7e109408e80b3057e576c37842bf8af65ea42f0411d85d200142fa85f1023a106c3eb8457084a0fdc1fa953f0bd21f4c3e4865b1d36063415f9263275e02b403585690b1a1b3215fc18d0c6e0b0c16094b925961c1c15f821f1fbe41ec2c7c1c91f69047632d858f149a0474884949522ce3eb22f0d57727da178435597e318fd2006038806705811fee166841b2ad64ad23f5c6130c3e14f23e7c5572f3902be33c905c80830b347f180af00825ab23c9c79323490bf621e82cd08364ad42a982fd0e351e4e38c92170e8a488238cc7410e964862378c58d1f5d1b1ea8682e48d7308c4a4e9280823b3ebc08e80f128390afe5f08adb1809046e21e841b26fe0e3408d92a1253e1e6415f411b887a0b347e1937f002a046a35bc2851fd117863558bb88a030b842a985e085d348d428080052ab60ba22a9c2e70d720b82280d235000a0ba43eb9428899f2fa41a6c31318250ba632d85690b161ada117c7bd0bc5021e31c88b280a308bc8a94005800a021cafb805105d218dc72a8b8485d300142f880eb8cb6140201cc1052f3900162f4805101d600145958637010e0b3401c841f0cb615e41a6880d26321cbc0c092310f7208fc47d84cf05d10d362f8805101d62df45bf80390cb62dec2a986f081d703ac2f88039010e4c642bc81810f0208fc166841f0cb615a42c690e7069a1c64171434d8f461fb419f85c30aa6000c8a291250eb60d3443280910f261b1c3e9913e8f2f005c918408780a21e5c2b380870bea2c52043c051000a2cac12b80868f2f17c42bd865b022258f2028c0510be21aea028c05101d7196c40640518fba03ac01c84451c0228340028579263206042fa841f0bd21f5c02895532b121c649fe87be8e1b159cbca40eb8be203ac35dc65b0ace5d6a075c5f1007217d42bc8a0d0c6e107c32d87d7101a196408885670b1a3abc88b905129ba0e9407583312cbe110c36295892b560afa028c33f0b86196c2f485f10e1a163c52685530f7a1f243eb87d30cca45148928003222e44fc47d875b0d8e213c92b86bb124624a4492934101224bf448980510f2e44c41bb85dd21451aee31b9407245e585438a8b2e8d374e9c99943e78e4e0f9a2f5c65b0b16159c8a44553890e1aec2a945018ad25d6a043c5e916fd00e62f88005007218dc0438b7b16be2cac2b0866311f6213cb81859f16fe17ac58a40878ace001401c86370cc6241445788fb109e5e7c280840d0e7258941d4808701e62ca459181050f565de45924501964e021e91785e90bea021a01cc5e90ad200e2117c4af227900e632d80050b8616348a4880d0fda1e8c00187cf0a0217d43e987c9031a) (q (ReplayFast.packedGroup 6 0x5f340108ce48c475f3468b44f59ada19b463641fdaeee00f60698017007a365c0fe86a31ae107f6069803d03fa18dc36641fd802e034c01e8d97083618dc33088fb24ae23e492781991bf600848f483df19fa03cc3f4870f25360fcc0fe8c70807b18dc18b80d3002e10e427a8d6d082200f43c589b119f20c9c6a9976d197113d600b80d309ea1fd4bf18d5289eb18dc18b84f48a67107c24e44f58c6e034c00b8c6d0cda35b44dd872507ca33e224ec3bb09e911ce20e9522880f4c4436288b30d1109be20c953c84770cbc332416583361e3c93c40d393da034c08b865f114104fe11d81808257188c620816518e5034e31a812b027e12742998473002e038c0f480d304de101c16684451186234c94087a90d06502a203c6352fc6101a332c42f0d9d14ce095813f093a107c31a80170a66156e2b3866511f65f8c29ad29b188d14ce31a876704dd127643d80d288b3139c2c2413f825604fc22c4473afc62db222cc6352fc6239a203c02119ad09be31a855b119904fe09f85a301a504fe069813f087e14ca09fc12b002e034c09f86350cc223ec92b88f9249e0084416413f887e14cc09f412b81a6101c09587dd093904ae2038635002e116429a847311ae23b406984430fba107c19881e908120b3c09583bb0d121b141b194f304de0772095c8ed01c6110c3ee841f066207a420482cf2b5608fc09583bb29424c34a79826f0dc60774a7788028a6b116400b85350c6a1d9e33088fb24ae18d418f8021185d14d629a8c5a88b348f4203c0d30c6a1d9c20384c308b2198447c924f0a9e0c4c5af454f91d60ce222cc017010a346c2a78adb1ae5101e22c86350cc2101c47d48eb81e6586a203d257080d1d9e00b84590ece11ca46bc021169d1d9e31a831300423322239c38b19d11166bbb80d2880f5d7c475429185a6235a069c40701a6005c08b80330ae618d44cd40d388b2101c00b80d30c6a10ac4b9829081a71d9c22c8407002e18d423980d291e70cc41db823106c649ec74d40d3810a038c21580d31a76061c6ce89b9120a22bc4768869198523b607183b704624a041f782cf03ba0254131959681a7034c2374767802e101c22c863508e619b463d445988b2101a381d3852e96063a203c4070ecd197e31a85730e06197a3b3c0170ece00ca367c3a70d9d228600b80328cbb0f04a144407802e101c15588a11af618d42b8865d11f613ccbc98d770b262be2450c017118a18d43fa857111da008445048ed95263572466ca931a89231640c875f11891fd620e953e83eb08c435c81f506d1101e00b82ab080e1d9e31a86610e0723ec92b89b512e5101e31a8d7b18f6392c47c88fb249e213c9968ecd1aba48f469d413f8c6a04fc0cb87f4827f14d46274097812e04fa18bc43912e50a46bf18d5c804310d44b94017800a18dc18b80210ace0a444668bfb002e101c5d781e92f3e198c0798905115e230c19c95a517de1ea439c8be2880f008414888cd17f6005c91888fb120a22bc94d841f0d962f8a18bc2910042304c18b86330bd2303218bc0210522233433f8bfa8073055c203849c80430084002402380461982010c01711da008498c872d11a5008600b88ed0072233414882cd01c6108c173870f0cb6203418b842b00410c5e16680e308460b9c46987030d061b4400081e908821eac184976908124a942a78767062e1f6c2f8942c804318dc76f8021075e0e94687928119351cd621589b08073001400b8291119a23b401c89a10e6900e60f481570a9e00e2478c6372fc63502477d60d0b3d23b64768017052223bc3368c7108561e8c31b8411107226c42b3922d18965fec0ca83270a56308a336c40f0c7210ac330966d0cda3f7a477c8ed0cfe17a4bd748ed919a0a4462b97f30bd235aa011c8f900462412466c637052223340c48e551825233600b843d05221f94466818918e218dc91888f911f6493c427932d0b3e355c69883c1083213d2475c31f1875239e1898d0a91bb1054ad48f268523001400b86350522239c2b3866311f6495c0c493190e5a234c475841f080a2372475c567031218d433188fb24ae101442048e791ce0a4431a82ab1806392c47d9257080923a619380c725022f22473c29111ce005c26e84ce91cf392c47c801711cb10f416692a891bb4a6c5d542918522001246bc44126c5234e21180e325161c6c461c423059a038c2a946d1859a298a0c2c18502ee1496083810900490a46725863511f6495c20282910da2149400b8423059a038c945855311f2493c99692430e361c0c98c88d2867311040f48423059a038c19c92d290cb0f1412e80a72bd91b4614880171c9623ec92b85670c6a11040f48423059a038c29f928b0aa61c3c68887e901e60f7cbce454f88460b340718e4514c64a2c2a995690e361c0cbb4449d87760112148c525002e0a4472587a30006005c98c871d2bee1fb431a85c311f223ec9279257265a19cc49a88c3080a493c996849d0bd2311cbf98d42893b159c9628003002e170c32d84f31b4a153c07981030da212742f887d30fae001c2c286ef227d0a46725863511f223ec482924f109e22bc99688d7245a2194148867f18a5235e47c924f265a490c31a829111a7568c6a442918f560a42468c3eb25350a4622088f911f6241492792eb109e22bc468842b245a11bc0ca88650522) (ReplayFast.packedGroup 6 0xf3c181416f884605e40718201115a05bc29243038d6e05c444342c98e2a56ea125c42d128500be1d1802e84930cbc1ce85fe82971c9419091b8806b041418e87270aba13cc38a8641086a369418188d511b20f8c16382c91196495c440886311121a44ac088a304260c0401a86a70eba052c124824b0ce9235e09492e32ebd233637c823505852326973906887130e241d18319114a2502050c25d1eb221d41e180a08d33230c0a2413f878e1e94bc080a32ef209747ac82b90d320a2c083813f0049230e30485848143042408380a100491ade16686b6916f1bec2c248b3820a04a2401c443261a52844598802915b028c09e417f82e205fc01248a1873a5d743008d588eff1e9422282cd0efe0e4c0c083ed066e22da35bc7530d6d21f6b938d3c843b0c9c1908c888437086c10e889a905b03e4834482b834e2ea240bc0f72b991c6e20b85068e1b1c9448d46d1847a0092248c4f30e461242367c41110f9186e2089786886f10dc39284f30aba186a349c1bb2171186e082953089bf1a4446789472d351366220825d078a047cbb744a997460ea45d34481adfa0dc223dc8630c551186b7397c087df08c494086b909520fba22fd7232fd90dae9bf963f2e461fea0bec81702f90bf639b905485d30e7423242bf8e8e4532099d2f1273a5e8202bcbab17fa05ac5ef404b857e304402b804b163e04cc60d808917ce5d7c49f8715273623945ec404b85d2015c20d82bf18221c5407188c504022f640998c1b0e4a012c03b910d063a2f1c1eb899707ee5e1c940841517cd012e17294710902455402583d710550ba602b841b057e30445da831f127e490c0998c1b2a7e570c5fa413380ae201c15f8c110e2a015c09984732e5a2f641b58725183504ce15f8c11176a04cc2fb8c1a82670afc5da8c11063e1c5423c80c7127e04cc17484d317b10ba6962924f057e015c20d8c110c820b3417e855301e61c6c279855d0e5a154444f820d08be171460b42bf80ae0ba415f8b1908c220240898c1288c32c64aad8bd3064603dcaa3436ba2b601dc8af42e990160afc38a851105d20dfca8080c706d6456c03b95d086d72f6c59083230d250ba617485f7174a5af458542e985d22edc5d28b0b08c203dc30d42e9adbe134c58742bf940e0afc60982e900be2f4a174d56f175e281c1f28c12857f202c503955b0e2a44448ad807722be1d1c3a2914922a6160c356871b0d064df4a1641878d8e0ff41b5408b837625aa02bc18700ae3044386893f12964b14457808b070e2f6450b83bf178d022e1c38bd90e2a10445fa84272dfe1ce41ad967117ce2c7c118841f059a1b44170847b1769015e0c3808b09b20afc29180568293052426f4057882255bc5d7864500ae1fa438782e907022f4a174d56f175e2fbc2228657100a57dc3ff8c0f0f0e3d542328da710b60e6cbe58be2857f022c291808b030e136432084111e4e015e4a588af070e25244138411142e0dc41cd8057179a1b3c5dc8739174a0afc5e581f7018e08c40ac82e880af55bc208894b115e0dc44a48827127e493c41681f702b211141cd8657100a57dc02b87ff0e5a0494aa988a12eba0e742fc8bf091432f747aa8be4905b2ea47aa88052bee2eca26cc52309b22c64208832b2c6a2fba2d2c1e90846007226cc4111e4e252c457838708560d6c58784d90a462c4a26cc93f249e3d540428405900a57da0c3c08b1802061c5d58bfb0c82105c18f8949104e07dc4a388cf127e1c54279855d2b02227c2d385f917f9061eab78bfb0a462c545f584312da215d438a8641119224fcbaf87e317be13cc78b8f832b02216c0638881030e16945fe408b8116101460d8c03182610ac1ad956f1641101626c84050ecf044c58a4405880a136604584d92ade300226cc08b09b255bc60846cfaade2f62045c08b0d9e300c6098bb7063e24fc4a5924f115e0e1c5ed842b142e2f246f988748d9f1b3c04544058822136420246cf8d9e2fec5d5831f127e490c97595d9179d1b3e26c84110a062f4c975976d114a285c5e144d988221362202d64d1631022e367808b080a2fdc5d48beb0e2a10e4321831f15be11e471a8327018e2f349598bbc880b1904218840518062edc38a84d315be11e45ed82cd11d110162028bab0bef17dcad1408b811610e43b38ba917d636fc5ee4767880a23745ef44058c821044ab284048e1b416c600408b98062edc215879501151b3e6088bfb18262ebc5f78645082e10b4b6085032aca303c5e996152cc21c3c3b686cf17c6520c6ec80c717860e8cbe846cfaeba179460646cd8fae4272351c63712e507f621584111361034e35186370cbe07f4069866111f2493cbe688f08d4718dc32f81fd01a6005c6a98d6d08220e94c00465f8a9e21ec01e45d5837617522a7c1fd002e06ec01e80d30cbe1a8c0cc854f070a23c2351ca371a1d197e6a98d2d082a065c1d0886d1ada153e40390ae892f18dcb0a41fd83fa125c01e80d3002e1a2431b81950a9e21846b644c38e1a22b224bc637002e034c01e84970d46130c2a7c66111f2493c24b80d32f9a197c2a7974116f91a8e2618d6d1a5a188e31b842b2cd611ba27ac16102c634aa24bc0d3002e18dc0fe84f50cc223e492786232f9a315a24ac495092e19d2311c637002e034c0fe84f50cc223ec4278ecd11f2493c29986228cbf)))) (q (q (ReplayFast.packedGroup 6 0xc0e19f84dd0a110b4e18f8bee84ef4a6c5d94107867e142401c833f0a12137426680ed0c6e041c13b8beb0fa22c5213bc6370b5e237c589426d90d62eac94d885a81db0cfc28480d305a608f400287dd083e03b419883091d8a1a2436294790f4d03b619f850901a60b4c076823d8fba1114700841f01ce156cbeb801c81db00140dd84cd067e142416987dd088a3804069841f059a08f407686c10e5e066473490af26e61ea43e487d70f725aaa11ec445083e0b34beb928105ce154c170801d26e61ee41a98303061e08f41ab835525de5a3c136875104ed156e20f82cd01ce035c48882e70aa6247401242d3867e142426e865b101a588c32d833f0a12137440682d30b861752169c4cd05a6034c19f8509083e0b3407382e70e1e104414c42d3867e142420f84dd05a639dc2ad42d3867e142426e82d286231f6c13683108ab718dc2ad401f8cc223e49278439263e37bcb71801f2dc9025e06b946501ca077408480968a9317342a4961a90c3034c00b886110b115b64798bfe89f72eac5718c0285a70b4c6a1856d1a910b4e0cb932d249e23e44dc8d77122e4e62083c42b08622faa04bc57f012d035e169810709f6035c062491d82120c0a150cfb9054242fa151d18f1fd60a8c8d046178c2e21ca03dc09504be01ea3ccc5fd0d7506763cc819c92371f341b4427789ee09dc2c7c1c70b1d09de85590a521423edc13b907691ef23dc60149178e4635da48ad0d523a6071c849430f87fa0cd40c0830e8a5f050c297813c92230b3420f965892170774100447b88f623c2483c0f929b923ce5f596c11805227637d82c290d73d545f5486197de5b04609485981a6303a41bc1412a920512284c45b039d0c060ac8ab2853b039c17241cf8156073c14e8cc908360c04a2e8cc72a9a5b044038cd4853b02ac41b829d1856103c31c81170856293c0e781c3107248b410885090292213c42b88a711f6252c22886630e9a5a6a284c42b0c7220e4108922d00b614244dc483781562d2c0e789e50c02333a180c0ab039e17d4668429d8156108c6e889ed19990236052808c8157073c18088590c6e395431b841907a602ac61c8417301a33f441b848f01ce338414e843110b623ec108866301e6155c0a048378c6e13345ad857b0cc623e441b924f1eaa3382055d4671c3e16f426680ab19c1216643d83008fa315ec48447038e8e1d342834301839e0c0442c842b0e061f44208863710c102aeb6081a716b602ac67e48618c0222723e8c7d10e07387c38189128fa3104431b83d311e626e41988703272a23ec92b8aaf0eda3a6c7678c1d064a2c92180c1cf060221ac70f886107a61f442088c2d301a5fd466d8a1701ce0fbc63f47d190d6387c215863707a617d48b98411186a6034bfa8cf90fa2039c1f78c8691e7133421584110c6e26e438193951fbe23ec0d39257169a30b4557832502f61db43fb8c7e90d71334208863710d5237e41c8f54913b1a1c5aa486b88564e547ef8195034e1a24bf74301860221ac3008ce690d7387c617811714a6107c4dc886711f6127466b4867886218dc3308fdf2c0623ec0d1884f099602dc6ea4301899a219c5a786370af60c04bd34867832a069c3448cd690b31f94676481d8bea00ca381c41f085618dc3308867103a23ea0a4c05b029207da351c0b70995153e2b8890883eb1db40fa41cf8a9e073c5e586a319a218dc18b97e319aa5ddc66346a3839e153c0c487e519a915b63198e548a9f073c5e58cc90856153c3518cd08a9f073c664854f139e33522a7c1cf1796153c3368c2b08561e8c20889b1198e108c30780ef0bd2110c34e856710d636d41cd870f0e0600342b6465f90b25d020e7c907039e18dc43d889c839f21ec0e783cd0c6e198432f883791f623e41e68419087620da32fc6370cc223ecbf18419053a30b20e7c65f0c6e4aec20c86612fc623ec47e88df109613347a1860f03320c5c0ac81cf1a062d6c670807f11e6322a483c907179e10ac4858ba50c722f3c4338661073620bc47d401f8b8e007a485c907179e10ac31b84110d0e603458780d117a5241e4858907122219b4489c42b12f630e2488c41f1221241e485841f122219b448388618d1218dc0ca8860922330bc31b8911093a4d0a488c661120a22bc47d92572fc6335c24b8869155e1c3c63f876d1bb1242e91a80d29213069c10b4907946e30b2480c67717490c0607c8b4e84a3094418046a5858200b49d746539baa5a6c06386a48893194c224480387761e9440148f79d1e2faa04fc09f02892246207889091eb0b3ca1748918c720bd23d6c4930981149e2e4913c85eb159c1cb420b832e149c10582f505e22242145c42b13cd054e12e8441078a1e943d697792be60a2cba18181020e04240a986f9004a027c1604383834e1e3c1c148f1886a550a475c1a72dae41a2474c4430f4a0f1c0d5c1ab2e95239e2159309114a229c92782110a0a083a472c20f0422237607f805b09952366807901d095e4012451c00b2d3d05360a6935e91130c9c6624887843a33ac18e8ca8835f06bc0d581189103028cb8a47e192a2216c515455998de1564633475d992a0cbc64f46a79a12357c1238cc489b3136408546758ac62bca2ffd115259a0e521ccd3e307310f3e76a82cf02fd0c0e1fe83351a2107060e0844e82df0b340b787e082f3) (q (ReplayFast.packedGroup 6 0x2ee055809701a6173401180bb087a03f45f18be90a9e392c5ee88f90782212207ec0d301560d3401180bb118a034c055831315c62eba05dc0ab012e034c05d8be30ada2fa205dc0d301560d3405580d30246008c07e80bb02061fd443041038156034c296812281fb02ac06985cd022e14b44ec87252bb24e644a881a501fa156a011c0d30156025c011884117f5008e0558023012e034c4f68be2804702ac06985cd0206008c20681f903fe0c4c5f781530bbe2f0c19397fa8207034c05581030b9a025c0e78be30822068a081c0ab01a6048c2ef82f0804702ac0698097099e02ac069802305562fea011c1030156025c06985cd05562f8c430840d0045040e05580d3048202ac04b80d302060aac5e982cb17c50906609838b17b507e6189860a834715c41cb412386262f4a081cbfb0a5a2f3a05dcbaf174a14b45db40ab83f218e4043841b07b2115c21280bb01ce02ac2ab814101e6580a055c0870836559c2b083d908ae0fdc05d80e705c20b9c081888101565f7c051936703f2109431c979d0e6e0ec2081c1f9010e106c1ec845707ee02ec07382e7084a18e4297814501e61f3a05dc609010e106c1ec8457084a196c2b097df03f218e42c285670cc65e7408188fb01e60d4c0e740878c1211ac26380d70c020e0c0fc8639022e159c33188fb109e495c17c823d2a6a4a6c93494b907da0b743b6865305aa048c05d808705f502ee31c866311f6495c934884f0f6e105c47c8aad1a32350c1a28431042e068c44d979d0176132a091c3c70f4a0c3c3b5824102450be631c866311f60be49aa849085f30b3431c866305f2234447d44c783f218e41c185670cc623ec92b860108d64a6c20f831f0dbd11ae300856703f20e0c31c866311f223ec927884f265611aa1c1c11703f2016e31c805a86ab104c47d8f7f12090d0e19088e685f729944338d0a85f318e453c410385f25e7207fc54b020603fc44f84c70b8e1d842cb42c9877201120fcc1f90cb60b2420092bb01c61a6217ad2dd2bd90b2617d83550ea207e4ab3863506aa0bd41648c3885f70d540fc97df07b2559c26d82fb18a6312c39280e70c6e1054a38870f0a0d0bee0fc835507b2136c31b841506861c9417d85070e1e51c4073878a8687559c63880e70e4e04140468c69068617d463d42fb8e4a0cbcb90838305f6573226dc1f907b2559c1aa82f5187230cc31b841501ce51c424bc70f2b750d5617a85088687232433a42f586e607e60fc80e31cf605bc211820125b248d4318815905ea0d54189849685eb07e40718e7b0c6248d496c816f0be6196c17a85712f3e03cc2ca42f58102208467b41f983f20bd431b923111f6495c741870285eb07e461d82f50686315c31a85711c9623ec465980d0e2a0f7cbce80f309b6107c16695a5004e1ea434880c70aa50d0e61d823d0a110bd60fc87e518bd0bc631b842b081a5e7cbfd866305e223ec482887f24ae22bcb3083432c4907e635b8637081a140c0fc82f5062630ca0fcc50303f2159c215840d067e5e7cbfd83970cc603cc1938905183a20e46da88af041e1c3c3e183db032a5d4447487a52bfa1b62281c567081a5e7cbfd866301e60c9c47d890524ae22bcb1287390736001c300838e83f310ac206857712260c84281839703f25a1c3bb85fd18ed15de2b3879a83f315dc0fc8c688f371034bcf97fb0cc603cc1938905115e589439c839b000e273c62946b793da1adc61f85f30303273c622842b0c6e20e410880f301ba039c20882cd088a56941868567246227e46da88fb064e1c3c92b8c1f05ca598412f9751046a1db401281810f360cea35bc5f3085620ac3ee8445047a380431b84110ace1adc9948327184520ae20f86370ace19fc63884111b6a039c4a6478b8bea31b22f9c081039d125e6b58267092e35b42f98d608ea35d7c49f92c511651c7e20895868b2b04f42ca81408e07180462c426187720982351c43111d513261e284c880f7042403d460b802e21622efc5670095175606f89108b9b18dc02545af839e334a26dc33f0a11037606e88f481570cfc055403d838600f2069c1c301a509964388264871b0c2c1c643b389b60eca2d2c1392d450b2620a82c88adb14b40e7456187b24da22adc4392c0507e631b81f889f710b4b3644c9888a1e94b1c44978ac2018a248cd772eba347a235c1cf2e06339a1c7ce8318990d5e3e5923086ab1e5c0e741ff873a07fa1a9c84f09921aba188ce551a3d0c3e1e39781088206ac01243038aae050a169c3c32be50a46235849c84ef10cc2484149927e25249278827041e493c108821b029106760bd842103d20cc4220819d15f909b638f855483f31c0c3c5405b8856105c33097991fbe23ec02d884f09da1a8c0fc4261866220ec0bf810783da0a4204bc33f0a1200e404b40ed8746120204bc303067e142408380ed083e0b3404b823d0c6e159c33188f911f6493c13080e311a6169494086830e5a0e3a130d257002e09dc136922d1eaa0b4c4154097860603b404b801710c227b42b640978cb60c0c406833f0a12041c20f82cd01ce035c94082e70aa61c5c1878f430ca2183c04b85010bbe0774084860b0af2098418887b8861f0cfc2848107083e0b3407382e70e1e4a0432d8303101a03b4888830f01da13ea187c30f064e2ef2187c32717462f242079565092d) (ReplayFast.packedGroup 6 0x3f69628353113d00863f28021000a02ac027809717d20b2c601840d002e0b347b2870f0531008600280210fca2c82010c06b0042021e31b801e8043013c1b9802100d607a40028b6b246a055c31b8b79034e1b2410b4021810e0084300806b049210b4206804f15b62dcc1e3976d03820ea45a140878c020e0a010c33f000a2b6c5cd81a1004101ae05584cc809f1f9402780ab08b600145ed81cf00d605a461c406b88b6001402780ab17b6073c165862319d9018e00286390c6631da027c0630226013a031c4cd00d6001402780631a0618dc300865f17b5018e2bd8063039d01ae24f804f88b618dc0028828804300145ca831316d50016706800500d6008404b804f0fba1114700805b130a021c2668a0d120a22bc47c924f1eaa285c59d400580d6008404b8985010e0014166841f0fba1114700865b04621d4c39492812a1e03f4b2793712c7e1c3c251830d0ff2009c1c6844924e503f64c28021012e021c03582cd083e11143a992812c7e4dc42f5838d0619013e3ee806b00421114700809700b6261420f804f0c6e48c404384cd11f223ec9278f550a69039620f82311c9e1ee4a87405b883e0ee408382610662514c41d86d0809f00844c28097010e133403587dd03d248d418486370ace198c47c924f1eaa2db43168d40804303f403580ab022e0084072804f00b6005c336818080b7016c5d340fd8042039431b804f08561044343805b164d03961879235009e10ac0108637082260343438b62809f00844c2806b0c6e013c055801717be159c91888f911f6039c927884f24ae4cb468585c118765fcc14192690f6e54d468c870f0eda056431281532df1013e01089850c6e29945af857b0cc623e447d84cd249e4b1442792570a2603e432f83df041a2264c0687e7034a067c38987111a2e48d461d8dd50f6e032c064804f081620fc0b6876f052a125413640bb883e5684401406b8a12008603581690042103403583ab01f900860108985017601ac06981c308b630bc22284150c6e159c56d86631b6a316447c88fb0e1e1934927925701ce0b3499687e705ce0b94623876d07da1e940a985d90c4a14f4a65861f07261f5cae340bb80d602ec1c284cc817701ac0b48021130a01ac31b8b2b0cbe1332040c42706a901ae1318215010201ac3e58e0c80d711142158637002e02ac20680212462159c41c89052f3e48b445780f3032a039c16687392c4a5694186813d17520e6c035877e8103085413180ab004205dc04080bb0bd20392040c0811749098e266821500420b4c2b382630c6e198c48288af081a0cfc179979f0f965894079887509510b4e010836b0c6e5fdc20681ff0c6e0d5c215863700422ca43d288390ace48b44fc8195064e0b4c591436b8c6e5fdc31b835707022c92179c40d03fe2ea433b8b1285e318dc2bd832b05e6198a131c26320be2402131cb0b12ca0d0c58742158042261410a84cd01562eac5ff975d0bd22ff210ac021130a18dc20a8adb042a02ac00b8bab17fa039c22d92310ace2f3c47c88fb1b6a493c42792570e1e0b9443597d90fce054c0ac876d0bb2189210ac9850042085420a86370042261432d826305e215a43318db511f61c3c3898711109e495c3f387710c022eac4e497d90d5e03e40b3815d018e032424a933909e24b5a178c6011629098e56d86370b8600844c2838317fa316413185690f4a0f1c35e80f9000623ecbd385c92e1a06542ff42158cb618dc2b3858b042a198c1cb8313078e23ec62b970d222d098e1c187d11a85085631b838b062615ec4848d4082ef18dc410817680430c3c010417781022f5207ec4c32c4903960408bd68043039401092350ace18dc3318905115e1ce4206842b05e25e7cb1280f30752144c1898b71042a21d45a940e5a46a008431b8adb0856103434386a0804300842f489850c6e0dac00b80e50846105456d87970ace03f46734021882a0dac00b80e507622614211802108b6159c67480fd929a36d2010c98506d6005c072841508461094328820902ee391431b866111f6495c3f4870f08460dac00b80e52516198447e884b11f2493c328820902b202ac4c280212c365d1407e80f307360eb43d286d91902098c1758f64884b02ac22d85671b6a25345e743b1930a0dac05586370cc223e447d924f24ae3a0c5fe8d730042586c7aa8ce701e60ce46a1436b930a0dac91a839686d718041b5439781a60c4c5fd438b86262df21b5d23506d50e0e56d8b7e86d7261419f863706d623ec92b83130dbd0dae4dc866316fe15cc6b543538b8a15421a6c209030a0ce2187d235002d0beebb4825d01e90be6166836a85974aec00b42ab88562bb20e9c1d30e610906327949e825f03e409794f9041907e61eb909c83471284a9d86850f09048ea1a92f3020701cc09e40fd839e335c3548bce8177105431b80170156159c44892311b6a23ec47f89050e1e039c42792572e1a231c45787b72cc2114c0ac876d0e9617f43128bd108ea1eb2011c169062e0e1462f40178156034c00b80230c16025c1898be48047034c055809701762f8c56d8c0d00465e4c5d7402381a602ac05d85cd004603f45e985df0cc65fe447d40fd81a602ac2e68796817702ac04b80bb0046034c1898e4b301a23e41ef924f041e3d540ca896f17b902ee055801701a6025c05d81f917c9))) (q (ReplayFast.packedGroup 6 0x319cbae8d84825b103c08381c08253001469c96c11a25041eb8683a910b65ce400340ffacde050207ec64914e900fe215840f007d03ae97588a481a700149ec40cb9d0632fa060c4450de21ec425540abaad651c2035c01f1039014e002805316d100860028e10803f007c01095d5000a00841e9801f2bce05ec0f4955300d6545c93681830c324f6416684450f523804360406b800a00840bd860f003e0f4c0ce95e717062e4c5bb84110c82069c0558ba100d61db435f8ecf168e0cb41d195828157001401095e7003e2e0c215819d16ee069c0bd860f1726025c10980f307a6554c0f484450f524b4a04bd26b10b50086303802081135d7c36f4021803e0dcc01080051a3a3dc45b44021803e0dcc010404f800a4bb2010c0212f060224010800516ee0e74197804f000a109c00f905b127e493c921888f1d1e0b345d08445034e41a4b95837c811348d401084151ed6001400f8b930c82416c215893f1296493c92188af08fe2d1c0448ba12b661e1cbbc95f10a550226002801f09920fb427982052bea2e62043c4a10db6068a040ce832e490086002801f170610549ec8021018200146a38f27127e493c4164021800a108c1e388e90f4a5e0431f82411aea18f4741893f2bea13cc060401f8c0e001400f80210b5e2d64031c0050111008600f802100c6001426281c3010e519ca8b80c7012e02044468725102e3552040c0052ce6357c6cc80f720d2216c42f88cb24ae20f4442891f0101025e0028b772d822e82043c00516d2344c69e80f72ec901ae83287e680c7001400f8063011201aa040c3230aea1c54793812d0a2a1d641f180eb05fd01ae002801f0042018c5bb8005034e108491a8b93040a2e642c9847a804316f4002801f00c610840bd8e3915fa1db40358089000a2e0c5d08b9908220082035c42102f60f1ca2981e91fba0b5ca8b4063800a50f45b440539d062e6200fc601082a007c7b580050c0e014c5cc4057882a0cbcb57906880a7001431e85930c0e3a0c49f889f09e6013e91a8b92803f181c002801f19d639b42628d011a123a0c49f92431d1e16f466f401fa5b2001402780f7082a007c262923500a63a0c49f924f20d216f46af97871aa9014e0028d9f2f0e364200fd235003d013e002841517062d6473684c517322e843bb80218c7a549caec401f800a35bc5c18ceb1aea03e427985930c76236c09440178f5658e2002c017012e18dc002801f00d5001600b8097009e575432d80ab000a20347628ec70612008431b806b00a610ac33b88df16f1014e00b809700d602ac02795d5000a2e143e88d48804318dc00b80970156013caea8021000a2cdcbfb8c5e802f005c02b86392686015cbfc804e802f014c02b8639002e0014336831080a7005c02980ab00ae018c31c867f17bd018e0028d1f0cda2fa202bc021002e18dc0028e551889014e02b816d00a5015e02b80530c6e005c010804f0b5a2c9a02bc053002e0084002816d1889014e31b8053002e001432d880d010e0204065841700ae018c330829911f61c3c42792570f6e37549348159018e1db431284830d75021e040808700d5032e00b8021164e056c61d4081802e00840028b6b188a19dc68f406381a61a345ef40578c72005c33f8b5e80a71f9400b8021000a196c5b58a871a6e3114031857b04ae2fa426689390b260a0c0b692bd11f223ec47f87130e22347c406876d0ede238c42788c713125ee43db839b019603240af85ab092a172c3c387db0dda18242608d28807b0574921924f08725b8cb7295d70fde086c07f402381ce4ad200bc7e5007a005c31c88ef0c7202ac0278005127223ec42792570f961abcb4d8c03018e0d2200bc03d0042001408380170bd231ea00bc4150c6e00140558021176e005c027866111f6495c3f4870f01ce4ad4011403d807a014c3008057010205b431c866111f6213c2cf88f924860014b86851911ee1332040c4cd007a014c02b86370cc223e4921860100423a3c18b8ba880af00f4029805702da18040108005176e314c59b83a1099a18dc00280210336074c2fe8c6880af00f4029860100ae00140b4893917ee02046014057804210540028bb718be0eac31b80fc80a7014c1e09429009d014e01e80050cb620343cc403d809e18dc01e81770cc223e447d89052486213c45780530826133435797031d1e031c14c970d0e1e138495a8d4280a7008431b81770cc223ec92b88f9248600f41c78e8f099900f60108637009e05dc33088fb120a213c45780530826167c35797d9018e00f414c970d0e1e138495a8056807b18dc0bb866100a600f40c0842d06a9060631b866111f6014c92b87df2e1a0f1c2b480050cb62034ba491d280a71334010863702ee014c33088f9249e2b6c5228bb080a718dc0278181081a10b427d931f07521c74bb48052830300840278adb144631620bbc021000a1de4083817705e212420bbc10702db013c20d85991271041e010800515b631da07ec021000a6004629405380422b6c612403d9446013a010c005004248d401e402180a6044c0104053800a03f404b8be9082a041c010804f059a3d943878052820f001407e8097099d03f691a8021022603f431a8423000a1b5473682411ae2031c19582aa81fb11b4bfb806b000a144c2b480f90e6210c4bd388f901fa13cc6b885bd1aad) (q (ReplayFast.packedGroup 6 0x55c44a892572ebe4ae40778424860b201c187846b0a7224fcbaf9235060914e60cb924f11e2556c23142778442085413b82828a6b0fcc4af85ae8a5f1c5421241afa8521cdc25391d082d306bc0b4452d81ce0fba295c4210f11146622282cd0b82038c211818128150d7624f9196847308e41ae4011883e102448c801101be09e21dec25103e6510c1de4515815e50b2289c1cf048e0f12284c7190f261d1c3a792228a071c540ff415b82b6028213cc3ed04f113d607384f50a7113ee12b871b030513d6a5c829c89b70cd41e99636899f024c0518274899b18041c544c7a656073a262c1a70505130e0cc860c800b001443e44c1800a5cba255c0050ab1129e0029752894700143ae449f800a221a24dc0051111125600286a6843b001410e404b800a012a126c00504990c160028304892300146ad4483800a3fba23dc00527b911d600296708637001418d4471800a4f5a236c005134511ae0028b7688c700145ac445b800a2f62229c005160911260028b82884b00145c9440b800a366a1f9c00519bd0f8e0028c5087bf001468943d5800a35521e7c0051a9d0f160028d46878700146af43b9800a36121d8c00517310e5e0028d90871f001460a438d800a35621c5c0051ae90e0e0028d0086df00146cf436b800a36221abc00518f10d560028d7886a700146d04349800a30021a2c00515750cb60028d6e862f00146b34313800a29fa188c0051a5d0c3e0028b6885ff00145f342fb800a34d2179c0051a710bc60028d1c85d3001469e42db800a27a216bc005182d0b4e0028bf48597001460d42c7800a2ed215ec00518110ac60028a48855700145e342a7800a330214cc00519290a560028c888507001464f426d800a32a2131c00518b909860028c7c84af00146334251800a31ba124c005188509060028c74846b001459a4221800a331210bc005184d08560028cba842700145a3420d800a32ca102c005163d07fe0028cfa83e7001461b41d3800a34120e7c00519d507060028d7c834700146cc419f800a2e820cec0051a11060e0028d8c81eb001456a40bd800a3602054c005171502860028d2680cb0014679402d8786005c17d95c1254500761e88efe802f5da400e802d03020fb443a825d078a219437d8801058202a400b402d803a5da4016818107da060a016c01d2ed206041f6802d015e1324972402d803a5da40c083ed04ba00b405083c30d4a4e3a016c01d05ca4bfcbb480bd005a0b3443a819d028a001443a82cd2ed2007494081810836108c05e802d05ca08d497f804b29d20fb412e82b101ea4e3c0329393033e068c0e085f9000a5db46cc41c189ea31c462b8c3f1b9231aa0d1d081210612cc83f419f98c2360c6b08ac51a410676220819d1fc602b20ced4e90e0e01947e28b86805b5da400e823305ca097493a86ad078a00b205ec8752ed2162409c801d03020fb412e80bd030709742208dae817b0f14160401784ba4e3c2208017260d007600e83c501c621d49b8806f10021f04295401d90ea097400e82db0eaa02f409a974e81e310b451d401daed221d412e82cd088203c4084800f02320cdc00e8409253e49d41f940f1817a03c4a9b93752e9e07cc11992750d5a0af20c0c2cd2efe4a2a0bdc5630de505b6402816d02ef1114a7540cb800a1bec10e80cb198a05dc23840cb800a1bec1958b47043a05dc065894b115e0dc2065c0050df6416c65d823d0bfa032c64a41778c1200142238bc72ce20eac01c8c9482db173caf541698462107c94083cf28a5057e0028b8316ee0e745b4413f87d651ba094c06d094d035e08b841b07aa4b3cbef936115820fd41fb812904625f1c11083632476035c0b887c72d4e553c36c80ae825b0014b5d4129819e4b3c21f8ac10e6e0014b5d8005064644343928601054d04061ea87d31001035e94091a70f8e2002067c11700d502e635984628103192c7814019800e00146bc800519d6041468e872711ae35bc073808d1ace19d446a92570101001e00280070c0e045c00c80b914fe310c69c8d1308ca0d0c7aa839b1fde16bc42d80a31c9e233492b929b2a6a0c7c93482dd2ae608cc697876d05aa035c08581250676009205cc0190c0e02e4002841118f207fc62840b9800a181c00c88a1022e10ac041c6450822589cbe8886f03c6229445387710eea1c4438a88830436213c3db815d02ce0d1444d80b9019e20cc205881101060404190872104a100660028607022e006453f8c4308560d0c2d780a1192a285c083c8a5114e493c472409191ba083a00cc005000e181c00c813f0122309c21583a9064e2144b8b4091878e001c3d280190886041c1e3841102bd006600280070c0e00641c08c36803310ac22187a5078e0dbc20887ed022e191400c8321070e2b7cb4388a5114e1c3c38887150e261dc410d884f2e1a37543db9195018e05740b3834511360b1416382e7019e0fb441983910122102c04192cd0ce6126c8c74019800a5d743008d00800f00143038007003204a469e401988560064bab9571000a36841748d5e8033001463c8c7d04923142003c0050822001c69e8c43007e370c2d780a11929001e00283c7082220340b4812d18fa00646e180f3000d04b6002842b0142041c0968889232d05a6002842b2ea61cdc8dc8321186e5d9c684415f90da150c240415b800a) (ReplayFast.packedGroup 6 0x3c422483811d8a118c22282cd03ea0f4ca2d805d2242039401e41f5861e5d7430083b081e300c404b83d9087e4b1a018c097046a067c11f8463060a00c41e9819f0892105c3229689101a3b140ab846b074655943f881f5042500f623583a3042500c62248463082e1914187975d060603c4b13881f114a00c401e4303861e11241d4830302bd0c161b98462847f10ec0cf4097846a081411f8097084a105c182819f074e11245628a8b061e11ac1dd8291049e13841d7821308ce118c41787e0874f0e9c18783cd08761136bdf8462887711b428243a78c8a1ba4bf08195032e00cc235843b07821eac1c983ed2a7d0c16322823f040a0c140c4887b010a5f841874305847e0814224841715720c3c20f830508c60e9c1d885e9010a37ec39a885b093a11aa1d3cab9061e130c5448033075e15e40728212860b11b41a14097812e08d2181d76d0425025e10280970bd2105c1d8917110ae252c181905b08910c0e0c485f7033d025e04b823f886210ac21c846b08925ddc0cf4097840a02143218dfb2fc20c3c11f846309ba025c224423f840a02146fd830510bd004611e84450baa1f74700852525a61cb446982cd061a107c062801104be196c0768511047e3f8c38e83031846315c625842b064e0e8c208844d1156247c0a185570b061d5c3778c60860708f422285d50fba380429292d30e5a234c20f80ed0a2208fc32b8181018e530432086cf0e2a15740138dbb0b2218bc3238c590b26101462d423f81da17543ee84451c021494166823d083e03140088fe325a6060406383a709e608fc3228dd510a6233c1818516874f08f40768511059a1f74222841f0baa380429280c50022196c9698181018e0c3412f83a71a823754426924f1eaa10146b643a78a22107c24083a70a9d08fe38782e3047e05b2076c5d50fba11147008525059a0c3411e841f018a004432d825f25a60604063872d11a6179c26e944309be085419680ed07a9179e2ea87dd088a3804292823d083e4b4c0c080c70e5a234c12886410e2a1a44467894720b613741314011801e0042209c2630826039c27e82508827104c12487dd2fae179c452924f26564cb40f9830907c5179e43482628827070c2f3833f04c60ebc33a907b082606322f3c5e70ceb1304209c4130bd20d5a209c41304c60ebc33a45e78826098c1d785e706ae19d6193828a8bcf0cfc13d81c307ba104c131833f0cea1f5419385e704ae1bbc88545e783860c9c83c85e7031919d61d7932f04c215ec944467388260bc420782488827103420982628cdb0bc4131979107150d46218889b058a0d42183d27501ce4a02147c11907dd08e621081e90662110c7ee87b10de20bac1c986e3060e1c2c03a8275051e08e41b24663a6560584a99464d8c261124336864d0c9e1944339834900c618de196844901a60bc431b84150886198c1918329039e005c1364673889201ac326c0630c9919b622483550cda018c178466d88920cfc336806b0c9b098cb6f862d0c9a0cb2336c34914b20e2c327864d04c65b7c19646638892034c3d1931d2a95171e2e384b90966430a330d1af0e7e46c213ed10104fa43b232fd5cb2b45196e2209574860f0c1c175439988820e62329c2950b5e0ea40e7463fa0461cf4812463b8c7618fc90e84ad23ed18fe25984af23dd18ee90291e50972483a2afc27b0abd18e61d283ab07bd18de178838b12be0f1231ac2bd01420eac18b463381420c5c1dc8dc9030514d622d853507050c6e0b182fa86330c6c22484630632084a316c2f104c65d741c546258dee0e2a311c3210a06188a0c3c41f05ca061c1704623864218640f945718e6e15c230cc64508221fa427586191296056445783870f0221a41f982950c3f0edc37246198c8a10443f484eb1296058445783870b5d183e17f83a90555183607381fe8b4f190482d8947119e1c542ae958109e6252441389bd0b4e563a282c7252bb24e64925850512a1182e8e7860b23b61d248eb460ba39e182c3a191d48c171cfc8e74335883e0cd43be83648a771c2429d45ff84c60cb41c5871502c613aa27ec41109f917ce362880c8bbf177c0e745eb869252cc22d45df83fa0fca2ecc21b0702084410788dd03e5112e21584110896229c92b905b070207fa01ac26d068a00d40e740fd8b0203f226bc4d7286917462dd814c8b9f2f7c3bb8bfc8b9b06449d645cba14e172c7e845399d0e14e22e5c1c52109171e86890cd095a431a1d3c5c7075e0e9c6a045c799460e9464d45c58856171226fc71509bd171620894ec8b7b0e0467744fd8ba2285a08ec42b086a073a01ac035065900fe1368295007e085a062c2cf01aa031427e811c83eb21340fa87e684471284a9d86e1044516b6216962c88d310742344471864211c40f98ab90b5d167e1a4832108b5166608c880e8b2f0e8417445958832274a2c5d5c3078915ee39182608ae320342b8457791b215dc25b84b123e915de90584bd23c515ce25387370ae3127c8dc456d8e6e280c8864569901609ba2b3d56f18610a461dd8331114a0a444534561af9a0e9492788a506e1156e40382e88ab3201c02745518d6a0d922a7c6070095152e2f680848a8713dc7db81cb20ed14f6157978e8a7339046d481c51cd10c1641288b281df03bc035820481df11ac187895f0762193c2188305033e))))) (q (q (q (ReplayFast.packedGroup 6 0x8d61128c0b0422022c0c1864b278a11a40ac80b30d5254a46944211844a302c6c58183042235a440582351a520f340cc823d196a08fe13780b303765b6a11ec18310164df211ac18310161914481955b19e9084620b82251816362cbe6873b070a216c1cd882f1a51083e1079733042108963038182843f1284342868325e6004c00a89e083ff13dc2c7854283f741fc81e854d210d07de0cc8197193907d60fa83af075a0bc20fac26d07560a620d7c1af058e0bfc0b5838e835f130418d8248834b171c86890c5095e432a0d0c1e902ad0526215835a825b3dc45a8408b84ae181c0968c5504ae0684632814901665b046348809011505260968c5504ae202c1e0812d016a3152096c12d034205240af8256834317b412b417f8a4602ca0a4c41104ae05246348a8b0c0e2eb20a4c25703422294453924f24ae3d546328149187a3a0c0d2414982fe052463041a58bca318a0a4c23d029106860bf8c610e720e1c61e823d186105fe213905b06b2252c19088af18621ce40088c3c820f10ac083415f8166181c0804149870230c205bc42b0822494c22888a5114e493c10d884f041e37540d280b701f2132a096c4111ed62cb2091d56f00d50406047842b0202048c0968149070e0dc42378567073655bc0228c3c8293229492797cd2ade3192096d56f1759048e2088033024610ac04784112f9a1cec1c2924f07362294228832b255a01145b04101885610440808033025a2ae4be681990e76216c92788b5075e213c92b88a502b23754934969b0a8a031c3b6870f16c23d2c59f412d8822048e7b58b16820310ac04781170202274402580e72fae0d0c5e8830917c2020c1d4852317825db4605410188562ae4080885b114e5f341b88a171a4a0e6c23e8cb0820310ac55c808f0822213c6ea80c702021cec69297d706120e0467841018c8a104442781f7075e0e6c0ac842b157220bc648884f0c3e03be2fc80ee81670f3c059812d1a7e10440918bed02023534be6873b070a216c1d78d0d193255bc1189535189104b60a48d4b079e202caad812c82930f3c05986490b02181c5f694011016556c2f6892d0376510454d8a03215102ce0af8cd916de5af40a48d3f08362dbc1e78d511b7a5dd4aef8c9901662fb403f8bed079e2b4c0c4836d28823eda0afc3cf0292144469f414988562dbc2089277085650dc5b7412d89a63362091c607079d046e2028006820317b41e740f78bca1222077c1ef043e1eda06bc0d708b603bc300838281df03bc0ff864101ae116c1e3842b088e105419f975d1d061ddc0f9893f128a252c035924f11c222bc2278653014617d40e98593041e06542d881e681df035c22d80ef07065d740f985c100d503be19f80d708b606840f9842b088e1054077844f2e1a216c9fc846301e317d400340ef888e229492793f908c6386c2f4800681af0e140e98dcb0bd20e0a055c0ef0059025e04b80ab0202559c016841b01ee04b406b970504c1035e04b81012ace03dc055802d01e210f406b827b025a0f64194812324920e7c783811b280a0be2096c3e307ca0f0a07bc09701560404ab3802d01ee0f0cb5e83f281ef025c055802d2ace04b406b8097015600b407881012ace0f64123832904f603dcb5e952b073e0ba2080d54d100e0402091c3e5049104060558097005a288c08880f9094e0bf206bd56701ae088404b8217015600b4b5e83e50529035e04b80ab01ae00b2078c09701560336031802c8157033405180ab2baa5f7c0498271014a0274948843f07ee0fd41e5954d08361cdc078813b02721614173942f0db205fca3f836709b61e7409187c70dd503c6066809d01564a441fa83cb2a9a10fcac480a50836089424695d5094e1cdc05197df012609c41fb809701e20b9c0a0870f01e604540618101035e462c8d48495050a0dd41414101820214dc318856309f504062b184ab0c8a13ea078c0d502fe0d8c1b382df0f8e142488640cd81564a4421f83f72baa0f2cbef954d019a04040a495db01ca04f407388c2819b08c4940967d113a039c2c280e48157033405583d9252a10fc20d93692fbe553407894d5020205263e9957682030a0c14a822114d617d415340f187b24a5421f841b26d2129c39b954d019a02ac1fb97df022e025c3e9881b25960394461857f01ce0b9c52385770306019407a850504ad03960a2814301aa5a72066c0ab07b255344e383d9252a0fdc20d82e101ce0b8c0579369018e5f7c04b82730c120332055c3d9252a10fc1fb841b26d25f7c04b8093013a029405182710156031c073813b01ca0b8c066c51504fe0332072c1d52e2a090c9f287930a12158c2b640cd842e22e410a409787b201ac20080e3027a051470f97df02de48d4aa6899728e20fdc41a8585015e040417a405d80d600b202dc40f2cc25a6c3b6870f0fee3a6c0ac81fb0f7d00f6322840f08a25a1c453876d109e1b9c3fb403190de2a2494485ad03c61d6c37f878d019900b6018802d084a134c0168425012e08d4231803d07b2201c347403d8386112493588d5007a11ac27e83bf042500f6224926b114e103c2158643063e1ce42d38148805b00c404b8235007a201c22483810856118c02d830f01060ea40af802d0425016e22287dd07a6380402d846b00ba084c1d18465103901760728231066900f60188097046a) (q (ReplayFast.packedGroup 6 0x22c20b831717f202a442d884f22e2358a054c03d00ca2fe401e80650b8602f418b40a1a2121d0c886407f8bda0c5a03bc03d00ca181c18b406580fe01dc03280a9008a03bc045407f81ea019420c80a91016556ca9e85ed01422f440598a6b00fd028613780b3265a217441181970792556c07480a9079a028403f823f02ca32ba07ac065101602a408080f51815040607480651016011404580771c56361c07ac43f0c4103a62fc806480ef213492780650142202c03b80bd2ab64cac67840bd9eaa291405e407780ca202c03b40bd8166148c0cd40a18bda019203bc0a92ab64cac5e8406580ca01dc05980a9057a0114045880703065b04308828506d5019605e8077016610c405482bd032e03d4022808b01d2060c28280650dd210f405040e980ee02cc21880a9057a01140458645087e0c541b597e1014318840504077808a022c05e864501520af407a865d00ca10d4282818300ee4cbc1b597e104de028203bc0bd008a022c07a865d00ca141403b40bd81520af4022808b022e013c12681610f6e213440392432b46060a054c607012d01fe022808b159e00cc67881170a0901de4038182808b48d402280bd00fe011401e831700ee0cfc40c824c80ef011405e80a100ee01fe269806480ef00f418b841d2a7e02cc20a8473087a201cbaf837903050116022880b007a01dc67184d31ac101de01e80772ade2dea03bc03d1ac20bb43208077011e192c0f4811700d615d40258589022603e42798d690cae414422f807f25ea18bc2c8862b113e218c49f89b51e2d01fe211864b002a0024038807310aa11548a08fcd21ee44c429882df00fe3a2c892861721cd01de022880b007a1c546b04045aade00f402280a907d653fc06380771ac235a42eb8b7a80ef192c05483eb08aa0fdcab78045087a02d403b915b05c6529c06cd755222101de03b822681534b2401e956f008a35a40478b7b0c9607a4b5e8ce3059a108c42a80d90812115407491112492053c194802504be3282022c64b0cae1624338403d807a0114054808b0202416c38a894b08f213ac45780c702b20e1c27e8371021e320c1cd85e11995040608d80450b7902a6080956f0151046e05481010b02192450e803c82030e04022812c807b02a401e81d0808b3dc401e8045171a02a4ab7808b085600f40cd81011a522ae42fa8c0a820302a4ab7808b007a107c01c848101660e941d18c0b02f232d2022c0a902021f74215956f02462c5c208811b2c4a11bcb3b839b16c20114059411b815255bc0918b17085622949278dfb080a00ca087c149015104060458101114e046c1668a17167e056c5b092810462031c087923a82b702a439c840502bd046e05480110236148c05988130e722f8208dc0110152111c08d41018116056c080842b0105040692b969b0e1e004482d80a91a421604a40810109e9020eb86808282b7495c934876d2d361c3c4c58091249e229450b83710d962cfc1cd884716c1024621580911ef1052639c817e820312140b640f1876e11f2058c385047900f6058803d064e48d4b3a808a816300f4193842d02b602c4045840f287102c60ad803d064e03c4054806b00960524b5e8101016233bc05985e51afe06846e48d20829305240adc03d01e213f45c3403d81e200f459f815b029232b20adc0f1007a2cfcb26840f246a022a01ec42d007a022cace840f085a1144270832b07365bac4a880f1085a5d5c4178b60807b48d401e808b2b6203c421680a9170e1044793835912964ab44578123002e113c02583a5016500f6078842d007a02cc0ad8b8706b2005c956415b885a0d6c38081cc807b10b407880a902b60cac1ad82252d8200f401985e50421056e21680f1170e1c5423c81e3018e0e6c1ce83ef16c103c6078840f085a5bac4a884ed0e46045c92688dd273103c6054956f011502a622380f10152018c0ad806b0c6a0836195961e82b710ac078824d011602a40318ab902b6180415e40f1888e023c1218381041a01940598247059203c2123c38100ca05bc121420d84860e04032820d02de022a106c243048e0e741d180a102f20832123c42b022e020c240841f0141090e1218183057a104412b842b05020dac39d8dfb075e493c10688a502a6091a140c281050b17a41dc428184ae090c0c186f1057a023c6e580a10d121b141dd8239036606d4371808b051e0464beb94ce84af0af40fe80b280630e942168411157200c2121c42d057a104454580b3048604041b5820d070a37ec050924f08ce2294123c38700c9090e20882bd151602cc223805f00ca090c31a83af08ce0832121c05f00ca104454580b30f561fb4223886d032a15042f48632847b179401942358cae2024496422590ae252c42788a7085a103c1278f8f24d25a6c22783250eda1c3c1cd8cad039a211c05987391a41084669097031afd07462f6819a82030ebc208873b06d6070c2088735020202ca0e6ccad002e33ba0cdc2110116066c0e68e771a5107361128c0b1b1607341c28d68839b08946058d8b0332060c108808b082a192c9e2846902b202cc0dd843107420cbc7aa909d039a216c42e83d71116224c65a834f05020df20cdc2251816362c6c3819b14b234a20cdcd8b044a302c108808b046a35a40c18101084210440c1864b0166066c1d2845502b2074442588a92dfd) (ReplayFast.packedGroup 6 0x12320e3c57d266100f6377803c836b12f401e41b38ac600f20d8c4bb007906be25c803c834b12dc01e41a1896a00f20cfc4b30079063e258803c831312bc01e4183895a00f2086c4bf007902f697780bc80ff0cc403f40578862015a076c42b1169037e01a822281b710844854007888e001a04fc0df013d035e327834c818307642e840bb885e082a035c5b52b6e568a01ac5ed0bd2035c05d802d006a06240768183017600b406b832b26de02ecb91803500d620540c78189005a035c076832b0336013c32880db08aa04341f6806f01821f5c0329102833700b4088818381f25bd2035c0d7017600d40c4806b01db19cc7b5802c81af02ec01a86590312035c03583490bd248d431b40d7831200d406b40bb806a062407680bb01af17a431640bb885600d408b80bb01da060c0a9818b0f46035c0c486732632066c227847f08de0e6c15581b10efd066e21588a5114e086c92b8e83020e17a4120418b8626092407482988307062401a80ed0ce602ec22281170bea04542158065089e2294927817f07be4cb417f417f8856113c452821b02fe0b4c55c83e282ff0cbc4528351020e0b1a08ac2f1078a0d24460826282130bc41e2838b1b9a098a076c0bb26321cb42e088d280cb18e403240d7836a0424134839881a30eacb4a40bb8bea02ec01a818901a20e0405d40d188b602ac2ef40bb806a062417885e907163a0c49f924f098d02ae06b85ae806b02ec05583bb07a60f442f68189006a03442f4842b08220e6c22788a724ae03b4b0a870f0022127c789811481db104431e886d071e065c1c640d1831217b405583d107a602ec06882c70826085a068c0bb006a02ac208842b0736113c452821b022e041a01ac5ed0156062401a817f04c500d605583d30bda06241a480bb07760f140cb8431073600d4180852a806b03442f6818901560f44222803481a302ac3eb8314817717b402940ab8bda014c0c180d101da17b42fa80ab0cb206242cf83210176177a0c1c0d101da17b42fa81170156060c2158411031611420c1c2390305062e452924f114e104421585d8830710ac295811481db17b407685ed031202ac0c182630a5600d407185e0830706242f685f5069202ac32c818b0176060c23a9102830707bc0c1418b83de127c0c1c7f70a5a1e0c2ff414d870207ca055c5f101550456025835908960e941ea40ab8bda014c05580d18bda03b2055c5ed031217d406885e92dd202ac9dc93570d8a043c17b88a3022a062a087c5df08b502ae2f480ab0bea034401e814d021e0ccc3e9935f2b6a1c1a0a6c0d10bea1e8c2f480ab007a110ca5081b3029a56d43e98706821f5ba40c485ed0cb21e8c087869b07d60d7c2f1890f0fa61674be0827f2b6a496c01f410f8d36178c3e4846081a317b408780d100a505d6a5c805c821f17d402585ed0156161401e815903121e8c2e181830bd24c94087823902ea177c3e4819b00ba1d8c0cf419b8b0a00f42b193b90336565c24f86d2833f158c31d8773034a0ddc1e283e707a9066e25280af0dc204620c1c7d30155043e02585ff08560ef43db840f109e229c3118450815717b43d1825b062a0fd41f58183021e066ca0480ab0b19066e12d87a32bee4cbc2f681890fb617d41b0969708ea0d720c1d7b32829043e2fa831507d60fd412d932f007a17b40c487a303061f6c2df804f021e00b4055847483071f3436b97b31d361bf20bfc3bb07a60e6c0c485e9082e17b41a483c514da0e2a0bdc60700590596027802c82bf17e433586672979056e2bf857d0059053e16a8e4f021505263918220825b159401e4123a46a012a08cc5090f2619843c987430e9246d207dc1c7215d03be08c85250281028607780fb0141046e08c83fa822b006c00a8114821f474c8e184b923b104062b7803c81f71d3c35540f581ea1d243a5910881eb442c3a6913e81df442c15f913e81d3041c50b4051807a014489740bda59a504c18640b3883e110c98887a504ca101a055c23107ea0fdc7049589060d02a6249803c811702a4247808a8153022c054806307be10cc2ac82e88153018c0e180a90b5e02ac17480632dbe0c44392832303de045c2b5957101f64aac2db953112a21c3c06384f1109e4ce40d787b68157156404540a980c6022c20d804f25362544ab8855a8117018c17881ef0ce60caca1c806308560bc203fc3bb2fa501de0fa860f06910196169839d05fd0176277817b0079014e031802c808b11dc01e402d80a600b402283bb00ba01fc34486c5047201d49c58045005a014c71c83b100ba08141dd806500fe08e4042863d08421124aca876d2cc201dc49f407f833e01140168053246a10940f4815708c6019430d844880cb0114032887b033d01960228053076a017c03240778c7a164c0cc924f11c6152444f405380a601dc042405380a617d4102405388d6014c0c481fd089101de235802d003e081403b8053005a0114210859a80ef15842244053833e11ac022802d00a60f3473b83b10c7a0194aec895112a6025c91a925711260814212852f0fc6065cbc3876d07c2199410982312f8e48fa032c44d0089014e0cf84492cf61124235805d10260812022c04508920c3c016806b040a0eac20683852c4a00cc45392570bd2014a022c02d0fea02aa01ec065007a011403f8d64808b01dc01e8065008a))) (q (ReplayFast.packedGroup 6 0x6bc0cf9122816f03c402f404587160114196408d85d203c4110408b811602dc06680eb0d12065401c81cf011a546c196408d80721a24362807511d20f1c070808d02d2073c24f92e104da58c401e8727236103ae01a80b706aa017c17880eb071605ac13340eb8c02022a066c0b7019a022c300862c816f02dc075808b006a0f1c00c8689042e05a410e42178032082e02f8193881e3c7441788a681d7022c01a80b70072001a05bc03500be00b4019832b016d022e3f6805f041e085c075802d07d2022a075c21701d61fb41078035032619cc02f815303ea082a10bc0eb0fda083c01a819300be0bc41aa862d02c216d427582cd109a1c3c38a924f065a5d04b0d802d01e6054c32d829d01ce04f42fe95148417589c453884f0e7616d4179419381d6004406640eb81d61fb4107805f073600d40c981f3075e03c401f41f3839e0d5421a8dfb105e216a075c0eb0327017c01a8645029a02ac19080b70b8a0b5c0b082f2829b0d240e782f112060d52075c05f006a03ac1a481cf06aa5e2c299885a81d7105c215844f0a66229a02fc0bb04c608ec02f80eb00220532075c0bb00be107c0c98263042e15ec07582310f6a0532075c20b0ae1017e11d8249046a17d411d8249046a02ec13182c7075600d40c980bb04c6098402f837101d607ca10bc23b0176098c06380e70d9e09420c9c0bb04c610441f18735058e064c2fa83568327064c13080bb04c608ec2088735058e170c535800703e605e40178216832702ec131823b08221cd4163803506ae001c0d3801107a607cc0828389042e08c4051964f113a064c120423b805a02ec7b88262846b0cfc05d826306ae001c1c282c68177025c163841b091e08d405d84dd079a07cc4be95e104c102ee2478097058e0f8c124832f082a0e8412281f3047602ec10b83d7220508ee1f18235265a55ec11d4245848a26141304245891e0f8c2188097058e08d421e824907420cbc996885d11260df4122924884af22543ed406580ca08e41a4412f833215ac0974187818e0564118818682c708d40e18491032e095c0b185e90719095e0cb82350386124412b83df00d600d41e1425789d61c3c38a83d501ce1edc426924f2906093e99583f2847b4aec07186c2846b065c1f14211a8520fca0efc08b0491071e34594632b55048e8ce91a3031e3fca07ed131224a062489f40c3a032063c90340238046012c11e823500ce1c8c2c081230c92575c4a8925701862ecc28880e7106e5a6c38793d48187008c025823d0b0219240e3851101ce050441b88a301864f5410880fc838f008c025823d046a019c39185110e6e16040738141106e051406180fd038e077c05481b3240508f6011880b0221008e20d82d704b608f4011953f05a5008e02592bb058e105c07382cb08363a3c4a892572d361c3c01182e7027e116c162872b26f6165417f423d84b60b2c089802c8223096c033823d2ab61cdc48381110e4641d211ec04b246a019c3b387230822019c21687f312a22564457824f251208f412b832b073620bc585425b8fda037e033820f0cae2014025892d006a00cc30180df100a020a107c067006a0b5c02580e9005a013c4038349065648d405b82c681d3096c02582db022e170400885a3058e0bfc1a481072c4e10ac07486cb07360194155885b041d096e12d82ab2eea167c2f5425b88b60c7412d88070bd5096e22d831d2e5a17aa041c0a92279019e0338c030596096cab78bb7022e020a12dc06718063dc4590408393de03a41c08bc917b60b3412d80831bd5019e02582650e6e106c165826f0b02039c0a288370282019c00d827f0016046a13fc04b04ca1cdc13782cb0b02039c0a08837018603f40a2806704fe02d4271954484ff202c165426f97b604144588b2102220c8c83142658a220b2a12dc2cd16421444ab78c03176e012c59080e713de041c074837117924a043ca408381e600e45f4826f04b609942158b212ade2edc041885b1ef109be405950684cb03cc92a825b8692148c601425796220cac5ef423d80960cac590842d2dd65d5c91a8b0a847301941e283a105e1078694f848c806f18243038097006d007e00f8032806f181c01b40bf817e08e20bad13f036a449204cc2c1058624f4a5c8053847a0262020c2c1058624f40ba4037808200dc08b8053019e013c123832b0bea18043e980330cda58641e240999f923f3c0c48fca8083181c194832b04d900de3038601006e045c0f281db019e207408b805306320104241909d098a0c9404c4041822e110402083ed07261ef402740998cda0f1201bc1170bea00cc04c92f30152181c08b827b03ca076c0f081c320fe428488a85f50c0200cc01b912304ae44f201bd3b5297244e48728037034e225a12bc05303ca078430087c920fe445489c834b0b560bea126c0a90aa9091e1958323039d090e9528a5705c908fe25182212b060a0a11ec23d224e063c899423d834a06d489142398a3e13fa113c5f509c90896004848c83b3452489781af030607648a94223a03e486c0d0920c8437405c90c81a52405064e2c981a70152064c83442138bf20846301959084170cc420f97d7059a520c22087b305c103fe02580e70b0203fa102c6e1278507beaec822083c7252c457893f249e0bb498484c683b35f7489e41d187160a2c20541cd9146) (q (ReplayFast.packedGroup 6 0x53a089c673006e00b41368483007e0a64003817e821f00dc0168dd9002200fa07cc0ed01f21bec97f8037005a1bec37a88b702864e74083c7d30061019601b802d000a01940b180352db903e610a8715050903b63e987d904a9034ebc980ba81930a0c460829881871e7cbb740bb86920b1c1aa40918c9e4b4c0c28208802f0b2c1c0819d08a610442158005006e00b400b8221075e113c45288a7249e3de407983390122017a00bc00507020674208842b006e00b400b82cd10ea039c07992811ef20b14b49402f81c610040a24005819220340618411017600141e1802f2472018e01b802d064e018c141402f87861cdc0a583f2800b20340618005005e0214253832103a657340ce402f817600dc016802f00c6030a002c02f018602ec01b802d000a04140e9806382de041a002c0f301da00bc01b880d0186104405d847b005a0014031832101a63a3c4a89257027a3c9c30680c3017600dc01680f9020f05e400340f9806e05bc01640d3806e00b40ce846502de017a002c02f006e030c05d802d2d8200140828179033900be40680c3082202ec23d802f01a6018c1d1822102921e3c8dc944f2375018e2088037005a465c12580630346069c23290b900be075c10140d381a6030a017c353005e0a9a076c037101a030c05d802d03ca028c07682a7074608aa076c0bb006e00b4051880d01864444069d6c10935033e4068572818702ec01b802d078a0704061805f082e19140648355034e29ac0e787230bee197c283832d01e61c3c16680e7028204f4456813f0b49030e06180c98bea02ea061c0bb03820f1401b802d06aa29ac0b781ce817702ec0e0872301760d240649399038102ee20880c3006e00b419080cf021e02ec4a8895924ae22bc06987330e1e0b4a069c05f2536138420f8064819f07041e181fd059503260cb83c48187203488840b189221a4a031c6410e3d015ead181c0809f4de4021c04305f100de02b804f006e044c16540378ab200da027c097006f013c08b80371019015e08b8057006e034a02bc48f00ae045c0b280b10066018c0ef805f0332201c23d86e880af018c08b8165016200cc0e187f5092206ec84d83290646201c061839b00ae0842061c1f9047d02eeb75858a816302c424782be8163044c031803505d20f0c1d080b1041a0702058c113006a018c17483c3032e11ec78b82c90dd2217c07c856b033a02ec41e81310ebe088202bd6c10b2d00de01b8035006600b403187dd0fda07a4067820f00ae0ca4195824704da0b1c3268445246a0b3421182291c8a066400b832d27021b040dd8715067a49d485340578fda00b4067820f006a00cc07e87ed005a018c067820f02ca00d4019864d00ae066c3f680cf041e04bc2b580f92e82031c42f8207107a0fb409884c904d9015e0cc806503761b3201bc035005a018c02f808b00ae0cac01b83c505e20d2424888bc80af00b407c802d00c619cc045805f006a00cc9298345078a0bc47aa81a708620cbc02b885b116a213c92b970d02ce05746ea92692d36508435180c90ee21dd43888791043205f2042c73704dd016e94f811880630874061401f81622d8c00f8b7d006221ec5ca403180622dc401696c10a9500c60588b63003e0af45be401f803e2cbc4c98031020e0dc2018c0b116c6021400f8b2f132603b45b8803100960f4c20795650c8a0e8c3f88b41109a016a076c085003e2cbc207842b01622d8c1dd829108a220bc01c87e116a502160168b950a462e545b8801f165e02c45b18993005a00d404281a7068611940768b5307360564aa9816c803f00b40bd8b950a46007c5b8417b81622d8c208802d2bce012c5458b7106620eec0bd924f2a0a5b8c22082ea82f702c45b1802d2bce012c2088a8b16e238e45c7863d07760cc4452893f06e21f9c1d7876d1d362d02058c0b102f6012a058c02d01622e542918b7111822cbc17d837f16f902c601682fd16fa372c0588b8e85fb00b42a58439005a06643d086e916e211a459742fb965e007e2088035003e1cd402542f98092051217ad6e927ed0bb61a8884c85d704145a940d18852034216dd1a30312467208fc2d1023e0baa16bc1bb092242848528189213d0b4e3f486311cf50b261768323094e1cdc88642c5858a019a163c38b14b20bc2162c3ab05d101161aa83c5008a02a40d390c285875e241aa42bf806a034a15ec569005909268fc82492041098e1319140851f02bc704428b8dae1bf4a8e93b10f8209920aac5ed0cce19aca0f801b02aa6042140c281050b1f4c8ad42818d0213a4894914b031244d2133c74104cd0906120901684cf099c8cc40c3818647c213fc191275d090612091ec84df129c8dc42679fda063c8cf4265852e05dc9f241b184c61d3439f919b03623fc2131c263030606848014263a3c206c480642618cde0332128cfc9035e3f3a126c251049a06c40d78ffa84a346fc7fc81b5239909367fa810d238109260c79210848b43440d890c68483063c0d89202847706cc12642358fb2246a07ed7cd082203f210ec21d03060684803421da02206c48f3421baa760e5210bd2170362406a0cac1af036a40520bac7490e7a086a0b5cfd7225e063c89e4169a046484c0c791fa81fb493c4528f1c81e302a490940eb82ea3f32070d4c5051a0512066c0fd019a449c0c19132819b) (ReplayFast.packedGroup 6 0xa2486c403d806e00b401780130036107c005811b03da0b3c01cc43f046e4a52017c019059e00dc016841f01aa0b9c387928103da006c0098011000e070c24f80cf1fba177c23a81b703c600d4b4d849100be140485a4019859e107c01b802d01aa154c173928103da006c0098011000e070c93a8019093e033c7ee85df036e00d42488727216d006620f83cd08ae0f34009801b083e00dc016800b023600040f682cf05de004406a928105ce02bc13a855324ea0064079802b087e09dcabb81390141006601b802d01ba0312008c4dd0021001e00c804b000e00dc2e0802c8033001c91a8007006e00b4461802e800f006401c8097011617d401b802d007a001c178805712a2495c74184cc807b00dc016802b0022033c051801c8073006406f848f0047017c3228417005604648a980d922221d1428340198072006406f80230fda001200cc097007e00dc016803d0056028c00e8018807f00f41ed805f012e00fc01b802d008a001c178835500c600dc01688ad01e641a4300862510b5018e01b802d018e039c0494045807a00dc01680a30056007201fc05f006e00b41e2800700c6064a01ec097007a004401b802d000e120c3008108807b00dc016803d07b20f4c00c403d80be00dc0168097093e006401f803d008a064c289403d893e4fc49b395db2af2182401582a3007a41842a691b0808b00ac01b802d2aee45fc052803c807317d402f8645082e037c24b804b006e00b40738035000a106c09f845d0fae4a52015c045007200140158035092206ec3e990ae807301c401c8037005a01de47680b680e300e403e82a9021e011401c807d04ba0aa415782ad0056017c08c808b222244847eb859f03920d1c06540458fa64df401cc039008a1f4ca83404782c642ba022c07d0dba22ec00493e72a3200e401b802d083613749bf87fb008e039cb464039805600e403b8dc4807301f436e80112a3253cc34480ce802300dc016803900220012015c609008a01c401583c700fa5e3c30486f90fa61f3430081cd006e00b405a85f500fa24f4bc782a90a7a00c409b810f0d720062038c07d00e200dc01686dd099e182409e808d028501c6304804580fa00ac1e3825d04d2110401b802d0dba1bf43e081ab0b3100ae3e9954d0fb200dc016800500fa298436e8071059a05bc222801100564f9c45d96cd00125c6401a8483006e00b40898007078a0d540d382931f7100ae03e800500e21114530802b008a01f4038825f000a00dc016801114c222dc01b802d02de017c0a2809f01de031c0d68007012722e41964045800a01c4222807d14c200ac26a8044805701f41548037005a039c14e813d00561f043e987fc808b01f453081e726a601c412f8005006e00b4008816f08b2050c04f80ef061605cc98c80070df60112038c037005a01f453086dd25ba01c4072813d09ce0236073858480fb0234061807d03aa0f34989408d818601f40ea808d012602743628039019d02760468037005a001423a8011093e00d408b4093818601f4a3681d5011a00dc01680a50126079420081bd013a00140088035093e00fc10583550a2602a48bd409d82ae1b14067407d811a043c03e809d01162034888827d01f10276247807d80fa106c04e80e90faa548c253965281d34c4c03e409d930a01f6087808d018601f401b802d000a03a4052809d012600d408a8019083e046c0b887cd25bd04561668445061a04d412140e9800a017c01b802d08ea105ca9a88a701d21114008811502fe062a074c11d093e113c9e0851304d902360618037005a0adc05182b5011a00d407481252eea043c02f80650022094c0f9870f0c31043e01b802d0846038c91a86c2811b030c15a86f9056e02349898004811b00dc01680a304f6047c531805f2ba62034a9a834712a20234b679769016e043c17841258f4a110c01a839507220cdca0f41198116203208bc0b1092206ec3ea90b4821f2034055814b002d0216406808500420c8405540f98116017c110976b019103b620b83a1065e0bb42da40cb85d225f42d740c9806e0ac414a85050441030e3ec80cb262600dc01680c90572030c35686fb0dea0b7c16c82dd0466051409e85250b0a1c5c3dc84d92c82111400240cba626032415c80c301961bec16f8037101a00b40a2813d09a2291c0b540cba62600dc01680c90572030c16f9597028a1bec08b85848193030c38780ed0dda00dc01680c905be051409e8557019650a494a8295087e07bc3868220819703cc387826d0196017cb4d893f249e3de2065c26d085648d410a851501960d62064c0c30d5a03b4064826d085600dc387802d01f2017ca9a847910b6031c6f9813c81f300dc0168a7105a2298a064c0ed006e00b405a841b012e4a54247823d05560fd43e3805f06ca0322061c0ed01860ae41428037005a1c5414e8214818703e401b802d01ce51c491a80ed0186094ca41803e818703b407c8037005a039c09e814502b6043c26880c32df205aa061c0ed01f200dc01680e7027a05140ad810f28e204fc35982330dea030c94583ed02320b540a7861d024a1dec93387eb0ffd04666d880048187045c0028737018613e208bd235006e00b404580350231043e01b802d01ce51c409f92350d6620343dd87c7011600d408781130466045c08cc01900ca03a208bc5250676)))) (q (q (ReplayFast.packedGroup 6 0x3a045c069006a011404580bf0d0602c400c84a0816300dc09d80b1008a05aa055c0ab2422479c0da90108117006404580b102760114bee803702d5022e05a86290c4e02c409d804500a652dc04540bb8e960922045c4a125e61a1400a80050b4101f603e808b27f502ae0558189034a401a05bc005003218a4313809126b207fa05ac0b3006e3b12058c03f008a2434a6292ff0a6219ec02b80bf00d216cc05880b3803618ba058c3f108060b8a055d021031e47e2054d0c903064352053c1b32291029629c804a814706c412082630362099a050cfbd1f7606bc7df409d815e02843d780190fa604a404e40a18142001c01b80050fa6526c07540a1806e02bc09980a10fa60272050c043277d026ea19809b028500061458000813f0994000409d84c2000204bc1550001024e10980008123057c000408d81ee0002040c0810001022e0bb8000811316e40004085943a000203ec297000101ee291800080ef18140004073a9fe0002038d56f000101b632a800080d719a400040698cce0002032c5e50001018e2fd800080bf17bc00040578c8e0002023c657000101162c18000807f1604000403d900a000201cc671000100de3378000806b19ac000402f8c960002016c649000100ae30380008047096c03380ff0001008600086e30c921a5429d810a803f202c000401d8c06000200dc0010c06023a00cc5ed0001005e083805c80270664019400b9bda0002003c12d0202007a002c5f9000300dc0168001000a106c00b843d0cba001c0f480e32576004cc03400780be001400b865d087a002c000800707ca0ba407683c2802f002c0008007002e06742d7801900d6017a00cc017000a000400381c3006e00b43fa97930a69005e00b8005006e00b495d805f0016000400c8005006e00b495d805f0cc6001a00bc0050016001c01b802d002e017c3fa97930036105400e97870786257c1b7401d800e0f544af83968037002c0008311086e0ba200bc00b000200dc00b8019862614141744017800e002c0b085b509d6213438a9243003900160058005000200dc016801703820bc401181e908460064166844124924bac39980d70a7e09ac49f87b9011100660058021002f002c0028001010a002c20880070386005c00280012eda4bac0fa89d68027071c469400b80165ddc01a8001000e070c00c801306aa02ecbc5885f104a1c9c08285fd0475004e009841501a2001a00cc013006e00b400597770116038c211803508860004003801b070a372c05580190815006e01b802d00165ddc04580e3084600d42218001000e070c0e780bb003302442e08180802700d40058037005a5ddc000800705e20bcc20880fd0e760c840fa815301550046370800f80324bc2005c985000e070c01a81bb092200040158037005a08e400582cd088a003c1ee90bf216a1d143a790c1217a1cbc2d285190542044a007c00b059a00d401b802d088a02f400381c3000206ec03d800f002200e43eb8064802311140008037005a108c07185c111a6071c100400b800e00d400580110642177a008c011006e000400381c301a600b2008c001000e070c02f84710c8a0532005c0070386000411c81bb092202c43eb90b48003001c0e18011002600bc00d849f0016000423a803d006a124485a40018016000434480750d89002e00980110036033a000c037005a0004071800b01b500f600980070386001401a81ba8003004c008801b093e00bc00381c30002440c08c8474803700bc0158037005a08c477f801b018e038c09d805f01ea11e2017c3d10fae0eec0098011093e00bc00240018026017c00080110056444406c849f08f2061c2754013879a004a01cc007006e011c016401980da040a009c011006e00b491e803d0002165401c813f015e09cc1fa958924ea02d400c800b000e070c00980db1cf61854309803f0922065c11783f300e60bda01fc02b213642943a290a8802748f443d803d0032004a01ed23d0b2a0004008802b04620a3cb534039806e00b4071801910f648f4009401dabb2068a00cc3cd006e00b42ca801d083e0fd491e8007038602d400c813d0b0e1e9a00cc00b00d2036c00c805e803b00dc01680e300be031c0008011079a20bc23c885b2656140a00dc001083e0b9413c85510d8d000601b802d01ce000494083f7247e000401b802d003601dc002401b800e070c20f8037005a039c000928107fa08c4008802b003600741e88035014e0aecbe992cb05ad006e01b802d11da022a000c01b0022000424f8007038600dc0168035005e00e408c81630a1500e60088001093e006c0178035001600dc016852b03ba00e434480750be500e601b802d0a56056442180110002127c00381c3023a11d424881bb058642d42088f1303a21c3c286402f806a004400381c3016602c200dc011019e000600580110002151c01b802d01ce001c0e1848f274e20dc09e857f275500660088007105e216c996824e800300dc01692bb00020ff41fb82d1079a1884ac488070566004a000c037005a4aec07397d7083e0b8400082ef0072004e0088737094e00441e6805f000e00ac01b802d02c6032485b90d9053e4302005c011083e001c0e1802b006e00b40058013003607b416780d502364a040008019005e0bbc95d8271036e017c01e8737094e058c06490b72166) (q (ReplayFast.packedGroup 6 0x1c00a87d3003d001e00a801d001a002c3e98031002a00ac02580170fa6002c008801d000a00f417a80071229005e015804b003206640388032802b002c006801d01990046005802b003a0064008827f001a007406687d3003a00f2008c01d002e00360238039003a006401580050022000401b80290066010c00a800d0f82000c024c527215d0056025828d03fd0036008801b006a01a401b80470032001428d862f002a00342d087690eca1f6a00ac0110036011c03480350a3618bc002802b003200740218029000200dc246867d0b42005405681ff0221010e00d803500d2064424684890cfa146c02c403f81be1e3c5894011805600fc00c8033003a00e400280490fa61ef4021819100224ebc04c40438006010c2e481b32261012601f8019006600e400e808280874284852819f214500fe00e800501c200b404280432b2200fc027805a808f011c015967f003a0014a5c801903760fc41ff83631cd2390474b8a5b1d45011e0f583f907fe00640158049037201d4023839080930fe41ff8393008f1ef476240398032001400e8076804f006400e97dc804301341ca81f6803f02a4867400b8002002a008c019003e081402a93a300221f5c0134011800a007c02a8057002201240f0401180aa4e8c0088047000a018400f802b091e081402b94b9004e1f2402f806d25424a7c01c802100ce157c5dd8b0d2e122efa00fc02b000a015402380612972007c02f819124cd007e031800500aa60f4023806100ae4e8c03587d7003e1f24032800f0072019c30581750e32088c2e79675095100e60d9803880db012c003803980723f32032c06500a901ae02a983d2746009a032c1910125018e0028055246a0222030d4b90182049c210807e80bf0eec1b4405780f6011e00c802b0375004602a93a3000a0514024848d0cfa4d64a6280570286023c03790450a42011c03585310021015e2ee93c30cf200fa02ac05503b617342ee80cc80ab60f402e404d814209140da810d2189009e02a8027009a06848104055a43e481c0d29018809b067c01340418002010201fc0010086123201cd0810396445a007c04d001e00fc1318005262e00b49bc80492b2600e43e9804d807e003c026900d202a067c80d404d809a04340d09208809b485c0d29200807f003c01b8001003203c40194029803600d403494b1009a16ec294851b076602cc33e802902a2017c2d04029809a054449097c0801f022c0078029007e406c01b863f003250aa01fc1b5229500a6045800f032a085a007c07d007e01e402a93b9011a015c8c6800f050e46ba007d3b9231a3adc031983d037e435c8ac837b00c221cc43b92fb108a003c2e1806d0ba601949ef85212972425481d91771ce600a434b8679045a4bc419f869c801f06fc8ac93b9231a60f486b806110f220c475b800f242e01dc2d485bb20de42540908ed280af015c046c03f23e6022e00c97dc80fb44a4245808d00124bc433c8065090d01e67c68f4f0d6207c202bc6b12fba4bdc0048065091900fe01f8055a006006403c403f821a00fc02a805709163adc00780770b7642440e2983d21a5015e02a810d1d6e177402b800f2281015ea5885ca80ab043475b8057001e018c03c85c300ca176c2ee94b922b2434c87396d92772015434f829b23120dec030887310ee4bec422822d27be06a419f9091028e27d203cc00500ef4bcc03c84a080c7017c031807725e601e633c822480af012c0318226801f00d4034851b001e02cc2e98045a5e6128400a97a2807f04348f5803723f500f600080a68023000494f80110d62028a008d29f0021009e908810d2021004604f80b10179003e02b80690b6602ca000c005005601c40228011001e000401e80c30116009c24c818c804f003c0118011007e022c0138079027a0a9403788bf006a01a401b87d90f8202cc05b807d254101e600780450022000403c803f0116025445f8096804f0114008800f0dae00f4061808b004e02e417240278fb207fa007c0ab007e02bc01e80b502161c1402280110e1e009c54f809d00e2003c01a80690f8200ac00c87d9004602cc04880b726b204e405c823503f6000c07d812b222a172484e40b5807e5422055c037016a02ac022803f007a121c09191b9234604e42a69066816b02d43a0915e816b02ac022803f007a121c8aa8169242604e428740ab8022022ca3684d10279004605580b5017600dc008809e817702d40558045007e00f42438037017e027c06280bb203647cc0c79208818b00dc022803f007a121c05a80d9050102fe01b80ab236502d601f80af001e011401f803d090e030c04e80ab017e489a055c045007e00f424380ab013a02bc061800f05b61d1405a40c3807e49d2055c045018603141408037002202aa062c0450e9600dc00882da8187030c01b80b0818700dc05ed2290e8a46da04fc0b1244900f601e929f006e027c0588679008a02f4913922504b2003c05fc0ab242204e42a69070817b00f494f8037013e02c433c8045017a1d148db8259001e0b6a05ec03d253e00dc04f80b10cf201149148259001e02d68fe8189242902c6058873d0e9646e2058d2270e8246ca04fc08b101d00f601e809f016201143e0803f00560db43e28023016a0a3499281fe816b011402840b1808a06fa008c08b008a0042007c08b008a) (ReplayFast.packedGroup 4 0x5e7598ea7031206d475584d71b51004e00a8007001601a401b802d001a007400c8005016601140284011802e001c005803703d20054000800d003a006401580050022147c0398421010e004c0294017801600dc00a800d003a00640028081010e0142008c00b00d2001c01680b3002a006c01b8019000a004200ac7c10032007400597dd000200cc01b800d0056000c0b5827f0091004e34e93f68017002c00e80190fa600340ec400b801a0074005805d307a0134009801d00320034005805d127a0b04006800b003a01340158019002a00cc02e893d002e069c10d8bbc802f007400c800d0016017449e9576802b007400c800d001600ac002804100aa008c009804c8017003400e801909ae0332003c00d003a0064015804b000e009c00a800b006a007c26b8013849a07241288fcc8017001c00c84d7001601a400d8027002a001c015804b003a0064002821f1d4607246d4400b800e007400c953b002e009c00a801d0032001c49e802b00960034002800b00260104abb8020804f0074c1e8006803f007400c8007127650cc0158005005e00d4b74809b00d9005600c8015003a5f740034017804e001a00ac007001a007400c8005001601340348035003639a410f4011812205443b482568017001c00c84d6800f007400680110016))) (q (ReplayFast.packedGroup 2 0x135c00392f30012128433c848d008a1f6428e80170165001e9798009043e07b40f481eb014a5ba4012400180020064019801d00061f5c0414003803a00340058037002a01440058007003200740068015002e004c28f8011000200cc01b802b000a24f426b983d25e616a4a9d96e9072a000c0ff803b007d) (q (ReplayFast.packedGroup 1 0x1e00080030fae1f6400e914922a6067c89e400180061f5c3ec801d0032000426b942b000e02c40074007800a00ac00c801d00d200d400d80010006) (ReplayFast.packedGroup 0 0x80030fae1f6400e8019000a001c8a49153035e043489783411fad)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39320 : (runProg 6 (evenMask 217) (s39320,get4 s39320 0) p39320).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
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
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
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
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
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
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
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
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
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
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h15 h16 h39 h56 h62 h64 h79 h80 h86 h88 h103 h108 h120 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s39320 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3261,Z6840,(R u1 Z3 1)⟩,⟨(R Z718 u80 80),Z4138,Z7771,(R Z718 u80 80)⟩,⟨(R u93 Z1495 93),Z5007,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u124 (R u108 Z2284 108) 124),Z6094,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩⟩,⟨⟨Z159,Z3525,(R (R Z7194 u16 16) u80 80),Z159⟩,⟨Z992,Z4450,Z992,Z992⟩,⟨Z1737,Z5329,Z1737,Z1737⟩,⟨(R u113 Z2510 113),Z6260,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3762,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u15 Z317 15)⟩,⟨Z1171,Z4691,Z1171,Z1171⟩,⟨Z1924,Z5567,Z1924,Z1924⟩,⟨(R u49 Z2687 49),Z6444,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z501,Z4002,(R (R Z7577 u64 64) u88 88),Z501⟩,⟨Z1383,Z4853,Z1383,Z1383⟩,⟨Z2071,Z5756,Z2071,Z2071⟩,⟨(R u124 Z2987 124),Z6616,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3331,(R Z6873 u64 64),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4167,Z7808,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1532 93),Z5077,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2320 109),Z6128,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z181,Z3596,(R (R Z7298 u16 16) u80 80),Z181⟩,⟨Z1008,Z4510,Z1008,Z1008⟩,⟨(R Z1812 u103 103),Z5363,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2527 49),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z360,Z3830,(R (R (R Z7443 u16 16) u64 64) u80 80),Z360⟩,⟨(R u56 Z1210 56),Z4750,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1957,Z5608,Z1957,Z1957⟩,⟨(R u56 Z2794 56),(R Z6484 u88 88),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z528,Z4028,(R Z7654 u88 88),Z528⟩,⟨Z1416,Z4897,Z1416,Z1416⟩,⟨Z2133,Z5856,Z2133,Z2133⟩,⟨(R u124 Z3030 124),Z6692,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3417,(R Z7056 u88 88),(R u65 Z64 65)⟩,⟨(R u86 Z928 86),Z4279,(R u86 Z928 86),(R u86 Z928 86)⟩,⟨(R u93 Z1590 93),Z5121,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z6174 u16 16) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R u65 Z232 65),Z3644,Z7349,(R u65 Z232 65)⟩,⟨(R Z1040 u88 88),Z4536,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1839 u44 44),Z5403,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2574,(R (R Z6342 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3874,(R (R Z7463 u16 16) u80 80),(R (R Z403 u80 80) u88 88)⟩,⟨Z1310,Z4790,Z1310,Z1310⟩,⟨(R u39 Z1983 39),Z5654,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u56 Z2844 56),Z6528,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R Z564 u79 79),Z4072,Z7691,(R Z564 u79 79)⟩,⟨(R u124 Z1446 124),Z4942,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2187,Z5998,Z2187,Z2187⟩,⟨(R u124 (R u108 Z3086 108) 124),(R (R Z6779 u16 16) u80 80),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3465,(R Z7112 u88 88),(R u1 Z102 1)⟩,⟨Z969,Z4420,Z969,Z969⟩,⟨(R (R Z1658 u80 80) u88 88),Z5148,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z6220,(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64)⟩⟩,⟨⟨Z286,Z3710,(R (R Z7400 u16 16) u80 80),Z286⟩,⟨(R (R u86 Z1142 86) u88 88),Z4599,(R (R u86 Z1142 86) u88 88),(R (R u86 Z1142 86) u88 88)⟩,⟨(R u108 Z1858 108),Z5531,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2613 113),(R Z6404 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z471,Z3946,(R (R Z7486 u16 16) u80 80),Z471⟩,⟨Z1353,Z4828,Z1353,Z1353⟩,⟨(R u39 Z2035 39),Z5708,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u49 Z2907 49),Z6570,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u108 Z606 108),Z4094,Z7736,(R u108 Z606 108)⟩,⟨(R u29 Z1469 29),Z4981,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2235,Z6050,Z2235,Z2235⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6805 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3300,Z6848,(R u65 Z19 65)⟩,⟨Z722,Z4146,Z7782,Z722⟩,⟨(R u93 Z1499 93),Z5016,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u124 (R u108 Z2288 108) 124),Z6102,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩⟩,⟨⟨Z163,Z3543,(R (R Z7199 u16 16) u80 80),Z163⟩,⟨Z996,Z4466,Z996,Z996⟩,⟨Z1760,Z5335,Z1760,Z1760⟩,⟨(R u113 Z2514 113),Z6272,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z332,Z3767,(R (R (R Z7426 u16 16) u80 80) u88 88),Z332⟩,⟨Z1192,Z4708,Z1192,Z1192⟩,⟨Z1937,Z5580,Z1937,Z1937⟩,⟨(R u113 Z2719 113),(R Z6452 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z506,Z4008,Z7607,Z506⟩,⟨Z1394,Z4862,Z1394,Z1394⟩,⟨(R (R Z2079 u103 103) u120 120),Z5774,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z3011,Z6624,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3339,Z6921,(R u1 Z36 1)⟩,⟨(R Z905 u22 22),Z4172,(R Z7845 u64 64),(R Z905 u22 22)⟩,⟨(R u29 Z1555 29),Z5087,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2324 109),Z6136,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z187,Z3616,(R (R Z7303 u16 16) u80 80),Z187⟩,⟨Z1019,Z4518,Z1019,Z1019⟩,⟨(R Z1817 u103 103),Z5368,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2531 49),(R (R Z6312 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z369,Z3848,(R (R Z7448 u16 16) u80 80),Z369⟩,⟨(R u56 Z1220 56),Z4756,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1963,Z5616,Z1963,Z1963⟩,⟨(R u39 Z2801 39),(R (R Z6492 u64 64) u88 88),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z536,Z4032,(R Z7663 u88 88),Z536⟩,⟨Z1424,Z4909,Z1424,Z1424⟩,⟨Z2146,(R (R Z5970 u16 16) u80 80),Z2146,Z2146⟩,⟨(R u124 Z3034 124),(R Z6700 u64 64),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3433,(R (R (R Z7070 u16 16) u80 80) u88 88),(R u65 Z68 65)⟩,⟨Z942,Z4293,Z942,Z942⟩,⟨Z1617,Z5128,Z1617,Z1617⟩,⟨(R u109 Z2357 109),Z6184,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z249,Z3671,(R Z7361 u64 64),Z249⟩,⟨(R u29 Z1057 29),Z4562,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u108 Z1846 108),Z5510,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2578 49),Z6350,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3878,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u1 Z408 1)⟩,⟨Z1322,Z4798,Z1322,Z1322⟩,⟨(R u39 Z1990 39),Z5662,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u56 Z2852 56),Z6540,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z573,Z4077,Z7702,Z573⟩,⟨Z1450,Z4951,Z1450,Z1450⟩,⟨Z2209,Z6016,Z2209,Z2209⟩,⟨(R u124 (R u108 Z3090 108) 124),(R (R Z6783 u16 16) u80 80),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3491,(R Z7127 u64 64),(R u65 Z116 65)⟩,⟨Z979,Z4427,Z979,Z979⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5156,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u108 Z2467 108),(R (R Z6234 u16 16) u80 80),(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R u86 Z290 86),Z3724,(R (R Z7405 u16 16) u80 80),(R u86 Z290 86)⟩,⟨(R u86 Z1146 86),Z4604,(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨(R u108 Z1862 108),Z5536,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u113 Z2617 113),Z6412,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z477,Z3975,Z7490,Z477⟩,⟨Z1357,Z4833,Z1357,Z1357⟩,⟨(R u39 Z2039 39),Z5716,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u113 Z2933 113),Z6584,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4101,Z7742,(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z4990,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6060,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z6817 u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3318,(R Z6855 u64 64),(R u65 Z23 65)⟩,⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),Z4152,(R Z7786 u64 64),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5024,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R Z6110 u16 16) u80 80),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61)⟩⟩,⟨⟨Z167,Z3574,Z7267,Z167⟩,⟨Z1000,Z4475,Z1000,Z1000⟩,⟨Z1765,Z5342,Z1765,Z1765⟩,⟨(R u113 Z2518 113),Z6284,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z3793,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R (R Z350 u79 79) u103 103)⟩,⟨(R Z1197 u88 88),Z4738,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1945,Z5592,Z1945,Z1945⟩,⟨(R u62 (R u56 Z2736 56) 62),(R Z6460 u88 88),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z510,Z4012,(R Z7635 u88 88),Z510⟩,⟨Z1408,Z4870,Z1408,Z1408⟩,⟨Z2083,Z5797,Z2083,Z2083⟩,⟨Z3019,Z6660,Z3019,Z3019⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3357,(R (R Z6938 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u86 Z920 86),Z4261,(R u86 Z920 86),(R u86 Z920 86)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5105,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨Z2329,Z6148,Z2329,Z2329⟩⟩,⟨⟨Z191,Z3620,Z7309,Z191⟩,⟨Z1029,Z4527,Z1029,Z1029⟩,⟨Z1822,Z5376,Z1822,Z1822⟩,⟨(R u113 Z2551 113),(R (R Z6320 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3854,(R (R Z7453 u16 16) u80 80),(R Z378 u16 16)⟩,⟨(R u93 Z1281 93),Z4761,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1968,Z5624,Z1968,Z1968⟩,⟨(R (R Z2834 u103 103) u120 120),Z6502,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z548,Z4050,(R Z7674 u88 88),Z548⟩,⟨(R Z1435 u60 60),Z4914,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R Z2159 u44 44),(R Z5982 u88 88),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3044,(R Z6736 u88 88),Z3044,Z3044⟩⟩⟩,⟨⟨⟨Z88,Z3454,(R (R Z7074 u16 16) u80 80),Z88⟩,⟨Z955,Z4374,Z955,Z955⟩,⟨(R (R Z1630 u16 16) u64 64),Z5133,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u109 Z2364 109),Z6196,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R Z273 u22 22),Z3677,Z7371,(R Z273 u22 22)⟩,⟨(R u93 (R u86 Z1077 86) 93),Z4567,(R u93 (R u86 Z1077 86) 93),(R u93 (R u86 Z1077 86) 93)⟩,⟨Z1850,Z5515,Z1850,Z1850⟩,⟨(R u49 Z2589 49),Z6360,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3882,(R (R Z7477 u16 16) u80 80),(R u65 Z441 65)⟩,⟨Z1330,Z4816,Z1330,Z1330⟩,⟨(R (R u39 Z1999 39) u47 47),Z5671,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R (R u56 Z2861 56) u64 64),Z6554,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4081,Z7708,(R (R Z588 u16 16) u44 44)⟩,⟨(R u124 Z1454 124),Z4969,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R Z2215 u47 47),Z6030,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u124 (R u108 Z3094 108) 124),(R (R Z6788 u16 16) u80 80),(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3498,(R Z7162 u64 64),(R u65 Z126 65)⟩,⟨Z983,Z4432,Z983,Z983⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5164,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2485 u80 80),Z6244,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z295,Z3738,(R (R Z7412 u16 16) u80 80),Z295⟩,⟨Z1151,Z4655,Z1151,Z1151⟩,⟨Z1871,Z5545,Z1871,Z1871⟩,⟨(R Z2652 u60 60),Z6420,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z488,Z3986,(R Z7506 u88 88),Z488⟩,⟨Z1362,Z4840,Z1362,Z1362⟩,⟨(R u56 Z2044 56),Z5724,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u62 Z2953 62),Z6594,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z688,Z4118,(R Z7747 u64 64),Z688⟩,⟨(R u93 Z1487 93),Z4995,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6068,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z6825 u88 88),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3325,(R Z6862 u64 64),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4162,Z7804,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1527 93),Z5046,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2316 109),Z6120,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z175,Z3585,(R Z7291 u64 64),Z175⟩,⟨Z1004,Z4488,Z1004,Z1004⟩,⟨(R u39 Z1784 39),Z5353,(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u49 Z2523 49),(R (R Z6296 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z354,Z3823,(R (R Z7438 u16 16) u80 80),Z354⟩,⟨Z1206,Z4742,Z1206,Z1206⟩,⟨Z1950,Z5601,Z1950,Z1950⟩,⟨(R u86 Z2779 86),(R Z6472 u88 88),(R u86 Z2779 86),(R u86 Z2779 86)⟩⟩,⟨⟨(R u15 Z519 15),Z4023,(R Z7644 u88 88),(R u15 Z519 15)⟩,⟨Z1412,Z4884,Z1412,Z1412⟩,⟨(R u109 Z2115 109),Z5810,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z3024 u60 60),(R Z6672 u64 64),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3392,(R (R (R Z6945 u16 16) u64 64) u80 80),(R u1 Z44 1)⟩,⟨Z924,Z4270,Z924,Z924⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5114,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u45 Z2333 45),Z6162,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3637,(R (R Z7342 u64 64) u88 88),(R u1 Z200 1)⟩,⟨(R Z1036 u88 88),Z4532,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1830,Z5384,Z1830,Z1830⟩,⟨(R u113 Z2555 113),(R (R Z6332 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z386,Z3861,(R (R Z7458 u16 16) u80 80),Z386⟩,⟨(R u93 Z1293 93),Z4785,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1973,Z5638,Z1973,Z1973⟩,⟨(R (R Z2838 u103 103) u120 120),Z6516,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R Z560 u79 79),Z4060,(R (R Z7684 u64 64) u88 88),(R Z560 u79 79)⟩,⟨Z1442,Z4938,Z1442,Z1442⟩,⟨(R u108 Z2176 108),Z5990,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z6768,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3460,(R (R (R Z7081 u16 16) u64 64) u80 80),(R u1 Z92 1)⟩,⟨Z960,Z4388,Z960,Z960⟩,⟨(R Z1654 u88 88),Z5141,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u109 Z2420 109),Z6210,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u86 Z281 86),Z3688,Z7384,(R u86 Z281 86)⟩,⟨(R u86 Z1128 86),Z4587,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1854,Z5522,Z1854,Z1854⟩,⟨(R u113 Z2603 113),Z6386,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z459,Z3886,(R (R Z7481 u16 16) u80 80),Z459⟩,⟨Z1344,Z4821,Z1344,Z1344⟩,⟨(R u39 Z2031 39),Z5688,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R (R u56 Z2866 56) u64 64),Z6562,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u108 Z595 108),Z4085,(R Z7722 u64 64),(R u108 Z595 108)⟩,⟨(R u124 Z1458 124),Z4974,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u108 Z2222 108),Z6038,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z6793,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3505,(R (R (R Z7190 u16 16) u80 80) u88 88),(R u65 Z130 65)⟩,⟨Z988,Z4444,Z988,Z988⟩,⟨Z1729,Z5178,Z1729,Z1729⟩,⟨(R u113 Z2506 113),Z6252,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z3758,(R (R Z7417 u16 16) u80 80),(R u39 (R u15 Z309 15) 39)⟩,⟨Z1158,Z4672,Z1158,Z1158⟩,⟨(R u109 Z1905 109),Z5553,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 Z2669 124),Z6434,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z496,Z3995,(R Z7567 u88 88),Z496⟩,⟨Z1376,Z4848,Z1376,Z1376⟩,⟨(R u56 Z2049 56),Z5738,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R Z2970 u60 60),Z6606,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z4128,(R Z7758 u64 64),(R (R Z695 u13 13) u16 16)⟩,⟨(R u93 Z1491 93),Z5002,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6084,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3245,Z6831,Z3245,Z3245⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3263,Z6843,(R u1 Z12 1)⟩,⟨(R Z719 u80 80),Z4140,Z7772,(R Z719 u80 80)⟩,⟨(R u93 Z1496 93),Z5011,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u124 (R u108 Z2285 108) 124),Z6096,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩⟩,⟨⟨Z160,Z3536,(R (R Z7196 u16 16) u80 80),Z160⟩,⟨Z993,Z4451,Z993,Z993⟩,⟨Z1749,Z5330,Z1749,Z1749⟩,⟨(R u113 Z2511 113),Z6262,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z3763,(R (R (R Z7423 u16 16) u80 80) u88 88),(R u39 (R u15 Z318 15) 39)⟩,⟨Z1172,Z4692,Z1172,Z1172⟩,⟨Z1931,Z5571,Z1931,Z1931⟩,⟨(R u113 Z2708 113),(R Z6446 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z502,Z4003,Z7582,Z502⟩,⟨Z1386,Z4854,Z1386,Z1386⟩,⟨Z2074,Z5760,Z2074,Z2074⟩,⟨(R u124 Z2988 124),Z6618,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3333,(R Z6877 u64 64),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4168,Z7833,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 (R u86 Z1534 86) 93),Z5079,(R u93 (R u86 Z1534 86) 93),(R u93 (R u86 Z1534 86) 93)⟩,⟨(R u109 Z2321 109),Z6130,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z184,Z3613,(R (R Z7299 u16 16) u80 80),Z184⟩,⟨Z1009,Z4511,Z1009,Z1009⟩,⟨(R Z1813 u103 103),Z5364,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2528 49),(R (R Z6306 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z363,Z3842,(R (R Z7444 u16 16) u80 80),Z363⟩,⟨(R u56 Z1211 56),Z4752,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1960,Z5610,Z1960,Z1960⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z6486 u88 88),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u15 Z529 15),Z4029,(R (R Z7659 u64 64) u88 88),(R u15 Z529 15)⟩,⟨Z1418,Z4905,Z1418,Z1418⟩,⟨Z2136,Z5956,Z2136,Z2136⟩,⟨(R u124 Z3031 124),Z6694,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3422,(R Z7067 u64 64),(R u65 Z65 65)⟩,⟨Z933,Z4280,Z933,Z933⟩,⟨(R u93 Z1592 93),Z5122,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2338 45),(R (R Z6176 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3649,Z7353,(R u65 Z233 65)⟩,⟨(R Z1041 u88 88),Z4551,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1840 u44 44),Z5407,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2575,(R (R Z6344 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3875,(R (R Z7464 u16 16) u80 80),(R (R Z404 u80 80) u88 88)⟩,⟨Z1311,Z4792,Z1311,Z1311⟩,⟨(R u39 Z1984 39),Z5656,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u56 Z2846 56),Z6534,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z565,Z4074,(R Z7696 u64 64),Z565⟩,⟨Z1447,Z4943,Z1447,Z1447⟩,⟨Z2189,Z6000,Z2189,Z2189⟩,⟨(R u124 Z3087 124),(R (R Z6780 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3467,(R Z7114 u88 88),(R u1 Z103 1)⟩,⟨Z970,Z4422,Z970,Z970⟩,⟨Z1659,Z5150,Z1659,Z1659⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6224,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R u86 Z287 86),Z3716,(R (R Z7401 u16 16) u80 80),(R u86 Z287 86)⟩,⟨(R (R u86 Z1143 86) u88 88),Z4600,(R (R u86 Z1143 86) u88 88),(R (R u86 Z1143 86) u88 88)⟩,⟨(R u108 Z1859 108),Z5532,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2614 113),Z6406,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z472,Z3954,(R (R (R Z7487 u16 16) u64 64) u80 80),Z472⟩,⟨Z1354,Z4829,Z1354,Z1354⟩,⟨(R u56 (R u39 Z2036 39) 56),Z5710,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u113 Z2921 113),Z6572,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u108 Z607 108),Z4095,Z7737,(R u108 Z607 108)⟩,⟨(R u29 Z1470 29),Z4982,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2241,Z6052,Z2241,Z2241⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z6806 u88 88),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 Z3309 124),Z6850,(R u65 Z20 65)⟩,⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4147,Z7783,(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨Z1500,Z5020,Z1500,Z1500⟩,⟨(R u108 Z2290 108),Z6104,(R u108 Z2290 108),(R u108 Z2290 108)⟩⟩,⟨⟨Z164,Z3564,(R (R Z7200 u16 16) u80 80),Z164⟩,⟨Z997,Z4468,Z997,Z997⟩,⟨Z1761,Z5339,Z1761,Z1761⟩,⟨(R u113 Z2515 113),Z6278,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z347 u79 79),Z3771,(R (R (R Z7428 u16 16) u80 80) u88 88),(R Z347 u79 79)⟩,⟨Z1193,Z4733,Z1193,Z1193⟩,⟨Z1940,Z5587,Z1940,Z1940⟩,⟨(R u113 Z2720 113),(R Z6454 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z507,Z4009,Z7608,Z507⟩,⟨Z1395,Z4863,Z1395,Z1395⟩,⟨(R (R Z2080 u103 103) u120 120),Z5778,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z3012,(R Z6628 u64 64),Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3341,(R (R (R Z6934 u16 16) u80 80) u88 88),(R u1 Z37 1)⟩,⟨(R Z906 u22 22),Z4186,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5102,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u109 Z2325 109),Z6138,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z188,Z3617,(R (R Z7304 u16 16) u80 80),Z188⟩,⟨Z1023,Z4520,Z1023,Z1023⟩,⟨Z1818,Z5372,Z1818,Z1818⟩,⟨(R u49 Z2532 49),(R (R Z6314 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z372,Z3849,(R (R Z7450 u16 16) u80 80),Z372⟩,⟨(R u56 Z1221 56),Z4757,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1964,Z5618,Z1964,Z1964⟩,⟨(R u39 Z2807 39),Z6496,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z541,Z4046,(R Z7664 u88 88),Z541⟩,⟨Z1425,Z4910,Z1425,Z1425⟩,⟨Z2156,(R (R Z5972 u16 16) u80 80),Z2156,Z2156⟩,⟨(R u124 Z3035 124),Z6704,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3434,(R (R Z7071 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z943,Z4295,Z943,Z943⟩,⟨(R Z1627 u16 16),Z5129,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2359 109),(R Z6186 u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z258,Z3672,Z7362,Z258⟩,⟨(R Z1065 u22 22),Z4563,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1847,Z5511,Z1847,Z1847⟩,⟨(R u49 Z2579 49),Z6352,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z421 1),Z3879,(R (R Z7474 u16 16) u80 80),(R u1 Z421 1)⟩,⟨Z1323,Z4813,Z1323,Z1323⟩,⟨(R u39 Z1993 39),Z5663,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u56 Z2853 56),Z6546,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z579,Z4078,(R Z7704 u64 64),Z579⟩,⟨Z1451,Z4966,Z1451,Z1451⟩,⟨(R (R Z2210 u44 44) u47 47),Z6020,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R u124 Z3091 124),(R (R Z6784 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3493,Z7137,(R u65 Z117 65)⟩,⟨Z980,Z4428,Z980,Z980⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5158,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u108 Z2472 108),(R (R Z6236 u16 16) u80 80),(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z291,Z3733,(R (R Z7409 u16 16) u80 80),Z291⟩,⟨(R (R u86 Z1147 86) u88 88),Z4651,(R (R u86 Z1147 86) u88 88),(R (R u86 Z1147 86) u88 88)⟩,⟨Z1863,Z5537,Z1863,Z1863⟩,⟨Z2626,Z6414,Z2626,Z2626⟩⟩,⟨⟨Z478,Z3976,Z7495,Z478⟩,⟨Z1358,Z4837,Z1358,Z1358⟩,⟨(R u56 (R u39 Z2040 39) 56),Z5718,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨Z2942,Z6586,Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4103,Z7743,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1484 93),Z4991,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u108 Z2272 108),Z6062,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z6820 u88 88),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3319,Z6857,(R u65 Z24 65)⟩,⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z4154,(R Z7790 u64 64),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u29 Z1506 29),Z5028,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2313 109),(R (R Z6112 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z172,Z3575,(R Z7271 u64 64),Z172⟩,⟨Z1001,Z4476,Z1001,Z1001⟩,⟨(R u39 Z1770 39),Z5343,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2519 113),Z6286,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z3794,(R (R Z7434 u16 16) u80 80),(R (R Z351 u79 79) u103 103)⟩,⟨(R Z1198 u88 88),Z4739,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1946,Z5593,Z1946,Z1946⟩,⟨(R u62 (R u56 Z2745 56) 62),(R Z6462 u88 88),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z511,Z4013,(R Z7637 u88 88),Z511⟩,⟨Z1409,Z4871,Z1409,Z1409⟩,⟨(R u45 Z2084 45),Z5801,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z3020 u60 60),Z6664,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3372,(R (R Z6940 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R u86 Z921 86),Z4262,(R u86 Z921 86),(R u86 Z921 86)⟩,⟨(R u29 Z1566 29),Z5106,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2330 45),Z6152,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z192,Z3632,Z7328,Z192⟩,⟨Z1030,Z4528,Z1030,Z1030⟩,⟨Z1824,Z5377,Z1824,Z1824⟩,⟨(R u113 Z2552 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3855,(R (R Z7455 u16 16) u80 80),(R Z379 u16 16)⟩,⟨(R u93 Z1286 93),Z4762,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1969,Z5632,Z1969,Z1969⟩,⟨(R Z2835 u120 120),Z6504,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z554,Z4051,(R (R Z7677 u64 64) u88 88),Z554⟩,⟨(R Z1437 u60 60),Z4915,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u108 Z2164 108),(R Z5984 u88 88),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3051,(R Z6747 u64 64),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3455,(R (R Z7076 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z957,Z4377,Z957,Z957⟩,⟨(R (R Z1631 u16 16) u64 64),Z5137,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R Z2381 u126 126),Z6200,(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨Z275,Z3680,Z7372,Z275⟩,⟨(R u93 Z1082 93),Z4568,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1851,Z5516,Z1851,Z1851⟩,⟨(R u49 Z2590 49),Z6362,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3883,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z446 65)⟩,⟨Z1335,Z4817,Z1335,Z1335⟩,⟨(R (R u39 Z2001 39) u47 47),Z5674,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u56 Z2863 56),Z6556,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4082,(R Z7711 u64 64),(R (R Z590 u16 16) u44 44)⟩,⟨(R u124 Z1455 124),Z4970,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u108 Z2217 108),Z6032,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u124 (R u108 Z3095 108) 124),(R (R Z6790 u16 16) u80 80),(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3500,(R Z7166 u64 64),(R u65 Z127 65)⟩,⟨Z984,Z4435,Z984,Z984⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5172,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2496 49),(R Z6246 u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z300,Z3739,(R (R Z7413 u16 16) u80 80),Z300⟩,⟨Z1153,Z4656,Z1153,Z1153⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5546,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u124 Z2662 124),Z6426,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z489,Z3988,Z7516,Z489⟩,⟨Z1368,Z4842,Z1368,Z1368⟩,⟨Z2045,Z5732,Z2045,Z2045⟩,⟨(R u62 Z2963 62),Z6596,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z689,Z4119,Z7754,Z689⟩,⟨(R u93 Z1488 93),Z4996,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u108 Z2277 108),Z6070,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R Z6828 u64 64) u88 88),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3326,Z6869,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4163,Z7805,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 (R u86 Z1528 86) 93),Z5050,(R u93 (R u86 Z1528 86) 93),(R u93 (R u86 Z1528 86) 93)⟩,⟨(R u109 Z2317 109),(R Z6122 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z177,Z3589,(R (R (R Z7295 u16 16) u80 80) u88 88),Z177⟩,⟨Z1005,Z4492,Z1005,Z1005⟩,⟨Z1785,Z5354,Z1785,Z1785⟩,⟨(R u49 Z2524 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z356,Z3826,(R (R Z7439 u16 16) u80 80),Z356⟩,⟨Z1207,Z4744,Z1207,Z1207⟩,⟨Z1951,Z5602,Z1951,Z1951⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z6476 u88 88),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z522,Z4024,(R Z7648 u88 88),Z522⟩,⟨Z1413,Z4888,Z1413,Z1413⟩,⟨(R u109 Z2121 109),Z5838,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3026 124),Z6676,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3393,Z7022,(R u1 Z45 1)⟩,⟨Z925,Z4276,Z925,Z925⟩,⟨(R u93 Z1580 93),Z5116,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2334 45),Z6164,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3639,Z7343,(R u1 Z206 1)⟩,⟨(R Z1037 u88 88),Z4533,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1831,Z5385,Z1831,Z1831⟩,⟨(R u113 Z2556 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z392,Z3866,(R (R Z7459 u16 16) u80 80),Z392⟩,⟨(R u93 Z1299 93),Z4787,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1974,Z5642,Z1974,Z1974⟩,⟨(R Z2839 u103 103),Z6518,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z561 u79 79),Z4068,(R (R Z7687 u64 64) u88 88),(R Z561 u79 79)⟩,⟨(R u124 Z1443 124),Z4939,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u108 Z2177 108),Z5992,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u124 Z3083 124),Z6769,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3462,(R Z7083 u88 88),(R u1 Z99 1)⟩,⟨Z962,Z4396,Z962,Z962⟩,⟨(R Z1655 u80 80),Z5142,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2435,Z6212,Z2435,Z2435⟩⟩,⟨⟨Z282,Z3706,(R Z7387 u64 64),Z282⟩,⟨(R u86 Z1138 86),Z4588,(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨(R u108 Z1855 108),Z5523,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2604 113),Z6392,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z460,Z3902,(R (R (R Z7482 u16 16) u64 64) u80 80),Z460⟩,⟨Z1347,Z4825,Z1347,Z1347⟩,⟨(R u39 Z2032 39),Z5693,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u49 Z2895 49),Z6564,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u108 Z600 108),Z4086,Z7723,(R u108 Z600 108)⟩,⟨(R u124 Z1459 124),Z4978,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u108 Z2223 108),Z6040,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u124 Z3100 124),(R Z6794 u88 88),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨Z139,Z3506,(R (R Z7191 u16 16) u80 80),Z139⟩,⟨Z989,Z4446,Z989,Z989⟩,⟨Z1730,Z5182,Z1730,Z1730⟩,⟨(R u113 Z2507 113),Z6254,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u39 Z310 39),Z3759,(R (R Z7418 u16 16) u80 80),(R u39 Z310 39)⟩,⟨Z1160,Z4675,Z1160,Z1160⟩,⟨(R u109 Z1906 109),Z5554,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u124 Z2674 124),Z6436,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z497,Z3996,(R Z7569 u88 88),Z497⟩,⟨Z1380,Z4849,Z1380,Z1380⟩,⟨(R u56 Z2050 56),Z5742,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u124 Z2975 124),Z6608,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z696 u13 13),Z4134,(R Z7762 u64 64),(R Z696 u13 13)⟩,⟨(R u93 Z1492 93),Z5003,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u108 Z2281 108),Z6086,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3258,Z6833,Z3258,Z3258⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u124 Z3296 124),Z6844,(R u1 Z15 1)⟩,⟨(R Z720 u80 80),Z4142,Z7774,(R Z720 u80 80)⟩,⟨(R u93 Z1497 93),Z5014,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u108 Z2286 108),(R Z6098 u64 64),(R u108 Z2286 108),(R u108 Z2286 108)⟩⟩,⟨⟨Z161,Z3540,(R (R Z7197 u16 16) u80 80),Z161⟩,⟨Z994,Z4452,Z994,Z994⟩,⟨Z1755,Z5331,Z1755,Z1755⟩,⟨(R u113 Z2512 113),Z6264,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z3764,(R (R (R Z7424 u16 16) u80 80) u88 88),(R u39 (R u15 Z320 15) 39)⟩,⟨Z1173,Z4705,Z1173,Z1173⟩,⟨Z1934,Z5572,Z1934,Z1934⟩,⟨(R u113 Z2713 113),(R Z6448 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z503,Z4004,(R Z7587 u64 64),Z503⟩,⟨Z1388,Z4858,Z1388,Z1388⟩,⟨(R (R Z2077 u103 103) u120 120),Z5769,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R Z2997 u126 126),Z6620,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3335,(R Z6880 u64 64),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4170,(R Z7836 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1553,Z5081,Z1553,Z1553⟩,⟨(R u109 Z2322 109),Z6132,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z185,Z3614,(R (R Z7301 u16 16) u80 80),Z185⟩,⟨Z1017,Z4512,Z1017,Z1017⟩,⟨(R Z1814 u103 103),Z5366,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2529 49),(R (R Z6308 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z365,Z3843,(R (R Z7445 u16 16) u80 80),Z365⟩,⟨Z1218,Z4754,Z1218,Z1218⟩,⟨Z1961,Z5611,Z1961,Z1961⟩,⟨(R u56 Z2796 56),(R Z6488 u88 88),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u15 Z530 15),Z4030,(R Z7661 u88 88),(R u15 Z530 15)⟩,⟨Z1419,Z4907,Z1419,Z1419⟩,⟨Z2144,Z5960,Z2144,Z2144⟩,⟨(R u124 Z3032 124),Z6696,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3427,(R (R Z7068 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z936,Z4288,Z936,Z936⟩,⟨(R u93 Z1594 93),Z5126,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6178,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z244,Z3652,Z7354,Z244⟩,⟨Z1042,Z4552,Z1042,Z1042⟩,⟨(R Z1843 u44 44),Z5411,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u49 Z2576 49),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3876,(R (R Z7465 u16 16) u80 80),(R (R Z405 u80 80) u88 88)⟩,⟨Z1317,Z4793,Z1317,Z1317⟩,⟨(R u39 Z1987 39),Z5657,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u56 Z2847 56),Z6536,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z567,Z4075,Z7697,Z567⟩,⟨(R u124 Z1448 124),Z4946,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2204,Z6008,Z2204,Z2204⟩,⟨(R u124 (R u108 Z3088 108) 124),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3488,(R Z7116 u88 88),(R u1 Z104 1)⟩,⟨Z971,Z4425,Z971,Z971⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5151,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z6228,(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64)⟩⟩,⟨⟨Z288,Z3718,(R (R Z7402 u16 16) u80 80),Z288⟩,⟨(R (R u86 Z1144 86) u88 88),Z4602,(R (R u86 Z1144 86) u88 88),(R (R u86 Z1144 86) u88 88)⟩,⟨Z1860,Z5533,Z1860,Z1860⟩,⟨(R u113 Z2615 113),Z6408,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z475,Z3973,(R (R (R Z7488 u16 16) u64 64) u80 80),Z475⟩,⟨Z1355,Z4831,Z1355,Z1355⟩,⟨(R u39 Z2037 39),Z5711,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u113 Z2927 113),Z6578,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u108 Z611 108),Z4096,Z7739,(R u108 Z611 108)⟩,⟨(R u29 Z1474 29),Z4985,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u108 Z2269 108),(R Z6054 u88 88),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z6807,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3314 u120 120) u126 126),Z6851,(R u65 Z21 65)⟩,⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),Z4148,Z7784,(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨(R u29 Z1501 29),Z5022,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2299 45),Z6106,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z165,Z3566,(R (R (R Z7201 u16 16) u64 64) u80 80),Z165⟩,⟨Z998,Z4470,Z998,Z998⟩,⟨Z1762,Z5340,Z1762,Z1762⟩,⟨(R u113 Z2516 113),Z6280,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z3773,(R (R (R Z7430 u16 16) u80 80) u88 88),(R (R Z348 u79 79) u103 103)⟩,⟨(R Z1195 u88 88),Z4735,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1942,Z5588,Z1942,Z1942⟩,⟨Z2731,(R Z6456 u88 88),Z2731,Z2731⟩⟩,⟨⟨Z508,Z4010,Z7618,Z508⟩,⟨Z1400,Z4867,Z1400,Z1400⟩,⟨(R (R Z2081 u103 103) u120 120),Z5782,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z3017,Z6656,Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3351,(R (R Z6936 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z907,Z4187,Z907,Z907⟩,⟨(R u29 Z1557 29),Z5103,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2326 109),Z6140,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z189,Z3618,(R (R Z7305 u16 16) u80 80),Z189⟩,⟨Z1024,Z4525,Z1024,Z1024⟩,⟨Z1819,Z5373,Z1819,Z1819⟩,⟨(R u113 Z2549 113),(R (R Z6316 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z376,Z3850,(R (R Z7451 u16 16) u80 80),Z376⟩,⟨Z1254,Z4758,Z1254,Z1254⟩,⟨Z1965,Z5619,Z1965,Z1965⟩,⟨Z2828,Z6498,Z2828,Z2828⟩⟩,⟨⟨Z542,Z4047,(R Z7665 u88 88),Z542⟩,⟨Z1427,Z4911,Z1427,Z1427⟩,⟨(R Z2157 u44 44),Z5974,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3038,(R (R Z6716 u16 16) u80 80),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3451,(R (R Z7072 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z953,Z4296,Z953,Z953⟩,⟨(R Z1628 u64 64),Z5131,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u109 Z2360 109),Z6192,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z262,Z3674,Z7364,Z262⟩,⟨(R u93 (R u86 Z1070 86) 93),Z4564,(R u93 (R u86 Z1070 86) 93),(R u93 (R u86 Z1070 86) 93)⟩,⟨Z1848,Z5512,Z1848,Z1848⟩,⟨(R u49 Z2586 49),(R Z6354 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3880,(R (R Z7475 u16 16) u80 80),(R u65 Z434 65)⟩,⟨Z1327,Z4814,Z1327,Z1327⟩,⟨(R u39 Z1996 39),Z5666,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u56 Z2856 56),Z6548,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R Z586 u16 16),Z4079,Z7706,(R Z586 u16 16)⟩,⟨(R u124 Z1452 124),Z4967,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R (R Z2211 u44 44) u47 47),Z6024,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R u124 (R u108 Z3092 108) 124),(R (R Z6785 u16 16) u80 80),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3495,(R Z7151 u64 64),(R u65 Z118 65)⟩,⟨Z981,Z4430,Z981,Z981⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5159,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u108 Z2473 108),Z6238,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R u86 Z292 86),Z3735,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u86 Z292 86)⟩,⟨Z1148,Z4652,Z1148,Z1148⟩,⟨(R u108 Z1864 108),Z5541,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2628,Z6416,Z2628,Z2628⟩⟩,⟨⟨Z483,Z3978,(R Z7501 u88 88),Z483⟩,⟨Z1359,Z4838,Z1359,Z1359⟩,⟨Z2041,Z5719,Z2041,Z2041⟩,⟨Z2946,Z6588,Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4104,Z7744,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1485 93),Z4992,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6064,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3211,(R Z6821 u88 88),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3320,Z6858,(R u65 Z25 65)⟩,⟨Z830,Z4155,(R Z7793 u64 64),Z830⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5037,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2314 109),Z6114,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z173,Z3581,Z7278,Z173⟩,⟨Z1002,Z4486,Z1002,Z1002⟩,⟨(R u39 Z1782 39),Z5347,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2521 113),Z6288,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3797,(R (R Z7435 u16 16) u80 80),(R (R Z352 u79 79) u103 103)⟩,⟨(R Z1199 u88 88),Z4740,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1947,Z5597,Z1947,Z1947⟩,⟨(R u62 (R u56 Z2748 56) 62),(R Z6464 u88 88),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z512,Z4015,(R Z7641 u88 88),Z512⟩,⟨Z1410,Z4875,Z1410,Z1410⟩,⟨(R u45 Z2090 45),Z5802,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z3022 u60 60),Z6666,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3373,(R (R Z6941 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R u86 Z922 86),Z4263,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5109,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u45 Z2331 45),Z6154,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z193,Z3633,(R Z7332 u88 88),Z193⟩,⟨Z1031,Z4529,Z1031,Z1031⟩,⟨Z1825,Z5381,Z1825,Z1825⟩,⟨(R u113 Z2553 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z380,Z3856,(R (R Z7456 u16 16) u80 80),Z380⟩,⟨(R u93 Z1287 93),Z4763,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1971,Z5633,Z1971,Z1971⟩,⟨(R (R Z2836 u103 103) u120 120),Z6510,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z558,Z4052,(R Z7678 u88 88),Z558⟩,⟨Z1440,Z4916,Z1440,Z1440⟩,⟨(R u108 Z2166 108),Z5986,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u124 Z3079 124),(R (R Z6749 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3456,(R (R Z7078 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z958,Z4378,Z958,Z958⟩,⟨(R (R Z1632 u16 16) u64 64),Z5138,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u109 Z2409 109),Z6202,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u86 Z276 86),Z3682,(R Z7376 u64 64),(R u86 Z276 86)⟩,⟨(R u93 Z1083 93),Z4569,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u108 Z1852 108),Z5520,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u49 Z2591 49),Z6366,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3884,(R (R Z7479 u16 16) u80 80),(R u65 Z447 65)⟩,⟨Z1341,Z4819,Z1341,Z1341⟩,⟨(R (R u39 Z2002 39) u47 47),Z5675,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R (R u56 Z2864 56) u64 64),Z6558,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z593,Z4083,Z7718,Z593⟩,⟨Z1456,Z4972,Z1456,Z1456⟩,⟨(R u108 Z2219 108),Z6034,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u124 Z3096 124),(R (R Z6791 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3501,(R Z7169 u64 64),(R u65 Z128 65)⟩,⟨Z985,Z4436,Z985,Z985⟩,⟨Z1712,Z5173,Z1712,Z1712⟩,⟨(R u49 Z2497 49),(R Z6248 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u39 Z307 39),Z3741,(R (R Z7414 u16 16) u80 80),(R u39 Z307 39)⟩,⟨Z1154,Z4670,Z1154,Z1154⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5550,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u124 Z2663 124),Z6428,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z491,Z3993,Z7533,Z491⟩,⟨Z1369,Z4843,Z1369,Z1369⟩,⟨(R u56 Z2046 56),Z5733,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u62 Z2964 62),(R Z6598 u64 64),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z4120,Z7755,(R (R Z693 u13 13) u16 16)⟩,⟨(R u93 Z1489 93),Z4997,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u124 (R u108 Z2278 108) 124),Z6078,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨(R (R Z3237 u47 47) u61 61),Z6829,(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3327,Z6870,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4164,Z7806,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1529 93),Z5074,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2318 109),(R Z6124 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z178,Z3591,(R (R Z7296 u16 16) u80 80),Z178⟩,⟨Z1006,Z4495,Z1006,Z1006⟩,⟨Z1789,Z5357,Z1789,Z1789⟩,⟨(R u49 Z2525 49),(R (R Z6300 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z357,Z3827,(R (R Z7441 u16 16) u80 80),Z357⟩,⟨(R u56 Z1208 56),Z4745,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1953,Z5603,Z1953,Z1953⟩,⟨Z2787,(R Z6478 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u15 Z524 15),Z4025,(R (R Z7651 u64 64) u88 88),(R u15 Z524 15)⟩,⟨Z1414,Z4889,Z1414,Z1414⟩,⟨(R u109 Z2122 109),Z5842,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3028 124),Z6680,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3395,(R (R Z7038 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R u86 Z926 86),Z4277,(R u86 Z926 86),(R u86 Z926 86)⟩,⟨(R u93 Z1581 93),Z5117,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6168 u64 64),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨(R u65 Z221 65),Z3641,Z7345,(R u65 Z221 65)⟩,⟨(R Z1038 u88 88),Z4534,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1834,Z5389,Z1834,Z1834⟩,⟨(R u113 Z2557 113),(R (R Z6336 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3868,(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R Z400 u80 80) u88 88)⟩,⟨Z1304,Z4788,Z1304,Z1304⟩,⟨Z1975,Z5646,Z1975,Z1975⟩,⟨(R u56 Z2841 56),Z6520,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z562,Z4070,Z7688,Z562⟩,⟨Z1444,Z4940,Z1444,Z1444⟩,⟨(R u108 Z2178 108),Z5994,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u124 (R u108 Z3084 108) 124),Z6771,(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3463,Z7089,(R u1 Z100 1)⟩,⟨Z967,Z4402,Z967,Z967⟩,⟨(R (R Z1656 u80 80) u88 88),Z5143,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),Z6216,(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩⟩,⟨⟨(R u86 Z283 86),Z3707,(R (R Z7398 u16 16) u80 80),(R u86 Z283 86)⟩,⟨(R u86 Z1139 86),Z4595,(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z1856,Z5526,Z1856,Z1856⟩,⟨(R u113 Z2605 113),(R Z6398 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z465,Z3923,(R (R Z7484 u16 16) u80 80),Z465⟩,⟨Z1348,Z4826,Z1348,Z1348⟩,⟨(R u56 (R u39 Z2033 39) 56),Z5697,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u49 Z2901 49),(R Z6566 u64 64),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u108 Z601 108),Z4087,Z7733,(R u108 Z601 108)⟩,⟨Z1460,Z4979,Z1460,Z1460⟩,⟨(R u108 Z2224 108),(R (R Z6042 u16 16) u80 80),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6795,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨Z141,Z3517,(R (R Z7192 u16 16) u80 80),Z141⟩,⟨Z990,Z4447,Z990,Z990⟩,⟨Z1735,Z5186,Z1735,Z1735⟩,⟨(R u113 Z2508 113),Z6256,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3760,(R (R Z7419 u16 16) u80 80),(R u15 Z314 15)⟩,⟨Z1167,Z4676,Z1167,Z1167⟩,⟨(R u109 Z1917 109),Z5558,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2677 u120 120),Z6440,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z498,Z3998,(R Z7570 u88 88),Z498⟩,⟨Z1381,Z4850,Z1381,Z1381⟩,⟨Z2067,Z5746,Z2067,Z2067⟩,⟨(R u124 Z2976 124),Z6612,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z715,Z4135,(R Z7765 u64 64),Z715⟩,⟨(R u93 Z1493 93),Z5005,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6088,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨Z3259,Z6836,Z3259,Z3259⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u124 Z3297 124),(R Z6847 u64 64),(R u1 Z18 1)⟩,⟨(R Z721 u80 80),Z4144,(R Z7775 u64 64),(R Z721 u80 80)⟩,⟨(R u93 Z1498 93),Z5015,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u124 (R u108 Z2287 108) 124),(R Z6100 u64 64),(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩⟩,⟨⟨Z162,Z3542,(R (R Z7198 u16 16) u80 80),Z162⟩,⟨Z995,Z4465,Z995,Z995⟩,⟨Z1759,Z5334,Z1759,Z1759⟩,⟨(R u113 Z2513 113),Z6270,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z329,Z3765,(R (R (R Z7425 u16 16) u80 80) u88 88),Z329⟩,⟨Z1187,Z4707,Z1187,Z1187⟩,⟨Z1936,Z5576,Z1936,Z1936⟩,⟨(R u113 Z2714 113),(R Z6450 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z504,Z4006,(R Z7596 u64 64),Z504⟩,⟨Z1391,Z4859,Z1391,Z1391⟩,⟨(R Z2078 u103 103),Z5773,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2999,Z6622,Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z35,Z3337,(R (R Z6886 u16 16) u80 80),Z35⟩,⟨Z883,Z4171,(R Z7839 u64 64),Z883⟩,⟨(R u29 Z1554 29),Z5083,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2323 109),Z6134,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z186,Z3615,(R (R Z7302 u16 16) u80 80),Z186⟩,⟨Z1018,Z4516,Z1018,Z1018⟩,⟨Z1815,Z5367,Z1815,Z1815⟩,⟨(R u49 Z2530 49),(R (R Z6310 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z366,Z3847,(R (R Z7447 u16 16) u80 80),Z366⟩,⟨(R u56 Z1219 56),Z4755,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1962,Z5612,Z1962,Z1962⟩,⟨(R u56 (R u39 Z2797 39) 56),(R (R Z6490 u64 64) u88 88),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u15 Z531 15),Z4031,(R Z7662 u88 88),(R u15 Z531 15)⟩,⟨Z1421,Z4908,Z1421,Z1421⟩,⟨Z2145,Z5968,Z2145,Z2145⟩,⟨(R u124 Z3033 124),(R Z6698 u64 64),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3430,(R (R Z7069 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z941,Z4292,Z941,Z941⟩,⟨Z1606,Z5127,Z1606,Z1606⟩,⟨(R u109 Z2356 109),Z6180,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z247,Z3656,Z7356,Z247⟩,⟨(R u29 Z1056 29),Z4556,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1845,Z5509,Z1845,Z1845⟩,⟨(R u49 Z2577 49),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z406,Z3877,(R (R Z7466 u16 16) u80 80),Z406⟩,⟨Z1321,Z4794,Z1321,Z1321⟩,⟨(R u39 Z1989 39),Z5658,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u56 Z2850 56),Z6538,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z568,Z4076,Z7699,Z568⟩,⟨(R u124 Z1449 124),Z4947,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2205,Z6012,Z2205,Z2205⟩,⟨(R u124 Z3089 124),(R (R Z6782 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3489,(R (R Z7117 u64 64) u88 88),(R u65 Z115 65)⟩,⟨Z972,Z4426,Z972,Z972⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5152,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u108 Z2466 108),(R Z6232 u64 64),(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R u86 Z289 86),Z3719,(R (R Z7403 u16 16) u80 80),(R u86 Z289 86)⟩,⟨(R (R u86 Z1145 86) u88 88),Z4603,(R (R u86 Z1145 86) u88 88),(R (R u86 Z1145 86) u88 88)⟩,⟨(R u108 Z1861 108),Z5535,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2616 113),Z6410,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z476,Z3974,(R Z7489 u88 88),Z476⟩,⟨Z1356,Z4832,Z1356,Z1356⟩,⟨(R u56 (R u39 Z2038 39) 56),Z5712,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u113 Z2928 113),Z6580,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z612 u80 80),Z4100,(R Z7740 u64 64),(R Z612 u80 80)⟩,⟨(R u29 Z1477 29),Z4986,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u108 Z2270 108),(R Z6056 u88 88),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z6812,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3317,Z6852,(R u65 Z22 65)⟩,⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z4151,Z7785,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R u29 Z1503 29),Z5023,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2306 45),Z6108,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z166,Z3572,Z7259,Z166⟩,⟨Z999,Z4472,Z999,Z999⟩,⟨Z1763,Z5341,Z1763,Z1763⟩,⟨(R u113 Z2517 113),Z6282,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3774,(R (R (R Z7432 u16 16) u80 80) u88 88),(R Z349 u103 103)⟩,⟨(R Z1196 u88 88),Z4737,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1943,Z5589,Z1943,Z1943⟩,⟨Z2734,(R Z6458 u88 88),Z2734,Z2734⟩⟩,⟨⟨Z509,Z4011,(R Z7634 u88 88),Z509⟩,⟨Z1407,Z4869,Z1407,Z1407⟩,⟨(R Z2082 u120 120),Z5796,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3018,Z6658,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3352,(R (R Z6937 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R Z908 u22 22),Z4188,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u29 Z1564 29),Z5104,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2328 109),Z6146,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z190,Z3619,(R (R (R Z7306 u16 16) u64 64) u80 80),Z190⟩,⟨Z1025,Z4526,Z1025,Z1025⟩,⟨Z1821,Z5375,Z1821,Z1821⟩,⟨(R u113 Z2550 113),(R (R Z6318 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3852,(R (R (R Z7452 u16 16) u64 64) u80 80),(R Z377 u16 16)⟩,⟨(R u29 Z1255 29),Z4759,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1966,Z5620,Z1966,Z1966⟩,⟨Z2831,Z6500,Z2831,Z2831⟩⟩,⟨⟨Z546,Z4048,(R Z7673 u88 88),Z546⟩,⟨Z1430,Z4912,Z1430,Z1430⟩,⟨(R Z2158 u44 44),Z5980,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3043,(R (R Z6733 u16 16) u80 80),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3452,(R (R Z7073 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z954,Z4369,Z954,Z954⟩,⟨(R (R Z1629 u16 16) u64 64),Z5132,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2362 109),Z6194,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R Z270 u22 22),Z3675,(R Z7369 u64 64),(R Z270 u22 22)⟩,⟨(R u93 (R u86 Z1076 86) 93),Z4565,(R u93 (R u86 Z1076 86) 93),(R u93 (R u86 Z1076 86) 93)⟩,⟨(R u108 Z1849 108),Z5514,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u49 Z2588 49),Z6358,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3881,(R (R Z7476 u16 16) u80 80),(R u65 Z440 65)⟩,⟨Z1328,Z4815,Z1328,Z1328⟩,⟨(R (R u39 Z1998 39) u47 47),Z5667,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u56 Z2859 56),Z6552,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4080,Z7707,(R (R Z587 u16 16) u44 44)⟩,⟨Z1453,Z4968,Z1453,Z1453⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z6028 u64 64),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u124 Z3093 124),(R (R Z6787 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3496,Z7158,(R u65 Z125 65)⟩,⟨Z982,Z4431,Z982,Z982⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5160,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u108 Z2478 108),Z6242,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨(R u86 Z293 86),Z3737,(R (R (R Z7411 u16 16) u80 80) u88 88),(R u86 Z293 86)⟩,⟨Z1149,Z4654,Z1149,Z1149⟩,⟨Z1867,Z5542,Z1867,Z1867⟩,⟨(R u56 Z2647 56),Z6418,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z486,Z3980,(R Z7503 u88 88),Z486⟩,⟨Z1360,Z4839,Z1360,Z1360⟩,⟨(R u56 Z2042 56),Z5720,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u62 Z2952 62),Z6592,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z671,Z4117,Z7746,Z671⟩,⟨(R u93 Z1486 93),Z4993,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u108 Z2275 108),Z6066,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z6823 u88 88),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3323,Z6859,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4156,Z7803,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5042,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2315 109),Z6118,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z174,Z3582,(R Z7286 u64 64),Z174⟩,⟨Z1003,Z4487,Z1003,Z1003⟩,⟨(R u39 Z1783 39),Z5351,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨Z2522,(R (R Z6294 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z353,Z3799,(R (R Z7436 u16 16) u80 80),Z353⟩,⟨Z1200,Z4741,Z1200,Z1200⟩,⟨Z1948,Z5599,Z1948,Z1948⟩,⟨(R u86 Z2770 86),(R Z6470 u88 88),(R u86 Z2770 86),(R u86 Z2770 86)⟩⟩,⟨⟨(R u15 Z518 15),Z4016,(R (R Z7642 u64 64) u88 88),(R u15 Z518 15)⟩,⟨Z1411,Z4883,Z1411,Z1411⟩,⟨Z2107,Z5806,Z2107,Z2107⟩,⟨(R Z3023 u60 60),Z6668,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3375,(R (R Z6944 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z923,Z4264,Z923,Z923⟩,⟨(R u29 Z1568 29),Z5110,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6156,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R u1 Z195 1),Z3635,(R Z7339 u88 88),(R u1 Z195 1)⟩,⟨Z1035,Z4531,Z1035,Z1035⟩,⟨Z1828,Z5383,Z1828,Z1828⟩,⟨(R u113 Z2554 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z383,Z3857,(R (R Z7457 u16 16) u80 80),Z383⟩,⟨(R u93 Z1292 93),Z4767,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1972,Z5637,Z1972,Z1972⟩,⟨(R (R Z2837 u103 103) u120 120),Z6512,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R Z559 u79 79),Z4058,(R (R Z7681 u64 64) u88 88),(R Z559 u79 79)⟩,⟨Z1441,Z4920,Z1441,Z1441⟩,⟨(R u108 Z2175 108),Z5988,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u124 Z3080 124),(R (R Z6764 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3458,(R (R Z7080 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z959,Z4384,Z959,Z959⟩,⟨(R (R Z1653 u80 80) u88 88),Z5139,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u109 Z2411 109),Z6204,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z277,Z3684,Z7383,Z277⟩,⟨(R u86 Z1127 86),Z4572,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u108 Z1853 108),Z5521,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2602 113),Z6378,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z455,Z3885,(R (R Z7480 u16 16) u80 80),Z455⟩,⟨Z1342,Z4820,Z1342,Z1342⟩,⟨Z2030,Z5679,Z2030,Z2030⟩,⟨(R (R u56 Z2865 56) u64 64),Z6560,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z594,Z4084,Z7719,Z594⟩,⟨(R u124 Z1457 124),Z4973,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u108 Z2220 108),Z6036,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u124 (R u108 Z3097 108) 124),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3503,(R (R Z7173 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z986,Z4442,Z986,Z986⟩,⟨Z1723,Z5177,Z1723,Z1723⟩,⟨(R u49 Z2505 49),Z6250,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3756,(R (R Z7415 u16 16) u80 80),(R u15 Z308 15)⟩,⟨Z1155,Z4671,Z1155,Z1155⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5552,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2664,Z6432,Z2664,Z2664⟩⟩,⟨⟨Z492,Z3994,Z7552,Z492⟩,⟨Z1370,Z4844,Z1370,Z1370⟩,⟨(R u56 Z2047 56),Z5737,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u62 Z2965 62),(R Z6600 u64 64),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4126,Z7757,(R (R Z694 u13 13) u16 16)⟩,⟨(R u93 Z1490 93),Z5001,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u108 Z2279 108),Z6080,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3242,Z6830,Z3242,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3328,Z6871,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4166,(R Z7807 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 (R u86 Z1531 86) 93),Z5075,(R u93 (R u86 Z1531 86) 93),(R u93 (R u86 Z1531 86) 93)⟩,⟨(R u109 Z2319 109),Z6126,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z179,Z3595,(R (R Z7297 u16 16) u80 80),Z179⟩,⟨Z1007,Z4496,Z1007,Z1007⟩,⟨Z1811,Z5358,Z1811,Z1811⟩,⟨(R u49 Z2526 49),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z359,Z3829,(R (R Z7442 u16 16) u80 80),Z359⟩,⟨Z1209,Z4746,Z1209,Z1209⟩,⟨Z1954,Z5607,Z1954,Z1954⟩,⟨(R u56 (R u39 Z2793 39) 56),(R Z6480 u88 88),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨(R u15 Z525 15),Z4026,(R Z7652 u88 88),(R u15 Z525 15)⟩,⟨Z1415,Z4893,Z1415,Z1415⟩,⟨(R u109 Z2128 109),Z5846,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3029 124),(R Z6688 u64 64),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3412,(R (R Z7053 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R u86 Z927 86),Z4278,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨(R u93 Z1583 93),Z5118,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2336 45),Z6172,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3642,Z7347,(R u65 Z227 65)⟩,⟨Z1039,Z4535,Z1039,Z1039⟩,⟨Z1837,Z5398,Z1837,Z1837⟩,⟨(R u113 Z2558 113),(R (R Z6340 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z402 u88 88),Z3873,(R (R Z7462 u16 16) u80 80),(R Z402 u88 88)⟩,⟨Z1307,Z4789,Z1307,Z1307⟩,⟨Z1976,Z5653,Z1976,Z1976⟩,⟨(R u56 Z2843 56),Z6524,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z563 u79 79),Z4071,Z7689,(R Z563 u79 79)⟩,⟨Z1445,Z4941,Z1445,Z1445⟩,⟨Z2182,Z5996,Z2182,Z2182⟩,⟨(R u124 Z3085 124),Z6773,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3464,(R Z7107 u88 88),(R u1 Z101 1)⟩,⟨Z968,Z4403,Z968,Z968⟩,⟨(R (R Z1657 u80 80) u88 88),Z5147,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u47 47),Z6218,(R (R (R Z2457 u16 16) u44 44) u47 47),(R (R (R Z2457 u16 16) u44 44) u47 47)⟩⟩,⟨⟨(R u86 Z285 86),Z3708,(R (R (R Z7399 u16 16) u80 80) u88 88),(R u86 Z285 86)⟩,⟨(R u86 Z1140 86),Z4596,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z1857,Z5527,Z1857,Z1857⟩,⟨(R u113 Z2612 113),(R Z6402 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z466,Z3938,(R (R (R Z7485 u16 16) u64 64) u80 80),Z466⟩,⟨Z1350,Z4827,Z1350,Z1350⟩,⟨(R u39 Z2034 39),Z5701,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u49 Z2902 49),(R Z6568 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z605,Z4088,Z7735,Z605⟩,⟨(R u29 Z1468 29),Z4980,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u108 Z2225 108),(R (R Z6044 u16 16) u80 80),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6800,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨Z158,Z3524,(R (R Z7193 u16 16) u80 80),Z158⟩,⟨Z991,Z4449,Z991,Z991⟩,⟨Z1736,Z5328,Z1736,Z1736⟩,⟨(R u113 Z2509 113),Z6258,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z3761,(R (R Z7421 u16 16) u80 80),(R u39 (R u15 Z315 15) 39)⟩,⟨Z1169,Z4690,Z1169,Z1169⟩,⟨(R Z1920 u103 103),Z5566,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2682 49),Z6442,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z499,Z3999,(R Z7572 u88 88),Z499⟩,⟨Z1382,Z4852,Z1382,Z1382⟩,⟨Z2069,Z5754,Z2069,Z2069⟩,⟨(R u124 Z2986 124),Z6614,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z717,Z4136,Z7770,Z717⟩,⟨(R u93 Z1494 93),Z5006,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u108 Z2283 108),Z6092,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3260,(R Z6838 u64 64),Z3260,Z3260⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39320 ok39320)
