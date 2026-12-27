import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s38667 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473695) (lf 1153040264211398712) (lf 57349)) (node (lf 7969822186296669536392) (lf 1080987066810892384) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1564861) (lf 7084324435803647606824) (lf 1564861) (lf 1564861)) (node (lf 1810525) (lf 1099005862830047336) (lf 1810525) (lf 1810525))) (node (node (lf 1122313) (lf 3473749) (lf 1122313) (lf 1122313)) (node (lf 3154436103) (lf 810727103401459728) (lf 3154436103) (lf 3154436103)) (node (lf 12027736550504384708614) (lf 8855247898978539700270) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315693637) (lf 1153022668803866632) (lf 7315693637) (lf 7315693637))) (node (node (lf 112711552966797) (lf 878294295977984016) (lf 112711552966797) (lf 112711552966797)) (node (lf 7315234853) (lf 8264952076524132401176) (lf 7315234853) (lf 7315234853)) (node (lf 13758931085) (lf 1080987063388209236) (lf 13758931085) (lf 13758931085)) (node (lf 132507057823917) (lf 6124994653782087483412) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 86321931657363) (lf 783720897659125804) (lf 86321931657363) (lf 86321931657363)) (node (lf 1482805) (lf 8855301932278463594524) (lf 1482805) (lf 1482805)) (node (lf 122610110881991) (lf 891797948437413910) (lf 122610110881991) (lf 122610110881991)) (node (lf 206715971502136) (lf 127556637229126) (lf 206715971502136) (lf 206715971502136)))) (node (node (node (lf 1204363) (lf 3178801) (lf 140753998741572) (lf 1204363)) (node (lf 85837127663780156267462668) (lf 6198808649475800924176) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094009373) (lf 8265006128515753967656) (lf 4094009373) (lf 4094009373)) (node (lf 6510338079) (lf 8707502788712033533960) (lf 6510338079) (lf 6510338079))) (node (node (lf 84122371432581) (lf 3375457) (lf 84122371432581) (lf 84122371432581)) (node (lf 3825541159) (lf 1008885487811330064) (lf 3825541159) (lf 3825541159)) (node (lf 48933166948361) (lf 8265105211006091182126) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449944167) (lf 1153040260990173192) (lf 7449944167) (lf 7449944167))) (node (node (lf 87420906365067) (lf 878294296514854936) (lf 87420906365067) (lf 87420906365067)) (node (lf 3154468879) (lf 1008889885857841176) (lf 3154468879) (lf 3154468879)) (node (lf 16040681615) (lf 135250333204488) (lf 16040681615) (lf 16040681615)) (node (lf 16175194343) (lf 8707754996888236507156) (lf 16175194343) (lf 16175194343))) (node (node (lf 47830836387863) (lf 900827139535339566) (lf 47830836387863) (lf 47830836387863)) (node (lf 103916265447589) (lf 6420223629252828135454) (lf 103916265447589) (lf 103916265447589)) (node (lf 1777753) (lf 2097307) (lf 1777753) (lf 1777753)) (node (lf 25636487262) (lf 16510713964) (lf 25636487262) (lf 25636487262)))) (node (node (node (lf 10000343173) (lf 3506491) (lf 140753999036520) (lf 10000343173)) (node (lf 999903581552459918) (lf 7526983229984559317008) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 175926223011896) (lf 783720898799976492) (lf 175926223011896) (lf 175926223011896)) (node (lf 15101321433) (lf 90169080578056) (lf 15101321433) (lf 15101321433))) (node (node (lf 1138699) (lf 3309933) (lf 1138699) (lf 1138699)) (node (lf 101716168335525) (lf 6420178589958019465240) (lf 101716168335525) (lf 101716168335525)) (node (lf 14564270277) (lf 8265105214304626065460) (lf 14564270277) (lf 14564270277)) (node (lf 1908841) (lf 127552744914956) (lf 1908841) (lf 1908841))) (node (node (lf 6420178585566483398790) (lf 864776894657355804) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3154485289) (lf 7527028272577902870556) (lf 3154485289) (lf 3154485289)) (node (lf 16175079629) (lf 1098963530625744908) (lf 16175079629) (lf 16175079629)) (node (lf 16175194345) (lf 101166076067876) (lf 16175194345) (lf 16175194345))) (node (node (lf 963857191877664914) (lf 900827140743299136) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 170428060811286) (lf 7527055295275178770462) (lf 170428060811286) (lf 170428060811286)) (node (lf 5973286937) (lf 1044926383417786406) (lf 5973286937) (lf 5973286937)) (node (lf 3514795) (lf 8781541981979301953572) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617368583) (lf 3227975) (lf 2617368583) (lf 2617368583)) (node (lf 88255274414891845003001860) (lf 7379472327789397770256) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 8265042159511796252716) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 8560027915313891016712) (lf 1876131) (lf 1876131))) (node (node (lf 42334217805837) (lf 3219847) (lf 42334217805837) (lf 42334217805837)) (node (lf 3154485291) (lf 7084324427007554584600) (lf 3154485291) (lf 3154485291)) (node (lf 1663115) (lf 8855401031261475225664) (lf 1663115) (lf 1663115)) (node (lf 1080992018976014504) (lf 108861181181966) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 12013723795) (lf 1008893184392585246) (lf 12013723795) (lf 12013723795)) (node (lf 4362412049) (lf 7527055294175667142684) (lf 4362412049) (lf 4362412049)) (node (lf 64327135043605) (lf 135250333253646) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679221) (lf 108863999754296) (lf 7852679221) (lf 7852679221))) (node (node (lf 84628054252196339615170568) (lf 1080973869248479299) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 3825639449) (lf 7527172388865490616350) (lf 3825639449) (lf 3825639449)) (node (lf 778315) (lf 1062957274601717828) (lf 778315) (lf 778315)) (node (lf 3457297) (lf 8707755006783841157158) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 548871) (lf 3195173) (lf 1153052358839484472) (lf 548871)) (node (lf 237595) (lf 5829855753602429288464) (lf 237595) (lf 237595)) (node (lf 1564851) (lf 8264916056523206393896) (lf 1564851) (lf 1564851)) (node (lf 6241820749) (lf 1099009161364930670) (lf 6241820749) (lf 6241820749))) (node (node (lf 79790579942186610048679940) (lf 3408215) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005338443943) (lf 7527136352371890192400) (lf 127005338443943) (lf 127005338443943)) (node (lf 118210990497927) (lf 8265006131814288850990) (lf 118210990497927) (lf 118210990497927)) (node (lf 6778560549) (lf 1107993269600026632) (lf 6778560549) (lf 6778560549))) (node (node (lf 7527046286980976582794) (lf 783705504496336912) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 95119232770189) (lf 864774696976515096) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886822541) (lf 698139315229851656) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676941) (lf 91269397528596) (lf 15906676941) (lf 15906676941))) (node (node (lf 99516339658901) (lf 900827139401121836) (lf 99516339658901) (lf 99516339658901)) (node (lf 64324987297813) (lf 8855337961075482624028) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415255) (lf 1098963531296833558) (lf 135804250415255) (lf 135804250415255)) (node (lf 1693417238545760312) (lf 17181491270) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 1089541) (lf 3375413) (lf 9002983994349209714758) (lf 1089541)) (node (lf 990878240020267148) (lf 7084252365015470014480) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1581245) (lf 8855337967672552390696) (lf 1581245) (lf 1581245)) (node (lf 15101321431) (lf 5534689829625983565832) (lf 15101321431) (lf 15101321431))) (node (node (lf 110511187370117) (lf 3490145) (lf 110511187370117) (lf 110511187370117)) (node (lf 57728185999399) (lf 5829873772398985314328) (lf 57728185999399) (lf 57728185999399)) (node (lf 12101460469257547055112) (lf 864790090139303988) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7449927719) (lf 9003083039456151584776) (lf 7449927719) (lf 7449927719))) (node (node (lf 96216999387271) (lf 83568521404440) (lf 96216999387271) (lf 96216999387271)) (node (lf 25841409253391) (lf 8855446045267516456984) (lf 25841409253391) (lf 25841409253391)) (node (lf 1679561) (lf 698140415009931276) (lf 1679561) (lf 1679561)) (node (lf 16040911023) (lf 91269531746326) (lf 16040911023) (lf 16040911023))) (node (node (lf 2080563207) (lf 1008901980485607470) (lf 2080563207) (lf 2080563207)) (node (lf 103915996881045) (lf 8264898036627138740254) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510288983) (lf 891802896575283236) (lf 6510288983) (lf 6510288983)) (node (lf 17248821441) (lf 17181868148) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11074117765) (lf 3408193) (lf 11074117765) (lf 11074117765)) (node (lf 352291) (lf 6346436645261274316816) (lf 352291) (lf 352291)) (node (lf 1153027620231151800) (lf 7527082324569524437036) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 17248821465) (lf 108860778528776) (lf 17248821465) (lf 17248821465))) (node (node (lf 13624254603) (lf 3285391) (lf 13624254603) (lf 13624254603)) (node (lf 128105521160359) (lf 7526983234382605828120) (lf 128105521160359) (lf 128105521160359)) (node (lf 119310502109321) (lf 900825484228100160) (lf 119310502109321) (lf 119310502109321)) (node (lf 108807456308923179341512744) (lf 16509927436) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1140973577) (lf 963856087936163868) (lf 1140973577) (lf 1140973577)) (node (lf 4362461225) (lf 6420241642551826022428) (lf 4362461225) (lf 4362461225)) (node (lf 16174882961) (lf 698140415144149006) (lf 16174882961) (lf 16174882961)) (node (lf 17248952557) (lf 129753378816036) (lf 17248952557) (lf 17248952557))) (node (node (lf 1253401) (lf 963875879145463872) (lf 1253401) (lf 1253401)) (node (lf 3825639465) (lf 7084360459103108497438) (lf 3825639465) (lf 3825639465)) (node (lf 119311441666201) (lf 140748629696550) (lf 119311441666201) (lf 119311441666201)) (node (lf 3227913) (lf 1108013062688669732) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4765048839) (lf 3375433) (lf 4765048839) (lf 4765048839)) (node (lf 125905692598437) (lf 8855211853688846254096) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681115943859833552900) (lf 8855355984270085161004) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892515) (lf 6789149491433807593480) (lf 1892515) (lf 1892515))) (node (node (lf 95117487743115) (lf 3408255) (lf 95117487743115) (lf 95117487743115)) (node (lf 11745468587) (lf 8264916047727113371672) (lf 11745468587) (lf 11745468587)) (node (lf 12249124504285601153092) (lf 8855355999663247949896) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15906726091) (lf 130851414065166) (lf 15906726091) (lf 15906726091))) (node (node (lf 15944596496403) (lf 878296496611885096) (lf 15944596496403) (lf 15944596496403)) (node (lf 11215908652483279650832) (lf 8855220867485170778140) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 102762974708232082422267924) (lf 747682760227078164) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16443547829) (lf 134152767569976) (lf 16443547829) (lf 16443547829))) (node (node (lf 101715094462613) (lf 963882476215304259) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288703145) (lf 8855337962174994251806) (lf 106115288703145) (lf 106115288703145)) (node (lf 12765570287955020955674) (lf 140750642962500) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3408153) (lf 1153040263003439142) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1138821) (lf 3326245) (lf 1107994373138202692) (lf 1138821)) (node (lf 1302683) (lf 6641512492847125954576) (lf 1302683) (lf 1302683)) (node (lf 1466523) (lf 783718699776720936) (lf 1466523) (lf 1466523)) (node (lf 1843421) (lf 76974940848136) (lf 1843421) (lf 1843421))) (node (node (lf 79791760605869320014209030) (lf 3211609) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8486285992611741450374) (lf 7527172381168909221904) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646665) (lf 8265042160611307880494) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 8707754990291166740488) (lf 15638241445) (lf 15638241445))) (node (node (lf 17043571204107) (lf 900827137522073616) (lf 17043571204107) (lf 17043571204107)) (node (lf 846771849111306380) (lf 900803493995544600) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1663119) (lf 828747552714588168) (lf 1663119) (lf 1663119)) (node (lf 8855504637150434525356) (lf 118757188632596) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 702645114753925252) (lf 94563637493795) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 93091568007182266614972436) (lf 8855355975473992138780) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 135804653068487) (lf 13153894427) (lf 135804653068487) (lf 135804653068487)) (node (lf 140753864851676) (lf 134154915053656) (lf 140753864851676) (lf 140753864851676)))) (node (node (node (lf 4630585349) (lf 3522869) (lf 9003074066341757288518) (lf 4630585349)) (node (lf 1302559) (lf 8264843985735028801552) (lf 1302559) (lf 1302559)) (node (lf 12684992669) (lf 1008898681950863400) (lf 12684992669) (lf 12684992669)) (node (lf 14967038111) (lf 7305577260705321746440) (lf 14967038111) (lf 14967038111))) (node (node (lf 110512261177481) (lf 3309923) (lf 110512261177481) (lf 110512261177481)) (node (lf 7046766629) (lf 7084252369413516525592) (lf 7046766629) (lf 7046766629)) (node (lf 128106595147973) (lf 900818887158333492) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 81373255860236) (lf 15638257863) (lf 15638257863))) (node (node (lf 11745239183) (lf 711654507528044572) (lf 11745239183) (lf 11745239183)) (node (lf 131403384971407) (lf 6641539521041959993372) (lf 131403384971407) (lf 131403384971407)) (node (lf 1843401) (lf 747682759690207244) (lf 1843401) (lf 1843401)) (node (lf 7584211053) (lf 130851950936086) (lf 7584211053) (lf 7584211053))) (node (node (lf 118207768879251) (lf 900827139937992756) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857885867424759956) (lf 7084324430306089467934) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287332425) (lf 1071946881670430756) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195139) (lf 8560036937906308562980) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221798021) (lf 3547567) (lf 13221798021) (lf 13221798021)) (node (lf 1400995) (lf 7527028265980833103888) (lf 1400995) (lf 1400995)) (node (lf 565315) (lf 7379562415175108132908) (lf 565315) (lf 565315)) (node (lf 876647) (lf 130851011411976) (lf 876647) (lf 876647))) (node (node (lf 42333143932939) (lf 3482023) (lf 42333143932939) (lf 42333143932939)) (node (lf 128104447385737) (lf 6420223625954293252120) (lf 128104447385737) (lf 128104447385737)) (node (lf 15638012041) (lf 918839882737614912) (lf 15638012041) (lf 15638012041)) (node (lf 132506789388457) (lf 1153022669072302092) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9731956877) (lf 774706001822973982) (lf 9731956877) (lf 9731956877)) (node (lf 7583834159) (lf 7527046286976412385308) (lf 7583834159) (lf 7583834159)) (node (lf 5839167571) (lf 828747553117241358) (lf 5839167571) (lf 5839167571)) (node (lf 16577896691) (lf 101166210285606) (lf 16577896691) (lf 16577896691))) (node (node (lf 31337759301641) (lf 1080969471201927232) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362543129) (lf 8264952079822667284510) (lf 4362543129) (lf 4362543129)) (node (lf 119311374549144) (lf 1071957876786708536) (lf 119311374549144) (lf 119311374549144)) (node (lf 3178765) (lf 1153022670817132582) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355786375) (lf 3490121) (lf 13355786375) (lf 13355786375)) (node (lf 125906229502117) (lf 7527055287578597376016) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412634141899923931268) (lf 8265105209906579554348) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990851) (lf 8560036922513145774088) (lf 1990851) (lf 1990851))) (node (node (lf 86321394720901) (lf 3539327) (lf 86321394720901) (lf 86321394720901)) (node (lf 15772016811) (lf 7379481339386699038744) (lf 15772016811) (lf 15772016811)) (node (lf 100344827939107644646129676) (lf 8265105225299742343240) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129722466349) (lf 7305658328797149446158) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 29139004497941) (lf 918826693899681832) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466419) (lf 810733700471226396) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 972862741596012564) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577872086) (lf 118760409858116) (lf 16577872086) (lf 16577872086))) (node (node (lf 119309428007063) (lf 117653516222531) (lf 119309428007063) (lf 119309428007063)) (node (lf 105565532881064) (lf 963857187447930910) (lf 105565532881064) (lf 105565532881064)) (node (lf 1810587) (lf 1071965573368102982) (lf 1810587) (lf 1810587)) (node (lf 3391773) (lf 7305793459875714990136) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138823) (lf 3309863) (lf 8781695121958818873412) (lf 1138823)) (node (lf 10478020865789331144716) (lf 684626313834856464) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362575917) (lf 8264952085320225423400) (lf 4362575917) (lf 4362575917)) (node (lf 1810589) (lf 78074452492296) (lf 1810589) (lf 1810589))) (node (node (lf 110510650499207) (lf 3473755) (lf 110510650499207) (lf 110510650499207)) (node (lf 2751782949) (lf 8855337954478412857360) (lf 2751782949) (lf 2751782949)) (node (lf 57730333745223) (lf 8855355985369596788782) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443547845) (lf 1153030365385375752) (lf 16443547845) (lf 16443547845))) (node (node (lf 25840603750407) (lf 1008885487811190800) (lf 25840603750407) (lf 25840603750407)) (node (lf 8707709974640019669132) (lf 918817892505059352) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1958111) (lf 1044920334828765192) (lf 1958111) (lf 1958111)) (node (lf 7449927727) (lf 16509992980) (lf 7449927727) (lf 7449927727))) (node (node (lf 810733705035423876) (lf 1008913530458210348) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 134702591025331) (lf 8265105201110486532124) (lf 134702591025331) (lf 134702591025331)) (node (lf 9076798002144061571222) (lf 15570526312) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 134156258083004) (lf 134155988795496) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 2483200005) (lf 3506487) (lf 1153049062452035672) (lf 2483200005)) (node (lf 105014031999119) (lf 6420178585559972954128) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953575583) (lf 6641611587432091074604) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457348696) (lf 82472499068936) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 7379454313395251101828) (lf 3342697) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3825541129) (lf 7895909108658213191704) (lf 3825541129) (lf 3825541129)) (node (lf 13490512009) (lf 8265060178308352278580) (lf 13490512009) (lf 13490512009)) (node (lf 16040911015) (lf 101164465455116) (lf 16040911015) (lf 16040911015))) (node (node (lf 96217938911367) (lf 878296495806578716) (lf 96217938911367) (lf 96217938911367)) (node (lf 1071952929991475342) (lf 711654508668895260) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1843345) (lf 972862741059141644) (lf 1843345) (lf 1843345)) (node (lf 132507192107241) (lf 1153012774138593302) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 118208171532435) (lf 1008913530995081268) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825623063) (lf 8264916051025648255006) (lf 3825623063) (lf 3825623063)) (node (lf 5973385241) (lf 828753601303609382) (lf 5973385241) (lf 5973385241)) (node (lf 3293443) (lf 1153022670682914852) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1543577607) (lf 3293509) (lf 1543577607) (lf 1543577607)) (node (lf 29140078338053) (lf 8855193839290336739344) (lf 29140078338053) (lf 29140078338053)) (node (lf 1614019) (lf 8265006130714777223212) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 6125057697579801018376) (lf 1892581) (lf 1892581))) (node (node (lf 42334217707533) (lf 3449251) (lf 42334217707533) (lf 42334217707533)) (node (lf 1044928033423917192) (lf 8264898033328603856920) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1679563) (lf 963875879145603136) (lf 1679563) (lf 1679563)) (node (lf 1080992019110461608) (lf 90169483231246) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1543675923) (lf 918821190502998046) (lf 1543675923) (lf 1543675923)) (node (lf 7583670313) (lf 8855211860285916020764) (lf 7583670313) (lf 7583670313)) (node (lf 1089988771729391762) (lf 1044920335231418382) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880243) (lf 130853024677926) (lf 16577880243) (lf 16577880243))) (node (node (lf 48929945329673) (lf 109964249694280) (lf 48929945329673) (lf 48929945329673)) (node (lf 466969) (lf 864777995511398430) (lf 466969) (lf 466969)) (node (lf 761939) (lf 891820488761327684) (lf 761939) (lf 761939)) (node (lf 3162383) (lf 8781532975879558823974) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11208417415) (lf 3457357) (lf 11208417415) (lf 11208417415)) (node (lf 8412526037914533249156) (lf 8855220860888101011472) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12027736550504451858498) (lf 7379508373079091216430) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7315726437) (lf 7231952413996934955016) (lf 7315726437) (lf 7315726437))) (node (node (lf 112711552868493) (lf 702640711203520528) (lf 112711552868493) (lf 112711552868493)) (node (lf 3020251173) (lf 8855220865286147522584) (lf 3020251173) (lf 3020251173)) (node (lf 13758980237) (lf 8265105227498765598796) (lf 13758980237) (lf 13758980237)) (node (lf 132507057873069) (lf 1107994369514323982) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 46731190509573) (lf 1008898681950724136) (lf 46731190509573) (lf 46731190509573)) (node (lf 12148170899) (lf 7527136358968959959068) (lf 12148170899) (lf 12148170899)) (node (lf 12617996332616565440534) (lf 10403102742) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 7852597305) (lf 134153572876356) (lf 7852597305) (lf 7852597305))) (node (node (lf 119309428007049) (lf 1008923970718318659) (lf 119309428007049) (lf 119309428007049)) (node (lf 499763) (lf 8855401012569777553438) (lf 499763) (lf 499763)) (node (lf 1728715) (lf 1044953871208480856) (lf 1728715) (lf 1728715)) (node (lf 3522845) (lf 8560181064089500958776) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 90117) (lf 3490079) (lf 1108013064030847032) (lf 90117)) (node (lf 972878684850667656) (lf 1080987063388209219) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1548467) (lf 7379472340983537303592) (lf 1548467) (lf 1548467)) (node (lf 6510321749) (lf 135255500742760) (lf 6510321749) (lf 6510321749))) (node (node (lf 22541666230281) (lf 3490133) (lf 22541666230281) (lf 22541666230281)) (node (lf 6912598055) (lf 8264952072126085890064) (lf 6912598055) (lf 6912598055)) (node (lf 14430052551) (lf 7379562416274619760686) (lf 14430052551) (lf 14430052551)) (node (lf 7315693605) (lf 7305793433487435923464) (lf 7315693605) (lf 7315693605))) (node (node (lf 6346382602072256233604) (lf 774708755769425936) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7315234829) (lf 8855247886883911794712) (lf 7315234829) (lf 7315234829)) (node (lf 14832738445) (lf 8855446079352376918102) (lf 14832738445) (lf 14832738445)) (node (lf 16175177933) (lf 7969669061156398088212) (lf 16175177933) (lf 16175177933))) (node (node (lf 99516071190675) (lf 878297596391964716) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339638464533) (lf 7527172387765978988572) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881943) (lf 972862741730230294) (lf 122610110881943) (lf 122610110881943)) (node (lf 206715971371064) (lf 129755660517446) (lf 206715971371064) (lf 206715971371064)))) (node (node (node (lf 1597579) (lf 3211569) (lf 8560262136579375169606) (lf 1597579)) (node (lf 103914386137229) (lf 6346382602065745772560) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559221) (lf 900812290088566824) (lf 12953559221) (lf 12953559221)) (node (lf 778327) (lf 8781289765007005958152) (lf 778327) (lf 778327))) (node (node (lf 92918464454789) (lf 3408225) (lf 92918464454789) (lf 92918464454789)) (node (lf 2751782921) (lf 1080943082922999824) (lf 2751782921) (lf 2751782921)) (node (lf 57729259970569) (lf 8855446057362144362542) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274567) (lf 1108013060809621512) (lf 7047274567) (lf 7047274567))) (node (node (lf 96216999387275) (lf 900803493190197272) (lf 96216999387275) (lf 96216999387275)) (node (lf 3154436111) (lf 1080947480969510936) (lf 3154436111) (lf 3154436111)) (node (lf 14966907023) (lf 140747891343368) (lf 14966907023) (lf 14966907023)) (node (lf 132507192058031) (lf 1107994369916977172) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5838675991) (lf 918829992434565166) (lf 5838675991) (lf 5838675991)) (node (lf 101716973625493) (lf 7084306415907579953182) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348821) (lf 747687708499165220) (lf 53332287348821) (lf 53332287348821)) (node (lf 25636487262) (lf 16510730350) (lf 25636487262) (lf 25636487262)))) (node (node (node (lf 11074084997) (lf 3522875) (lf 140753999134836) (lf 11074084997)) (node (lf 8191210140077751713934) (lf 711647911599128592) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 141300197744825) (lf 8264925065921484406828) (lf 141300197744825) (lf 141300197744825)) (node (lf 17248821471) (lf 91268592222216) (lf 17248821471) (lf 17248821471))) (node (node (lf 1006739467) (lf 3342701) (lf 1006739467) (lf 1006739467)) (node (lf 92919941079177) (lf 6641539518842936737816) (lf 92919941079177) (lf 92919941079177)) (node (lf 15638012101) (lf 8855401024664405458996) (lf 15638012101) (lf 15638012101)) (node (lf 7584161865) (lf 129751768203276) (lf 7584161865) (lf 7584161865))) (node (node (lf 1187857) (lf 900805692213452828) (lf 1187857) (lf 1187857)) (node (lf 4362461229) (lf 756690504942682140) (lf 4362461229) (lf 4362461229)) (node (lf 15101173905) (lf 135250333237260) (lf 15101173905) (lf 15101173905)) (node (lf 17248952559) (lf 107763145932836) (lf 17248952559) (lf 17248952559))) (node (node (lf 963853893275631750) (lf 918839882200670272) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 170428060712982) (lf 783713202218582046) (lf 170428060712982) (lf 170428060712982)) (node (lf 103971162662587912732344344) (lf 1062940781927301158) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3547567) (lf 9002902910864219226148) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764852231) (lf 3260743) (lf 4764852231) (lf 4764852231)) (node (lf 88255274414894044026257412) (lf 7527046280379342618640) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 46734412161093) (lf 8855337969871575646252) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 8781388844198808289288) (lf 1925351) (lf 1925351))) (node (node (lf 80999653353768227677749252) (lf 3416479) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3154468875) (lf 7379472332187444281368) (lf 3154468875) (lf 3154468875)) (node (lf 1679437) (lf 8855446067257749012544) (lf 1679437) (lf 1679437)) (node (lf 1925227) (lf 118756785979406) (lf 1925227) (lf 1925227))) (node (node (lf 14161207443) (lf 1008913529518686238) (lf 14161207443) (lf 14161207443)) (node (lf 7583834153) (lf 783712102706954268) (lf 7583834153) (lf 7583834153)) (node (lf 102762974726248130400632900) (lf 698140415546802196) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852564533) (lf 118759604551736) (lf 7852564533) (lf 7852564533))) (node (node (lf 10330573028832560988168) (lf 1080973874818842696) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362543145) (lf 900806792530427934) (lf 4362543145) (lf 4362543145)) (node (lf 778267) (lf 1071964473856475204) (lf 778267) (lf 778267)) (node (lf 3277077) (lf 8781541983078813581350) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 548875) (lf 3227941) (lf 140753998643256) (lf 548875)) (node (lf 253979) (lf 6198790635077291409424) (lf 253979) (lf 253979)) (node (lf 1564843) (lf 8855211866882985787432) (lf 1564843) (lf 1564843)) (node (lf 6241820701) (lf 135255903395950) (lf 6241820701) (lf 6241820701))) (node (node (lf 79791760533807327459983364) (lf 3424599) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127004935774343) (lf 864770298930003984) (lf 127004935774343) (lf 127004935774343)) (node (lf 15503909063) (lf 8855301942174068244526) (lf 15503909063) (lf 15503909063)) (node (lf 15906709733) (lf 1153029265873731592) (lf 15906709733) (lf 15906709733))) (node (node (lf 7527046286980775231620) (lf 878297594512916496) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130303739125925) (lf 7896071238244798824472) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854107422429315212) (lf 10402988040) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676909) (lf 101165002326036) (lf 15906676909) (lf 15906676909))) (node (node (lf 99516071190661) (lf 918828887084204067) (lf 99516071190661) (lf 99516071190661)) (node (lf 93089501971846011145191444) (lf 918820091528314908) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804116164807) (lf 11007123492) (lf 135804116164807) (lf 135804116164807)) (node (lf 17248985325) (lf 127557845188696) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 872488965) (lf 3391797) (lf 1108004268877217862) (lf 872488965)) (node (lf 990895282651873428) (lf 7379400270195359711248) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12685058221) (lf 918826688598081576) (lf 12685058221) (lf 12685058221)) (node (lf 1843423) (lf 81372987424776) (lf 1843423) (lf 1843423))) (node (node (lf 110512261111941) (lf 3514795) (lf 110512261111941) (lf 110512261111941)) (node (lf 57727112241161) (lf 6346382606463792283672) (lf 57727112241161) (lf 57727112241161)) (node (lf 12101532535098123517960) (lf 7896071253637961613364) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 6912794663) (lf 1108016359344553992) (lf 6912794663) (lf 6912794663))) (node (node (lf 9731956871) (lf 1008889885857701912) (lf 9731956871) (lf 9731956871)) (node (lf 61026049810471) (lf 6198817663272125448220) (lf 61026049810471) (lf 61026049810471)) (node (lf 1843405) (lf 10403020812) (lf 1843405) (lf 1843405)) (node (lf 1080995317913796782) (lf 101165136543766) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5838725143) (lf 1008913530592428078) (lf 5838725143) (lf 5838725143)) (node (lf 134702322458773) (lf 8855193846986918133790) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973401673) (lf 972867689868099620) (lf 5973401673) (lf 5973401673)) (node (lf 141303352131776) (lf 2097398) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 13221601413) (lf 3440961) (lf 13221601413) (lf 13221601413)) (node (lf 417827) (lf 6420223621556246741008) (lf 417827) (lf 417827)) (node (lf 140750441922748) (lf 810742496564248620) (lf 140750441922748) (lf 140750441922748)) (node (lf 1153045214564942040) (lf 118756383326216) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 11476787339) (lf 3309935) (lf 11476787339) (lf 11476787339)) (node (lf 128104447402121) (lf 711652309645639704) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595131529) (lf 7896107289032050409536) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404873) (lf 17181016076) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1140957193) (lf 1008892084880957468) (lf 1140957193) (lf 1140957193)) (node (lf 3154452497) (lf 6641602571436743295004) (lf 3154452497) (lf 3154452497)) (node (lf 16175079569) (lf 10403037198) (lf 16175079569) (lf 16175079569)) (node (lf 17248952553) (lf 134151425392676) (lf 17248952553) (lf 17248952553))) (node (node (lf 13745439023113) (lf 1008911880586788928) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825639449) (lf 7379508364282998194206) (lf 3825639449) (lf 3825639449)) (node (lf 123709622395033) (lf 882806692436803640) (lf 123709622395033) (lf 123709622395033)) (node (lf 3260681) (lf 1153049058962374692) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9597689991) (lf 3408201) (lf 9597689991) (lf 9597689991)) (node (lf 99517145063557) (lf 6641611572038928285712) (lf 99517145063557) (lf 99517145063557)) (node (lf 125907840311429) (lf 963864884029325356) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990891) (lf 7231871349203642138632) (lf 1990891) (lf 1990891))) (node (node (lf 95118293049483) (lf 3441023) (lf 95118293049483) (lf 95118293049483)) (node (lf 11611234443) (lf 8855211858086892765208) (lf 11611234443) (lf 11611234443)) (node (lf 12249052438445024641036) (lf 963880277192114248) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 15906726059) (lf 134149948997646) (lf 15906726059) (lf 15906726059))) (node (node (lf 29139004465171) (lf 783718705078321192) (lf 29139004465171) (lf 29139004465171)) (node (lf 11216124835161132335144) (lf 7084360458003596869660) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 102762974726246480931749908) (lf 828747553519894548) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 134706416615604) (lf 16510287928) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 119307280507029) (lf 1008918473160097859) (lf 119307280507029) (lf 119307280507029)) (node (lf 106115288703129) (lf 918821191039942686) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827037) (lf 972886381565771846) (lf 1827037) (lf 1827037)) (node (lf 3424537) (lf 1108013062822887462) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1204357) (lf 3162407) (lf 1153030369411907652) (lf 1204357)) (node (lf 1269907) (lf 7084234350616960499728) (lf 1269907) (lf 1269907)) (node (lf 1400987) (lf 8264925063722461151272) (lf 1400987) (lf 1400987)) (node (lf 15101304989) (lf 6789032397843495747592) (lf 15101304989) (lf 15101304989))) (node (node (lf 79791760605869320014209028) (lf 3359067) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1035920284480454790) (lf 900799095949033488) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 48933166964805) (lf 8855337970971087274030) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443613413) (lf 8781541966586139164680) (lf 16443613413) (lf 16443613413))) (node (node (lf 17043571204103) (lf 918813493921603600) (lf 17043571204103) (lf 17043571204103)) (node (lf 1062952877763674276) (lf 7896107267041817853976) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1827015) (lf 882790748243132424) (lf 1827015) (lf 1827015)) (node (lf 1957999) (lf 127553281785876) (lf 1957999) (lf 1957999))) (node (node (lf 810733705035423890) (lf 94563637682220) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 93091568025198314593222676) (lf 963856087936303132) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804116066455) (lf 13154607172) (lf 135804116066455) (lf 135804116066455)) (node (lf 140753864851644) (lf 16510550104) (lf 140753864851644) (lf 140753864851644)))) (node (node (node (lf 1409392645) (lf 3359031) (lf 1153051260267364422) (lf 1409392645)) (node (lf 10551960965571011592206) (lf 8855139796094808195088) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1548461) (lf 1080956277062533160) (lf 1548461) (lf 1548461)) (node (lf 1826975) (lf 8707529810309797806088) (lf 1826975) (lf 1826975))) (node (node (lf 110512261243017) (lf 3178857) (lf 110512261243017) (lf 110512261243017)) (node (lf 31338833158153) (lf 7379400274593406222360) (lf 31338833158153) (lf 31338833158153)) (node (lf 110514274869385) (lf 8265042163909842763828) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257831) (lf 82472767504396) (lf 15638257831) (lf 15638257831))) (node (node (lf 96217938911371) (lf 756694358065217564) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403384938639) (lf 7084261378811794538524) (lf 131403384938639) (lf 131403384938639)) (node (lf 1974473) (lf 828747552983023628) (lf 1974473) (lf 1974473)) (node (lf 7584211049) (lf 16510009366) (lf 7584211049) (lf 7584211049))) (node (node (lf 87421443301511) (lf 98961684193332) (lf 87421443301511) (lf 87421443301511)) (node (lf 9002839869819446395028) (lf 7379472335485979164702) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510288981) (lf 1098968479434702884) (lf 6510288981) (lf 6510288981)) (node (lf 3219847) (lf 1107976778804412452) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7231862348606289805445) (lf 3178821) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1466531) (lf 756683907872915472) (lf 1466531) (lf 1466531)) (node (lf 581699) (lf 7527136367765052981292) (lf 581699) (lf 581699)) (node (lf 843843) (lf 134149546344456) (lf 843843) (lf 843843))) (node (node (lf 15944059559941) (lf 3252619) (lf 15944059559941) (lf 15944059559941)) (node (lf 128105521160329) (lf 7084306412609045069848) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107668906121) (lf 7896125303430559924288) (lf 128107668906121) (lf 128107668906121)) (node (lf 128108474212521) (lf 1153052355886694412) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9731956873) (lf 864777994370547742) (lf 9731956873) (lf 9731956873)) (node (lf 7583686673) (lf 774704903452196892) (lf 7583686673) (lf 7583686673)) (node (lf 7718215763) (lf 882790748645785614) (lf 7718215763) (lf 7718215763)) (node (lf 16443662547) (lf 107763280150566) (lf 16443662547) (lf 16443662547))) (node (node (lf 48929945346057) (lf 918844280247222339) (lf 48929945346057) (lf 48929945346057)) (node (lf 532537) (lf 8855247890182446678046) (lf 532537) (lf 532537)) (node (lf 1008925627905540248) (lf 140749836845083) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3195149) (lf 7305793449980110340134) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10134610055) (lf 3375437) (lf 10134610055) (lf 10134610055)) (node (lf 6641602578041397330052) (lf 783705505637187600) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026930679425286276) (lf 8855401020266358947884) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990819) (lf 9002758780282980319240) (lf 1990819) (lf 1990819))) (node (node (lf 95117487743109) (lf 107214463729699) (lf 95117487743109) (lf 95117487743109)) (node (lf 15771984011) (lf 7527055291976643887128) (lf 15771984011) (lf 15771984011)) (node (lf 12249124504285601103884) (lf 8855446071655795523656) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 13429734148749317144620) (lf 1153012773601722382) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 46731190542357) (lf 918841537642201128) (lf 46731190542357) (lf 46731190542357)) (node (lf 434227) (lf 8264952078723155656732) (lf 434227) (lf 434227)) (node (lf 12617996333166656897094) (lf 1044920335634071572) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 135805928259798) (lf 127556503011396) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 101715094446217) (lf 123151745450051) (lf 101715094446217) (lf 101715094446217)) (node (lf 105565532881048) (lf 1008893184392724510) (lf 105565532881048) (lf 105565532881048)) (node (lf 1827027) (lf 1098987171132375110) (lf 1827027) (lf 1827027)) (node (lf 3440925) (lf 8560172056890246201400) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204359) (lf 3326247) (lf 1153049061109858372) (lf 1204359)) (node (lf 10478164980977407000588) (lf 8264825971336519286800) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362575901) (lf 8855247895680004816936) (lf 4362575901) (lf 4362575901)) (node (lf 1826911) (lf 6051171642093026263048) (lf 1826911) (lf 1826911))) (node (node (lf 92919001325703) (lf 3490139) (lf 92919001325703) (lf 92919001325703)) (node (lf 31338833174565) (lf 918813494458548240) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933166964745) (lf 963865983540953134) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443547813) (lf 8560262102494514708488) (lf 16443547813) (lf 16443547813))) (node (node (lf 81604190059559036492267526) (lf 1008913528579162128) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1062952877763625100) (lf 8265060162915189489688) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1958031) (lf 1062934733338279944) (lf 1958031) (lf 1958031)) (node (lf 13503521126143666995246) (lf 17181081620) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1237015) (lf 1080958479508570156) (lf 1237015) (lf 1237015)) (node (lf 99517816152213) (lf 8855401011470265925660) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076770979996205891734) (lf 15838961772) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 25636487262) (lf 16510681192) (lf 25636487262) (lf 25636487262)))) (node (node (node (lf 4630683653) (lf 3359035) (lf 1153051261475323992) (lf 4630683653)) (node (lf 855771350710796430) (lf 6641539514444890226704) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819226783) (lf 7084333445201925619756) (lf 12819226783) (lf 12819226783)) (node (lf 193520556818524) (lf 6124994647185017716744) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 7379454317793297612932) (lf 3178861) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7046897705) (lf 8264843990133075312664) (lf 7046897705) (lf 7046897705)) (node (lf 128107668906183) (lf 8855355988668131672116) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577781959) (lf 107761535320076) (lf 16577781959) (lf 16577781959))) (node (node (lf 10671480967) (lf 783715955829489692) (lf 10671480967) (lf 10671480967)) (node (lf 1071961176664260750) (lf 8264852999531353325596) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1974417) (lf 1044920335097200652) (lf 1974417) (lf 1974417)) (node (lf 141303419363565) (lf 1153030366324899862) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 118208171532423) (lf 1080962874132160564) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825524759) (lf 8855211861385427648542) (lf 3825524759) (lf 3825524759)) (node (lf 6510288969) (lf 882796796832153638) (lf 6510288969) (lf 6510288969)) (node (lf 3350935) (lf 1153029267752779812) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 3342661) (lf 2617319431) (lf 2617319431)) (node (lf 88253503491431971867082756) (lf 6420241635954756255760) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630403) (lf 8855301941074556616748) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 6789140484234552836104) (lf 1925349) (lf 1925349))) (node (node (lf 24740957888517) (lf 3506553) (lf 24740957888517) (lf 24740957888517)) (node (lf 1044936279962468488) (lf 8855193843688383250456) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15772262603) (lf 1008911876090396736) (lf 15772262603) (lf 15772262603)) (node (lf 8855486620552901755048) (lf 91268994875406) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10134659219) (lf 86867056287774) (lf 10134659219) (lf 10134659219)) (node (lf 4362444817) (lf 6641611578635998052380) (lf 4362444817) (lf 4362444817)) (node (lf 64327403610181) (lf 1062934733740933134) (lf 64327403610181) (lf 64327403610181)) (node (lf 16309182643) (lf 16510140454) (lf 16309182643) (lf 16309182643))) (node (node (lf 48932092846101) (lf 963880277192015939) (lf 48932092846101) (lf 48932092846101)) (node (lf 35737953542169) (lf 7896071241543333707806) (lf 35737953542169) (lf 35737953542169)) (node (lf 761931) (lf 972885277557686299) (lf 761931) (lf 761931)) (node (lf 3211535) (lf 1107993271613292582) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13355901063) (lf 3375445) (lf 13355901063) (lf 13355901063)) (node (lf 8412526040113556504708) (lf 7084360451406527102992) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027664485213765386246) (lf 7527082325669036064814) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7852597349) (lf 7305739390291907379208) (lf 7852597349) (lf 7852597349))) (node (node (lf 95118293049477) (lf 878287698908119056) (lf 95118293049477) (lf 95118293049477)) (node (lf 7315234859) (lf 7084360455804573614104) (lf 7315234859) (lf 7315234859)) (node (lf 112713566560397) (lf 8855401037858544992332) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726061) (lf 1153040261392826382) (lf 15906726061) (lf 15906726061))) (node (node (lf 46732801187861) (lf 1008913530189774888) (lf 46732801187861) (lf 46732801187861)) (node (lf 16308936883) (lf 864776895999770652) (lf 16308936883) (lf 16308936883)) (node (lf 119311441748167) (lf 738675561106538518) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852466233) (lf 16510386244) (lf 7852466233) (lf 7852466233))) (node (node (lf 828746454143238280) (lf 1008923977362178134) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 499739) (lf 8855446048566051340318) (lf 499739) (lf 499739)) (node (lf 1728667) (lf 1071975468972752984) (lf 1728667) (lf 1728667)) (node (lf 3359007) (lf 1153030368606601272) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 548869) (lf 3522847) (lf 1153051259327840312) (lf 548869)) (node (lf 972878684850651272) (lf 1080987068958376032) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1548459) (lf 7527046293573482151976) (lf 1548459) (lf 1548459)) (node (lf 6510321741) (lf 1071986464089030764) (lf 6510321741) (lf 6510321741))) (node (node (lf 40133852274697) (lf 3539285) (lf 40133852274697) (lf 40133852274697)) (node (lf 88859811084653856798556166) (lf 8855247882485865283600) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512007) (lf 864786791604420654) (lf 13490512007) (lf 13490512007)) (node (lf 7852564549) (lf 7969876220142187741192) (lf 7852564549) (lf 7852564549))) (node (node (lf 7526974222789667537028) (lf 774698305241579536) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 59926403915789) (lf 7379562404179991855128) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906480269) (lf 698134917183275016) (lf 15906480269) (lf 15906480269)) (node (lf 16175177901) (lf 8559964871516177481748) (lf 16175177901) (lf 16175177901))) (node (node (lf 99516339626131) (lf 810742494416699427) (lf 99516339626131) (lf 99516339626131)) (node (lf 64325255864357) (lf 900805693018800156) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804250415303) (lf 1044920335768289302) (lf 135804250415303) (lf 135804250415303)) (node (lf 1693417238545760312) (lf 134153707094086) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 1597587) (lf 3244337) (lf 8707836089169320017990) (lf 1597587)) (node (lf 121506572181645) (lf 6420169578360718196752) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953559213) (lf 7896107275837910876200) (lf 12953559213) (lf 12953559213)) (node (lf 6376054815) (lf 9002650693891923230728) (lf 6376054815) (lf 6376054815))) (node (node (lf 110510650499205) (lf 3440993) (lf 110510650499205) (lf 110510650499205)) (node (lf 7046766631) (lf 8265105194513416765456) (lf 7046766631) (lf 7046766631)) (node (lf 57730333745161) (lf 7379562419573154644020) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047274535) (lf 1153049057083326472) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731956875) (lf 900827138058944536) (lf 9731956875) (lf 9731956875)) (node (lf 7449468967) (lf 8265105198911463276568) (lf 7449468967) (lf 7449468967)) (node (lf 16040648847) (lf 698136016963354636) (lf 16040648847) (lf 16040648847)) (node (lf 16175194287) (lf 1153030366190682132) (lf 16175194287) (lf 16175194287))) (node (node (lf 2080563219) (lf 918829986596020270) (lf 2080563219) (lf 2080563219)) (node (lf 134702591025317) (lf 7379454321087469649950) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106603593) (lf 828752501791981604) (lf 48934106603593) (lf 48934106603593)) (node (lf 17248952545) (lf 17181818990) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13221568645) (lf 3350935) (lf 13221568645) (lf 13221568645)) (node (lf 303139) (lf 8264852992934283558928) (lf 303139) (lf 303139)) (node (lf 106115624304824) (lf 8855220876281263800364) (lf 106115624304824) (lf 106115624304824)) (node (lf 15101305049) (lf 101164197019656) (lf 15101305049) (lf 15101305049))) (node (node (lf 9597722763) (lf 3162479) (lf 9597722763) (lf 9597722763)) (node (lf 128104447402149) (lf 7084261376612771282968) (lf 128104447402149) (lf 128104447402149)) (node (lf 13490495625) (lf 8855446060660679245876) (lf 13490495625) (lf 13490495625)) (node (lf 7584161833) (lf 130851279847436) (lf 7584161833) (lf 7584161833))) (node (node (lf 9346855575561) (lf 918820090991370268) (lf 9346855575561) (lf 9346855575561)) (node (lf 3154485265) (lf 8264898035527627112476) (lf 3154485265) (lf 3154485265)) (node (lf 16174915729) (lf 140747891376140) (lf 16174915729) (lf 16174915729)) (node (lf 141303419347177) (lf 118758262374436) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 963857191877664902) (lf 105558753935395) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1515577) (lf 8264925058224903012382) (lf 1515577) (lf 1515577)) (node (lf 123709622509769) (lf 1071947981182058534) (lf 123709622509769) (lf 123709622509769)) (node (lf 3178761) (lf 1153030367264423972) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617434119) (lf 3293511) (lf 2617434119) (lf 2617434119)) (node (lf 99517413531813) (lf 774698306382430224) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681079912863791333380) (lf 918828887621337132) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990887) (lf 9002749773083725561864) (lf 1990887) (lf 1990887))) (node (node (lf 81000834017446539126980612) (lf 3359103) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7181033515) (lf 7527046284777389129752) (lf 7181033515) (lf 7181033515)) (node (lf 59928551661581) (lf 918844280784126024) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 127552879132686) (lf 7449976939) (lf 7449976939))) (node (node (lf 7748434236364146507923) (lf 1080950779504255006) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7583637521) (lf 7895990175650529263644) (lf 7583637521) (lf 7583637521)) (node (lf 102762089264516544363790356) (lf 10403086356) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852433461) (lf 127555697705016) (lf 7852433461) (lf 7852433461))) (node (node (lf 10330573028832560971784) (lf 112155823800387) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362543129) (lf 7896107270340352737310) (lf 4362543129) (lf 4362543129)) (node (lf 680011) (lf 1098986071620747332) (lf 680011) (lf 680011)) (node (lf 3162391) (lf 1153030367398641702) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260709) (lf 7969885260326791331908) (lf 77978150488493595035746308)) (node (lf 221195) (lf 6346364587667236257808) (lf 221195) (lf 221195)) (node (lf 1564827) (lf 7084333443002902364200) (lf 1564827) (lf 1564827)) (node (lf 6241755165) (lf 140753461534830) (lf 6241755165) (lf 6241755165))) (node (node (lf 79791760605864921497911300) (lf 3490135) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 783718705347707014) (lf 8265006115321614434320) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14430036103) (lf 7527172397661583638574) (lf 14430036103) (lf 14430036103)) (node (lf 16443580645) (lf 7969885227341442498568) (lf 16443580645) (lf 16443580645))) (node (node (lf 7527046286980976582788) (lf 900809545336029200) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 130303739125901) (lf 8265006119719660945432) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663175) (lf 738675560167014408) (lf 1663175) (lf 1663175)) (node (lf 130307497500845) (lf 107762072190996) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 99516339626117) (lf 918828892922937388) (lf 99516339626117) (lf 99516339626117)) (node (lf 93091568025198314593337380) (lf 7896125283639350624284) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 118211661586583) (lf 11141341222) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248985309) (lf 129756868477016) (lf 17248985309) (lf 17248985309)))) (node (node (node (lf 1409359877) (lf 3424565) (lf 1153040265150922822) (lf 1409359877)) (node (lf 990895282651873420) (lf 7526974222785304559632) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12685058205) (lf 8265060171711282511912) (lf 12685058205) (lf 12685058205)) (node (lf 15101321375) (lf 6051198663690790535176) (lf 15101321375) (lf 15101321375))) (node (node (lf 92919001391241) (lf 3539297) (lf 92919001391241) (lf 92919001391241)) (node (lf 3825541157) (lf 6420169582758764707864) (lf 3825541157) (lf 3825541157)) (node (lf 13490512069) (lf 8265006135112823734324) (lf 13490512069) (lf 13490512069)) (node (lf 16040927463) (lf 140753998249992) (lf 16040927463) (lf 16040927463))) (node (node (lf 96217938927759) (lf 1008913529116033048) (lf 96217938927759) (lf 96217938927759)) (node (lf 61026049777679) (lf 6346391615862070296604) (lf 61026049777679) (lf 61026049777679)) (node (lf 1974477) (lf 738667307118845964) (lf 1974477) (lf 1974477)) (node (lf 1974385) (lf 108861718052886) (lf 1974385) (lf 1974385))) (node (node (lf 84023517438318590189256710) (lf 1080971124630487086) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 6936804533563976614036) (lf 6420241643651337650206) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106505241) (lf 1044925283906158628) (lf 48934106505241) (lf 48934106505241)) (node (lf 3162371) (lf 6789149506826970382372) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074183301) (lf 3506497) (lf 11074183301) (lf 11074183301)) (node (lf 1351843) (lf 7084306408210998558736) (lf 1351843) (lf 1351843)) (node (lf 140750441922744) (lf 8264952087519248678956) (lf 140750441922744) (lf 140750441922744)) (node (lf 843877) (lf 127552476479496) (lf 843877) (lf 843877))) (node (node (lf 7453250302387237781643) (lf 3342703) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716168319113) (lf 8264852997332330070040) (lf 101716168319113) (lf 101716168319113)) (node (lf 15638143177) (lf 8265042170506912530496) (lf 15638143177) (lf 15638143177)) (node (lf 132506789404841) (lf 6789140486433576091660) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1224988445433233416) (lf 1008913529384468508) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 7583686697) (lf 7084324429206577840156) (lf 7583686697) (lf 7583686697)) (node (lf 1080987069563076752) (lf 738675560569667598) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 1153054011731837160) (lf 16510124068) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 31337759301653) (lf 1008911876090257472) (lf 31337759301653) (lf 31337759301653)) (node (lf 466997) (lf 7527082316872943042590) (lf 466997) (lf 466997)) (node (lf 123159866687688) (lf 891813891691561016) (lf 123159866687688) (lf 123159866687688)) (node (lf 3293449) (lf 8560118003799113007142) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10134560903) (lf 3424585) (lf 10134560903) (lf 10134560903)) (node (lf 125906229469349) (lf 7084333429808762830864) (lf 125906229469349) (lf 125906229469349)) (node (lf 1026932878649893058) (lf 1008900880974118956) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1925315) (lf 7305658325498614562824) (lf 1925315) (lf 1925315))) (node (node (lf 112710479093899) (lf 3473791) (lf 112710479093899) (lf 112710479093899)) (node (lf 15772000427) (lf 6641611576436974796824) (lf 15772000427) (lf 15772000427)) (node (lf 12249124496039062568972) (lf 1008916274136907848) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1071986469458493610) (lf 16509943822) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 46731190509587) (lf 878307491728326696) (lf 46731190509587) (lf 46731190509587)) (node (lf 11216124825265393434640) (lf 7379508363183486566428) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 102762974726248130400518164) (lf 882790749048438804) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 135805928259798) (lf 17181376568) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 101715094462601) (lf 1008918479804039244) (lf 101715094462601) (lf 101715094462601)) (node (lf 101716973658265) (lf 8265060166213724373022) (lf 101716973658265) (lf 101716973658265)) (node (lf 1810643) (lf 1044943975603830854) (lf 1810643) (lf 1810643)) (node (lf 3490073) (lf 1153049059096592422) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1335429) (lf 3211559) (lf 8560262135479863541828) (lf 1335429)) (node (lf 1269899) (lf 7379382255796850196496) (lf 1269899) (lf 1269899)) (node (lf 855787295240175770) (lf 8855220874082240544808) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1810637) (lf 8707493781512778776584) (lf 1810637) (lf 1810637))) (node (node (lf 84122371432583) (lf 3391835) (lf 84122371432583) (lf 84122371432583)) (node (lf 1035923583015338118) (lf 7896107262643771342864) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259987013) (lf 918829987132964910) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676933) (lf 9002902895471056437256) (lf 15906676933) (lf 15906676933))) (node (node (lf 25840603766799) (lf 79170474893328) (lf 25840603766799) (lf 25840603766799)) (node (lf 1062944631225090188) (lf 8265042148516679974936) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1958087) (lf 891797947497889800) (lf 1958087) (lf 1958087)) (node (lf 7584210991) (lf 130851816718356) (lf 7584210991) (lf 7584210991))) (node (node (lf 810731505810817156) (lf 1008900880973791267) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716973740197) (lf 1008892084881096732) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061571270) (lf 13288824902) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140753864720572) (lf 17181638744) (lf 140753864720572) (lf 140753864720572)))) (node (node (node (lf 2483134469) (lf 3408183) (lf 1153052359779008582) (lf 2483134469)) (node (lf 1288081172555055126) (lf 6198817656675055681552) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 1548445) (lf 8265105207707556298792) (lf 1548445) (lf 1548445)) (node (lf 1843297) (lf 8781316786604770230280) (lf 1843297) (lf 1843297))) (node (node (lf 6198790635083801870468) (lf 3211625) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57728185999397) (lf 7526974227183351070744) (lf 57728185999397) (lf 57728185999397)) (node (lf 14564270279) (lf 8855337974269622157364) (lf 14564270279) (lf 14564270279)) (node (lf 16577847527) (lf 90169349013516) (lf 16577847527) (lf 16577847527))) (node (node (lf 10671480971) (lf 878294296783290396) (lf 10671480971) (lf 10671480971)) (node (lf 855780147877691534) (lf 7379409283991684235292) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1646737) (lf 882790748511567884) (lf 1646737) (lf 1646737)) (node (lf 7584194665) (lf 17181098006) (lf 7584194665) (lf 7584194665))) (node (node (lf 118208171548823) (lf 1008905283517022260) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002857884217955877012) (lf 7527046288075924013086) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287332377) (lf 135250937339940) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227907) (lf 1153012775078117412) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1105927) (lf 3195205) (lf 1105927) (lf 1105927)) (node (lf 1351717) (lf 7895963147455695224848) (lf 1351717) (lf 1351717)) (node (lf 614467) (lf 864785692092792876) (lf 614467) (lf 614467)) (node (lf 843811) (lf 16509894664) (lf 843811) (lf 843811))) (node (node (lf 24740957921293) (lf 3408249) (lf 24740957921293) (lf 24740957921293)) (node (lf 828755251310133384) (lf 7379454317788934766616) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8560262138234951729288) (lf 8265060184905422045248) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789159081) (lf 81373390077966) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9731940489) (lf 900806791724818462) (lf 9731940489) (lf 9731940489)) (node (lf 4362444841) (lf 7895981168451274506268) (lf 4362444841) (lf 4362444841)) (node (lf 16309215443) (lf 891797947900542990) (lf 16309215443) (lf 16309215443)) (node (lf 16443662515) (lf 118758396592166) (lf 16443662515) (lf 16443662515))) (node (node (lf 48932092846103) (lf 109962102210632) (lf 48932092846103) (lf 48932092846103)) (node (lf 3825541145) (lf 7379562407478526738462) (lf 3825541145) (lf 3825541145)) (node (lf 123159866572952) (lf 140749837656120) (lf 123159866572952) (lf 123159866572952)) (node (lf 3244301) (lf 7969876236634862157862) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208351879) (lf 3391821) (lf 11208351879) (lf 11208351879)) (node (lf 8412526040113757855906) (lf 7895990169053459496976) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1026932878448541828) (lf 8855446056262632734764) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8929278100447367282850) (lf 1107976776925364232) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95118293082253) (lf 684626312694005776) (lf 95118293082253) (lf 95118293082253)) (node (lf 8633859947400709554314) (lf 783709903683698712) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13758980293) (lf 1008918473160163404) (lf 13758980293) (lf 13758980293)) (node (lf 110016382146554406048989228) (lf 1153022669206519822) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 46732801155093) (lf 107213658685480) (lf 46732801155093) (lf 46732801155093)) (node (lf 417811) (lf 8855247889082935050268) (lf 417811) (lf 417811)) (node (lf 103366625961301253300994070) (lf 1062934734143586324) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577773782) (lf 129755526299716) (lf 16577773782) (lf 16577773782))) (node (node (lf 119307280490633) (lf 123158389325908) (lf 119307280490633) (lf 119307280490633)) (node (lf 101716906541208) (lf 1080950779504394270) (lf 101716906541208) (lf 101716906541208)) (node (lf 1827019) (lf 135253219041350) (lf 1827019) (lf 1827019)) (node (lf 3473693) (lf 1107993272821252152) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1335431) (lf 3162411) (lf 1153051260133146692) (lf 1335431)) (node (lf 10478164998020038606868) (lf 8855121781696298680336) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4094074925) (lf 7379562412976084877352) (lf 4094074925) (lf 4094074925)) (node (lf 6510338135) (lf 6124958618387998687240) (lf 6510338135) (lf 6510338135))) (node (node (lf 110511187370119) (lf 3539291) (lf 110511187370119) (lf 110511187370119)) (node (lf 22542605918217) (lf 8265060158517142978576) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259986953) (lf 1008901980485746734) (lf 57729259986953) (lf 57729259986953)) (node (lf 15369543845) (lf 8707836055084459556872) (lf 15369543845) (lf 15369543845))) (node (node (lf 9961448974183116652550) (lf 1080943082922860560) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1433647) (lf 8855355973274968883224) (lf 1433647) (lf 1433647)) (node (lf 16040681671) (lf 1071941932593037320) (lf 16040681671) (lf 16040681671)) (node (lf 16175194347) (lf 9002758786880050085908) (lf 16175194347) (lf 16175194347))) (node (node (lf 1677910035) (lf 1080958476085649452) (lf 1677910035) (lf 1677910035)) (node (lf 134702322573477) (lf 8855446047466539712540) (lf 134702322573477) (lf 134702322573477)) (node (lf 9076798002144061472918) (lf 15973179502) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3129454) (lf 17181769832) (lf 3129454) (lf 3129454)))) (node (node (node (lf 4630814725) (lf 3391803) (lf 1153052360986968152) (lf 4630814725)) (node (lf 999886538786652302) (lf 7084261372214724771856) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 105565935485086) (lf 7379481350381815316524) (lf 105565935485086) (lf 105565935485086)) (node (lf 193520556818520) (lf 7305586267904576503816) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 7379454317793767399558) (lf 3195245) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 7046766601) (lf 8855139800492854706200) (lf 7046766601) (lf 7046766601)) (node (lf 119310502125705) (lf 1008905279020630068) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781927) (lf 108861046964236) (lf 16577781927) (lf 16577781927))) (node (node (lf 11745222791) (lf 783712101566103580) (lf 11745222791) (lf 11745222791)) (node (lf 1071961176664227982) (lf 8855148809891132719132) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16174915785) (lf 1062934733606715404) (lf 16174915785) (lf 16174915785)) (node (lf 16175194349) (lf 1153040261929697302) (lf 16175194349) (lf 16175194349))) (node (node (lf 711652314142883974) (lf 900825483422728227) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1396146674166186006) (lf 7084333437505344225310) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 53332287234073) (lf 891803996086911014) (lf 53332287234073) (lf 53332287234073)) (node (lf 3449251) (lf 7969885242734605287460) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4764803079) (lf 3162439) (lf 4764803079) (lf 4764803079)) (node (lf 88255274414894044227608610) (lf 6641602564839673528336) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1663171) (lf 7527172396562072010796) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 7305649318299359805448) (lf 1990885) (lf 1990885))) (node (node (lf 42333143932933) (lf 3539321) (lf 42333143932933) (lf 42333143932933)) (node (lf 1044936279962452104) (lf 6420241640352802766872) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 13758980235) (lf 1080969471202066496) (lf 13758980235) (lf 13758980235)) (node (lf 1049465172316979368) (lf 101164599672846) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12013707411) (lf 963857187447791646) (lf 12013707411) (lf 12013707411)) (node (lf 7583834157) (lf 7084333436405832597532) (lf 7583834157) (lf 7583834157)) (node (lf 48933972254741) (lf 1071941932995690510) (lf 48933972254741) (lf 48933972254741)) (node (lf 1108019665060905138) (lf 17181229094) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 48932092846089) (lf 1008916274136809539) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362543157) (lf 8265006123018195828766) (lf 4362543157) (lf 4362543157)) (node (lf 761883) (lf 972885282054144068) (lf 761883) (lf 761883)) (node (lf 3244303) (lf 1153029267886997542) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13356032135) (lf 3391829) (lf 13356032135) (lf 13356032135)) (node (lf 1368103) (lf 7379508356586416799760) (lf 1368103) (lf 1368103)) (node (lf 12027736542807803314182) (lf 810743596075876398) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047258181) (lf 7969822176946659196936) (lf 7047258181) (lf 7047258181))) (node (node (lf 112710479093893) (lf 711647910458277904) (lf 112710479093893) (lf 112710479093893)) (node (lf 24741897609229) (lf 7379508360984463310872) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832738501) (lf 8855446073854818779212) (lf 14832738501) (lf 14832738501)) (node (lf 130307900154029) (lf 140753998299150) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 83417800140907063963435012) (lf 1080971124227833896) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16308920467) (lf 7896071240443822080028) (lf 16308920467) (lf 16308920467)) (node (lf 135804250415315) (lf 747682760361295894) (lf 135804250415315) (lf 135804250415315)) (node (lf 7047159865) (lf 17181474884) (lf 7047159865) (lf 7047159865))) (node (node (lf 972861642219094152) (lf 1080981565829988419) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 417835) (lf 6420241649148895789096) (lf 417835) (lf 417835)) (node (lf 1663131) (lf 1062977065811017832) (lf 1663131) (lf 1663131)) (node (lf 3408159) (lf 8560262128882793775160) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 90119) (lf 3178789) (lf 1108016362565779512) (lf 90119)) (node (lf 1269787) (lf 5756068777307456864272) (lf 1269787) (lf 1269787)) (node (lf 1548443) (lf 774711500521963560) (lf 1548443) (lf 1548443)) (node (lf 6510321693) (lf 1099008061853302892) (lf 6510321693) (lf 6510321693))) (node (node (lf 40134926016521) (lf 3359063) (lf 40134926016521) (lf 40134926016521)) (node (lf 96218610196615) (lf 7379562399781945344016) (lf 96218610196615) (lf 96218610196615)) (node (lf 127008023060679) (lf 7896071250339426730030) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852564517) (lf 8560172030501967134728) (lf 7852564517) (lf 7852564517))) (node (node (lf 7527046280383705464964) (lf 878296495001272336) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90673421238057828838834188) (lf 7527136356769936703512) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121509793800333) (lf 698136016694919176) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057627309) (lf 90169885884436) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 86321931657349) (lf 810742495423397932) (lf 86321931657349) (lf 86321931657349)) (node (lf 64325255864341) (lf 8265042150715703230492) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441649815) (lf 1071941933532561430) (lf 119311441649815) (lf 119311441649815)) (node (lf 206715166064696) (lf 16510402630) (lf 206715166064696) (lf 206715166064696)))) (node (node (node (lf 7158066364012550996100) (lf 3309873) (lf 8781623065464292442182) (lf 7158066364012550996100)) (node (lf 846763051944411276) (lf 6641530507245635469328) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559197) (lf 8265042157312772997160) (lf 12953559197) (lf 12953559197)) (node (lf 778271) (lf 1107963582785634312) (lf 778271) (lf 778271))) (node (node (lf 92919001325701) (lf 3473761) (lf 92919001325701) (lf 92919001325701)) (node (lf 31338833174537) (lf 8855446040869469945872) (lf 31338833174537) (lf 31338833174537)) (node (lf 12101532535098123534404) (lf 7527136372163099492404) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7449927751) (lf 9003074032256896827400) (lf 7449927751) (lf 7449927751))) (node (node (lf 87420906365063) (lf 918817891968114712) (lf 87420906365063) (lf 87420906365063)) (node (lf 7449468943) (lf 8855401009271242670104) (lf 7449468943) (lf 7449468943)) (node (lf 1071978770662473870) (lf 698139315498287116) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16040943791) (lf 1108004265521774612) (lf 16040943791) (lf 16040943791))) (node (node (lf 47830836371475) (lf 918841538044854318) (lf 47830836371475) (lf 47830836371475)) (node (lf 134702591025301) (lf 756691604454309918) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973401685) (lf 882795697320525860) (lf 5973401685) (lf 5973401685)) (node (lf 17248952513) (lf 16510779508) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 10000375941) (lf 3375425) (lf 10000375941) (lf 10000375941)) (node (lf 319523) (lf 8855148803294062952464) (lf 319523) (lf 319523)) (node (lf 1153027620231151800) (lf 7084360466799689891884) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 17248821469) (lf 107761266884616) (lf 17248821469) (lf 17248821469))) (node (node (lf 11476770955) (lf 3244399) (lf 11476770955) (lf 11476770955)) (node (lf 101716168335497) (lf 7379409281792660979736) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107668906181) (lf 7527172407557188288576) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047028777) (lf 134149814779916) (lf 7047028777) (lf 7047028777))) (node (node (lf 1140973581) (lf 85767544659996) (lf 1140973581) (lf 1140973581)) (node (lf 7583686701) (lf 8855193845887406506012) (lf 7583686701) (lf 7583686701)) (node (lf 15101141137) (lf 698139315632504846) (lf 15101141137) (lf 15101141137)) (node (lf 16175177961) (lf 127554355527716) (lf 16175177961) (lf 16175177961))) (node (node (lf 963857191810515078) (lf 105558753960000) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362543157) (lf 8855220868584682405918) (lf 4362543157) (lf 4362543157)) (node (lf 123709622509721) (lf 1098969578946330662) (lf 123709622509721) (lf 123709622509721)) (node (lf 3211529) (lf 1153040262869221412) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764917767) (lf 3342663) (lf 4764917767) (lf 4764917767)) (node (lf 95119098552453) (lf 8264916043329066860560) (lf 95119098552453) (lf 95119098552453)) (node (lf 97926681115941660810297348) (lf 8265060173910305767468) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892547) (lf 1153011673687425032) (lf 1892547) (lf 1892547))) (node (node (lf 86321394720907) (lf 3383707) (lf 86321394720907) (lf 86321394720907)) (node (lf 90068884478223274941366282) (lf 774702704428941336) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59929625468941) (lf 8265060189303468556360) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040960235) (lf 129751902421006) (lf 16040960235) (lf 16040960235))) (node (node (lf 1220629) (lf 774711505823563816) (lf 1220629) (lf 1220629)) (node (lf 7583834129) (lf 8264925057125391384604) (lf 7583834129) (lf 7583834129)) (node (lf 102762974726248130400632852) (lf 738675560972320788) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662517) (lf 130854232637496) (lf 16443662517) (lf 16443662517))) (node (node (lf 84122774184073) (lf 112163272949836) (lf 84122774184073) (lf 84122774184073)) (node (lf 3825541145) (lf 8265042151815214858270) (lf 3825541145) (lf 3825541145)) (node (lf 679963) (lf 135253084823620) (lf 679963) (lf 679963)) (node (lf 3277079) (lf 8560262118987189125158) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1106053) (lf 3309861) (lf 8560181070686570725444) (lf 1106053)) (node (lf 1286299) (lf 6420151563962208682000) (lf 1286299) (lf 1286299)) (node (lf 1466539) (lf 7379481348182792060968) (lf 1466539) (lf 1466539)) (node (lf 15101305037) (lf 17181884571) (lf 15101305037) (lf 15101305037))) (node (node (lf 79791760605869319544422404) (lf 3178841) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1035923583082487970) (lf 8855301925681393827856) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 8486466154191170060422) (lf 900815588623450158) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241477) (lf 8560181037701221892104) (lf 15638241477) (lf 15638241477))) (node (node (lf 1171471) (lf 900799095143686160) (lf 1171471) (lf 1171471)) (node (lf 130303739076749) (lf 8855301930079440338968) (lf 130303739076749) (lf 130303739076749)) (node (lf 1958091) (lf 747682759421771784) (lf 1958091) (lf 1958091)) (node (lf 15906480301) (lf 108861583835156) (lf 15906480301) (lf 15906480301))) (node (node (lf 6641530511650192507012) (lf 918841537910636588) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93091568025198314593337364) (lf 8265060165114212745244) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804116164759) (lf 12349300792) (lf 135804116164759) (lf 135804116164759)) (node (lf 17248919773) (lf 130856380121176) (lf 17248919773) (lf 17248919773)))) (node (node (node (lf 2483101701) (lf 3506485) (lf 1153049061244076102) (lf 2483101701)) (node (lf 8117414155484147122316) (lf 702640712344371216) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548469) (lf 8855355982071061905448) (lf 1548469) (lf 1548469)) (node (lf 1827031) (lf 6124985639985762959368) (lf 1827031) (lf 1827031))) (node (node (lf 110511187435657) (lf 3162467) (lf 110511187435657) (lf 110511187435657)) (node (lf 2751766537) (lf 6641530511643681980440) (lf 2751766537) (lf 2751766537)) (node (lf 119310502125765) (lf 8855301945472603127860) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577798375) (lf 78074720927756) (lf 16577798375) (lf 16577798375))) (node (node (lf 10671497359) (lf 1080947480969371672) (lf 10671497359) (lf 10671497359)) (node (lf 96218744414351) (lf 6420178592157042720796) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679505) (lf 738675560435449868) (lf 1679505) (lf 1679505)) (node (lf 62129856946281) (lf 118757322850326) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 87421443301523) (lf 900818886352986164) (lf 87421443301523) (lf 87421443301523)) (node (lf 9002857885867424759972) (lf 6641602572536254922782) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973401625) (lf 1062939682415673380) (lf 5973401625) (lf 5973401625)) (node (lf 3187075) (lf 7305658340891777351716) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221666949) (lf 3522881) (lf 13221666949) (lf 13221666949)) (node (lf 1368227) (lf 7379454313390888255504) (lf 1368227) (lf 1368227)) (node (lf 140750441906360) (lf 8855247897879028072492) (lf 140750441906360) (lf 140750441906360)) (node (lf 876645) (lf 129751499767816) (lf 876645) (lf 876645))) (node (node (lf 1155085) (lf 3457393) (lf 1155085) (lf 1155085)) (node (lf 128105521160357) (lf 8855148807692109463576) (lf 128105521160357) (lf 128105521160357)) (node (lf 14564270217) (lf 8855337980866691924032) (lf 14564270217) (lf 14564270217)) (node (lf 128108608430249) (lf 8707691942095406694412) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 79724190736521) (lf 1080949679992627228) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362461201) (lf 7379472334386467536924) (lf 4362461201) (lf 4362461201)) (node (lf 1728595) (lf 747682759824424974) (lf 1728595) (lf 1728595)) (node (lf 1990771) (lf 17181212708) (lf 1990771) (lf 1990771))) (node (node (lf 48929945346069) (lf 1008913531800387648) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362543145) (lf 810734799982854174) (lf 4362543145) (lf 4362543145)) (node (lf 123159866687640) (lf 1044936279022436408) (lf 123159866687640) (lf 123159866687640)) (node (lf 3326217) (lf 1107986674543427622) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208302727) (lf 3457353) (lf 11208302727) (lf 11208302727)) (node (lf 99517413499013) (lf 7379481334988652527632) (lf 99517413499013) (lf 99517413499013)) (node (lf 918844288368394372) (lf 1080958476085788716) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1925283) (lf 7969741112153366380552) (lf 1925283) (lf 1925283))) (node (node (lf 112711552835723) (lf 3506559) (lf 112711552835723) (lf 112711552835723)) (node (lf 11745452171) (lf 7084333434206809341976) (lf 11745452171) (lf 11745452171)) (node (lf 12249124504285601153036) (lf 1080973869248577608) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1941613) (lf 17181032462) (lf 1941613) (lf 1941613))) (node (node (lf 46732801122323) (lf 900827139132686376) (lf 46732801122323) (lf 46732801122323)) (node (lf 11216124835161132302352) (lf 7527082315773431414812) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 1761367) (lf 891797948303196180) (lf 1761367) (lf 1761367)) (node (lf 16577872102) (lf 108864805060676) (lf 16577872102) (lf 16577872102))) (node (node (lf 119307280507017) (lf 1080976068271767619) (lf 119307280507017) (lf 119307280507017)) (node (lf 106115288604825) (lf 8855355976573503766558) (lf 106115288604825) (lf 106115288604825)) (node (lf 1810635) (lf 1062958374113345606) (lf 1810635) (lf 1810635)) (node (lf 3375389) (lf 8781713119864653971494) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1597573) (lf 3227943) (lf 1153040265016705092) (lf 1597573)) (node (lf 1286173) (lf 7526956208386795044880) (lf 1286173) (lf 1286173)) (node (lf 4362575925) (lf 7379508369780556333096) (lf 4362575925) (lf 4362575925)) (node (lf 14832738461) (lf 5460875831733246869512) (lf 14832738461) (lf 14832738461))) (node (node (lf 92918464454791) (lf 3440987) (lf 92918464454791) (lf 92918464454791)) (node (lf 1384489) (lf 8265042144118633463824) (lf 1384489) (lf 1384489)) (node (lf 40136939708425) (lf 8265060175009817395246) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 1107994369111670792) (lf 15906676901) (lf 15906676901))) (node (node (lf 25840603750411) (lf 1008885487810928656) (lf 25840603750411) (lf 25840603750411)) (node (lf 1062952877763674252) (lf 8855337958876459368472) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1630351) (lf 972862740790706184) (lf 1630351) (lf 1630351)) (node (lf 7449960495) (lf 134150351650836) (lf 7449960495) (lf 7449960495))) (node (node (lf 810733704834072708) (lf 1008900880973979692) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101716973740181) (lf 1080949679992766492) (lf 101716973740181) (lf 101716973740181)) (node (lf 8191327264458147414166) (lf 14496784472) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140753327849660) (lf 130857453863016) (lf 140753327849660) (lf 140753327849660)))) (node (node (node (lf 4630618117) (lf 3424567) (lf 140753998757958) (lf 4630618117)) (node (lf 1288081172555055118) (lf 6346391609265000529936) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 12953575599) (lf 8855446054063609479208) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457348696) (lf 1153002877594271752) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 7379382255801213173892) (lf 3309929) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57727112224777) (lf 702645110390882328) (lf 57727112224777) (lf 57727112224777)) (node (lf 15638012103) (lf 918833285667848244) (lf 15638012103) (lf 15638012103)) (node (lf 16040911047) (lf 91268860657676) (lf 16040911047) (lf 16040911047))) (node (node (lf 11745222795) (lf 774708756574732316) (lf 11745222795) (lf 11745222795)) (node (lf 1071961176664260774) (lf 7526983236581629083676) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1974497) (lf 891797947766325260) (lf 1974497) (lf 1974497)) (node (lf 1657386792662171752) (lf 7305658333195195957270) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 118207768879239) (lf 1008905279020490804) (lf 118207768879239) (lf 118207768879239)) (node (lf 9002857885867424645268) (lf 774706002963824670) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973385289) (lf 140748495478820) (lf 5973385289) (lf 5973385289)) (node (lf 3260675) (lf 8560118002699601379364) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1006706695) (lf 3227973) (lf 1006706695) (lf 1006706695)) (node (lf 29140078370853) (lf 8264898028930557345808) (lf 29140078370853) (lf 29140078370853)) (node (lf 680003) (lf 7896071249239915102252) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 17180983304) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 42333143965709) (lf 3424633) (lf 42333143965709) (lf 42333143965709)) (node (lf 1044936279962468516) (lf 756688305919426584) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1663051) (lf 8855355995265201438784) (lf 1663051) (lf 1663051)) (node (lf 1080992019110461640) (lf 82472901722126) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 79724123619464) (lf 900806791725080606) (lf 79724123619464) (lf 79724123619464)) (node (lf 3020234769) (lf 8264916049926136627228) (lf 3020234769) (lf 3020234769)) (node (lf 14430134419) (lf 972862741193359374) (lf 14430134419) (lf 14430134419)) (node (lf 16577880275) (lf 127554489745446) (lf 16577880275) (lf 16577880275))) (node (node (lf 31337759285257) (lf 109956800512067) (lf 31337759285257) (lf 31337759285257)) (node (lf 466985) (lf 7527136360068471586846) (lf 466985) (lf 466985)) (node (lf 778333) (lf 891820483057057819) (lf 778333) (lf 778333)) (node (lf 3293453) (lf 8707745999584586399782) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355835527) (lf 3440973) (lf 13355835527) (lf 13355835527)) (node (lf 8412490009117514285188) (lf 8264925050528321617936) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630279) (lf 7084360467899201519662) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 1153012773199069192) (lf 1876069) (lf 1876069))) (node (node (lf 112710479126669) (lf 878285499884830736) (lf 112710479126669) (lf 112710479126669)) (node (lf 1417261) (lf 8264925054926368129048) (lf 1417261) (lf 1417261)) (node (lf 15906480331) (lf 1080976068271833164) (lf 15906480331) (lf 15906480331)) (node (lf 16175177963) (lf 1153029266276384782) (lf 16175177963) (lf 16175177963))) (node (node (lf 29139004465157) (lf 1008898686447255592) (lf 29139004465157) (lf 29139004465157)) (node (lf 942131) (lf 7379562406379015110684) (lf 942131) (lf 942131)) (node (lf 12617996333166656897046) (lf 1071941933398343700) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 7852597337) (lf 130855037943876) (lf 7852597337) (lf 7852597337))) (node (node (lf 119309428007061) (lf 131948912214083) (lf 119309428007061) (lf 119309428007061)) (node (lf 105565532782744) (lf 8265105202209998159902) (lf 105565532782744) (lf 105565532782744)) (node (lf 1826971) (lf 140750777180230) (lf 1826971) (lf 1826971)) (node (lf 3490077) (lf 1153029269094957112) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597575) (lf 3391789) (lf 1153052359644790852) (lf 1597575)) (node (lf 10478164998020038606860) (lf 5829873768000938803216) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4094074909) (lf 864783493069537320) (lf 4094074909) (lf 4094074909)) (node (lf 794719) (lf 7969633025762309292040) (lf 794719) (lf 794719))) (node (node (lf 110512261111943) (lf 3318163) (lf 110512261111943) (lf 110512261111943)) (node (lf 57727112241189) (lf 8855355968876922372112) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745221) (lf 1080959575597416494) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892455) (lf 8781623031379431981064) (lf 1892455) (lf 1892455))) (node (node (lf 9961448981879765196806) (lf 702645109250031640) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 3154468903) (lf 963853888913047576) (lf 3154468903) (lf 3154468903)) (node (lf 13624729743) (lf 1098963530357309448) (lf 13624729743) (lf 13624729743)) (node (lf 132507192090799) (lf 8781478922788425629716) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 2080579607) (lf 1080971124496269356) (lf 2080579607) (lf 2080579607)) (node (lf 134702322573461) (lf 6346436652957855711262) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798001593970114710) (lf 2015387) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3129438) (lf 134156257230956) (lf 3129438) (lf 3129438)))) (node (node (node (lf 9463472261) (lf 3440955) (lf 140753998905432) (lf 9463472261)) (node (lf 999903581552459926) (lf 7379409277394614468624) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1581121) (lf 7527055302971760164908) (lf 1581121) (lf 1581121)) (node (lf 193520556802136) (lf 1153003977105915912) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 7379454317793767399556) (lf 3244397) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 57728185999369) (lf 6346391613663047041048) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595147913) (lf 1080962874132299828) (lf 128106595147913) (lf 128106595147913)) (node (lf 15503777959) (lf 118756651761676) (lf 15503777959) (lf 15503777959))) (node (node (lf 11745353871) (lf 878297595318222876) (lf 11745353871) (lf 11745353871)) (node (lf 8781505959233624260750) (lf 7379454319987958022172) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13758963857) (lf 1071941932861472780) (lf 13758963857) (lf 13758963857)) (node (lf 141303419363561) (lf 91270471270436) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7895918115861830975622) (lf 900825483422752832) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 170428060811302) (lf 7379481342685233922078) (lf 170428060811302) (lf 170428060811302)) (node (lf 6510288921) (lf 972868789379727398) (lf 6510288921) (lf 6510288921)) (node (lf 3482023) (lf 8707755005684329529380) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1543626759) (lf 3211591) (lf 1543626759) (lf 1543626759)) (node (lf 88255274378863047984037892) (lf 7084324422609508073488) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1728707) (lf 900814489111822380) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 7969732104954111623176) (lf 1876163) (lf 1876163))) (node (node (lf 42334217674757) (lf 3187075) (lf 42334217674757) (lf 42334217674757)) (node (lf 1400875) (lf 6641602569237720039448) (lf 1400875) (lf 1400875)) (node (lf 1925323) (lf 8265105220901695832128) (lf 1925323) (lf 1925323)) (node (lf 1080992019110232232) (lf 107761669537806) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 14161191059) (lf 1008893184392323102) (lf 14161191059) (lf 14161191059)) (node (lf 7583670289) (lf 7379481341585722294300) (lf 7583670289) (lf 7583670289)) (node (lf 64327403610133) (lf 1098963530759962638) (lf 64327403610133) (lf 64327403610133)) (node (lf 2007157) (lf 107764488110136) (lf 2007157) (lf 2007157))) (node (node (lf 10330573028832560988180) (lf 1008916280780783688) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 3825639465) (lf 8855301933377975222302) (lf 3825639465) (lf 3825639465)) (node (lf 778323) (lf 1044942876092203076) (lf 778323) (lf 778323)) (node (lf 3326223) (lf 7969885243834116915238) (lf 3326223) (lf 3326223)))) (node (node (node (lf 7305658333200028598407) (lf 3424597) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3154452519) (lf 7527082309176361648144) (lf 3154452519) (lf 3154452519)) (node (lf 98531217821732469624815622) (lf 8264952088618760306734) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258149) (lf 8560117987306438590472) (lf 7047258149) (lf 7047258149))) (node (node (lf 112711552835717) (lf 756694357259911184) (lf 112711552835717) (lf 112711552835717)) (node (lf 3020201997) (lf 810731501447970840) (lf 3020201997) (lf 3020201997)) (node (lf 15906480325) (lf 1008923970718318676) (lf 15906480325) (lf 15906480325)) (node (lf 16175177957) (lf 82473304375316) (lf 16175177957) (lf 16175177957))) (node (node (lf 83418980840614172431630340) (lf 783720904101576748) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1089970077883973778) (lf 8265006121918684200988) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 119311441748119) (lf 882790749182656534) (lf 119311441748119) (lf 119311441748119)) (node (lf 206715971502168) (lf 118760544075846) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 972878684850667668) (lf 1080987063388209187) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1414163271698956314) (lf 6641602578033813061672) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 999920077649821850) (lf 1071984265065775208) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3440927) (lf 1108004267937693752) (lf 3440927) (lf 3440927)))))))
set_option maxRecDepth 524288 in
private def p38667 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46a622c91a8a35f1aac89051ad8fe21ff2892d12510a946ae0189194a353013c8d450ed8d6643b28d4c4c708e5469e1918284a34b21948ce8284a3471f3c422886722754686858885ea237446c40d519f874e06528cec89f1031466e35a88cf0b0719ac395457f8b0615fc2ff51999e8e22ca8cbc3250509465622886850ab6119a88dc84510ce11f22cec45b0966446a2cdc59b0be616728c9c7510d3219d28c8c55d08cd463e2ea84830b9d463634c84c8a0d31164834518ba2ea218a8c4c08f0f9b227c3e6518783de01b405d51858d7601c42475183807e053c8aa51818d1a1b72881c245220545fe0e181c1002604bc05b517d902e1f7646987dca2f7161c24751798026003c0de5177801e06fa8bac8c90fcd0ede16984d301790ece1db8403076545ce105861f0f3e416c11a51718c5e120c2ca50af80fa42ba8b7c4c30d1e1b5a0e2c1c51e1607647b141c583ae077478841c1838a006c0e041d583aa3c447b181cd1e5d07568b78f0b03aa3bfa8b7c1db039e3caa8b6c4cf0c9545ae373872aa2d303140815167826a009a8b2c673004d458e32c91618cb61caa8afc0d9171d22e642288b88f5f1ebc459425f848a00d4182825ea2bb1d44467515b82b606528acc0c50281455e31785fea2ab031408347758ea21daa3b8c7710cca1dd283fc21120fe17fa14ac24f0d7a0a528a9c437217908fe319823ea2a31014205844a908723c41ff88511085453e1e0914d91d620de46c8836a297116432e8474a293116434c8474a28f0c4c18d82eb0209090621d8240845b083c1165145818a04128a1c215041e04128a0c25105d6009a890c05d224144fe82b83ef031d44f621b844490bb1f143d7c7af10ba11f289dc6ab08fb114c23e446d88b211b289cc45300d211fa89bc05b00d23a5289ac459008a11d2899c40708260c42898c04f032144be12786b90ce944b683287c4a2570b1c35c806f052144a603580caa24f0234404c809224b23843e3482591a62092891c6c9050a4194459482191be2082890c45308fa023488fc85d11be1f1288ec2e9066921fe46c887e89931164264911b808a11ca88cc75b0bfd445e26386d6a22b1ab436c5113914618e246bc41b08811ef63de88d688cb1144232447988a611e2888c8071e8f237c42e4f3f9e7e3d5c14c8f469e7f0ac41528f3ea21f091412f510d80da02da885c6ad0dad442612786b90cea007c14951078d8e2962882c7d510151d4e3a985fea2070e0c33f803904c1032e17480cb028104360ad819082130424008810ca203082c0cf82348bb722a4455884c89e7084411f44ed89da176c27950ff8c0616c431b50fd8aee42ac3ff444f8c2a1e5a0ccc7950f2e1d4434986748327064c0098198889b0934021869b074a0b3413c40bf889e100422640bd817e003c05e50fb809e11ba3d9c5570a2e165a3d8c00d0f661ec287cc0c909f2041a87bc58f0bfd43d631d90f38f4243c682c88a08fd723643f550ef8d1e11b2876c24f05920a4a875c67f04bd434e22d90d2a1d3145477450e78b0a123a197c0cb065e0502871c45921c5439622c824d00a2009a871c4750a5211ca870c2e90621231646f88c4a1bf143486ec5130b1a17fa86dcd5d0bfd436686a88b4a1af1a74028847090b3227c42c50d591c22022869c587096a123a868c15d0829433e02683ab032920462c287728f771eec40840cd842a0332866c0d701b22d62865c267004d42fe28b851506751f0e402863b0f8622b23fdd0bf0ff54326389833aa18f093c14a50c582c206f2861c15b03794136309904ca18304fc19d50bf91ce228285ec2e9067542ee1f7908e848318cc108813f0481429e10790a6a173093c35f8294a16f109c225485790ae1f5646987d4a16b10a422550a5841e42923f1c8c90fc522fe46988bea1671c0c3878c7490631f0c41850b191c22152857c6bf0525221e4738886a15b1fc4451481f91c6207a446c8ab111942ae3de888aa15322344558838a12f083c84b50a78c2e4296213822ca147216444f880ea1431854285509f884a421284ec85511c22242827c617209d426e41688d90fe5425e30c9096a1330d9c1a88a6ea12f10d41165095842208fc475819b0f7a20dc1e048e591ca239c414509385d20cda848c6af0dad1c36174870d04d20c4a7c8c6590edd1b8637087770ef23d8a370cf650ef63e2a36fc6df0cb21b827b4cf691f221df47cc48cf8d6a1dba3dfc7bf119d423e2128444a11b0fbc222508b87d64152844c0fd0459421e1288253082942161748316a0e741cc54c835b18c5420e219870f0f31207642487f191c61fc2173c7af103a0b9a840c26508560c4283fc163047d41f6424882b91c620aa83dc45d08be17fa486c911121a009a83cc373071d41de1ca907585d210ac20a507386ba0d9c53050718a9e17fa837c42d031208aa836c22d045210b40ca506b86e60f02834c69908e5419e403906591be204a427c7c3109d22be3d788af0cad418e0ad8026a0c30844120505f908e417647387faa0b723bc401c8ab1005416647388e4a0af0fa482ac4230889414e2158312a0a323944738846a09f083c080904d886208b23e0c7c10fed412e335865b086a1864115879903121daa115c20f04554126104860708360872823c20b0c4208d231fc0b3040918f631f85d70c79411637684130bfd) (ReplayFast.packedGroup 6 0x49b631984f2a4d71f8c4065269831210b430b822aa4cf1404237521b807a486c13052658d4a0aac14252638c6a1eaa40dc6ab00d20c9440d52578666465e35c90c6a2970ccc8a546eb80ce465a186c30d0dd6495a930c639107e228a8e9c063237a0c9c8e9525f8dc61c6a92ed0b108c9496e1788674a4b30c9c38d5257818e0bd292ac4390895215e34080c3006e0c0c072885708c9494e1208af6a4a31ab434587390db1493e34586d8a49b18443c8524b8d2a11d2924c4370891491e7a3913a91531b9c45451238d0a119a327c8e7102e193c891524595aa30940d08ba4a48719f4473524186460a123dac7b5023948fe022868f08e145f6191917ca47b1abc36e523b884e08aa91cc439047548de0648104a46b0de40b252338e7e1b5a8bfd17f1f6e0a947d647b58fba1ed28d0d1a108fd48c6316823ca1d701c4875522f808a48b634791d689bb1374066522b9b5217fa914c6330479489e90e867d007622d48588466962716a42df8b12a44b018419186a50509487633e86c8a40b018c8d2481b903644ea8fbc69508e147060f785d0a34f039c01351a5a2761aac191881aa33f18b483051938c2608a28bec11d22fa0a1240dc86710360a128bfc2bb05423ec28a5c6b9052100363f1800ca24747e438d51178d7e123a875c6b1091d058e83d8162a1131af43b7411f80c2047a836c07322fd3da6107906c91cf1a9489148e38cf24702470c6a72349237e009914a8dc31b847b448d983ee467a468c057240922c639891f69157016c8d348a988b2464a44fc24521d522763479116843b082410e4237841608da44dc61721110976122825c84c70914131425b848a096a130c24504c1087e104821e8443082411042198412086210dc209043511a6228846891330f1c8354235841608d2119c20b046511fe229847e850b091c142448188a61202428c49f2439201642888048ff321443fc484191562102441c8ab115121c64558882908b22ac43847ed91561fb23e7c8450f9d1ee644f87b890cb227c43247d7913e1f5a43cc8d110f121be468886e8fc323443f0486d91b221b2416c8d9105920fe471883e8f6f238c3db487591c621d2449c8e7112520ce47388328fa723843e947ad91be1eb232bc8b10cad17a644e85e8912b22642f44893912617a2420c89b0bd120fe44a85e887ff21041ff483d907e0ffa3dbc83d07fd00363db800c8f6b1ed400647ad8f5a00323dcc7b9001946f603191bc876f07e41db518588b64612895c24f2255097e341825ea27701a489d5103856a440a87dc45921f5423e21b908ea1df116487750d380f6434a197c075065d4136107904c82cb084c0b242f584a20bd2148c24f05210a3e127828e844f083c1134229841e08a2117c20f045d09ee126827a84f3093413c4275849a09d213bc24d04ed0a36127828c88df1164237447588b211d2247c45b091d0dfe129837e8ab3117c2ac4273849a09ca11ec2110479090e10882428477084411d447188b211c23efc6bb0fbd43b603c90eca44701f485c50d788b2435a841c61521050c6e0d78026862b0c54202831aa4431a642ce5191893e464290fc0c30239487601d9190a2470a9489151c38d2a470a3fbc7f707fe22ac420521b8702065290cc06f058e0a4a40dc8451035470615d91c0a247091c1928733224543d630f90f4a333466436452178bf2167a90ac24f0d7a0a3a149c24f052521f6471887ca323114433e9190a32f114c8cb41638ea617fc0b18558a427057c2ff5211848e0cb4142446788a2119a8d2c247237a0cb48d2520f828a0232906c0790529482e351847ca41300b40ec808ea40f04dc01351978ae211fa44bc247232d222e2b985e91116236444b52058d4a469a901c67d0d421ccc3645201829602328ffc7510d3246d2149c6bd052547f6186841491731f3c45c86c8a3df22e43e751c18e6a1b228bdd125011d234e0f991ee919b44b404445918b224702463c07b22f5148e29185fe8fbf116c03d8593091d047e19186ab08a647f446388cd11a6211443087df090206ac08f51fd8dca1cc438d48bd91c222f28fdc7d1023a1f6646f87d8a3f3234c46351f786061a0427291caa3eb204c1b651f389b215fa1b7c24706dd47c60fa91ef808202ea8d4c71b1036211446648c98d1e46a2239c459009611ca41dc8e710760ffa3f3c1c90ba11f2e3f388c90f9546c635891b0a3db05640e7855d007605fa8d3c2470546469a8f5c6e50de547a60808190a3cf474c8de51e58d161b9c39c8710a3c71f3c422886708f7114c23d51e183ea477e02080b6a15f093c85751dd83ce02ea8edc68d23b31cfc88a51d788b211ca8eac47d23a704743ee8860a3a31abc36c48558bf217d42ca48218db219d4178871f0675024e42a88e100d2024a1b7c28506de204e4108812a2371aac034911aa39f101419a51b78d660b2c26591b68fcb237c3f251cd8bf216528e1c4590096470a8d1d1a3011d472e37286f4a3930e9c0c951c78eb21dba11fc23f22b145ee358845b097645ea8e2c6670cd2009a8ced19d10c9470e28484708a0f141c27d85fea3631a3c8d851c18b1617fa873c45b0d5e12ec87351bf8d4e1c6a8dec6a708f946ee02e847ca373093c14951b78d1e1b728dac3a70ed5024e42f913a81231b9c38840018122000404951b3864a1c6a8d8c4b10dad)) (q (ReplayFast.packedGroup 6 0x50e6303942b286f42b431d54358ff618f2a19c69925a2475c07e822e8beb17e42fa8598a86308dca17c7fb0c7150b682c905d280a08dc389810f0a4d485e31792170a4d45ce0cd9172a857108406a821ea853136428540918e7a0242a13c4350f294f4e30c93d2a8331864a0c54258d3609eaa11c61920dd508614382d4867b18bc246852686730cf42058338a80310b4a00541f836e080a9c1c79f26b60f749c1541d8c2641baa0dc0f7212d506621a822aa82f10d484b8505089d4ff630893fca82b0604a09c55702c950463b28392a81f10dc846540d88521e5aa05c42307d61122a04c0750519501e38a94058c4e1e821c9c41d04ae0f7c1c9540389c20332a00c189044d4ffe21b908aa63b1a4c98e8710a7fb1ea43cb53fba5ae149a9fcc15d0329160e3328582a7ef0dcc421879ea7eb0a1c1fa47578eae15629f9c5b316214fc603c90c2a7df1d6499753ed8f064d6c3cf50c9821e43229f5c07905194fa634b8274a7cf20dc41e53e58e2a1e729f1c71302620cea9f0c1670b4208129efc7a7017d4f7630185b30c6d4f6e13a93d98d361a5c3cc53d781ee429a2f3c38f105220bc41d88710bce159a9eac5b30acd4f4e21a8796a7a30ff417c838ca79f066c2a885a70aed4f360678337067a0b7c8c1830704aa0b629e5c83111b9049627081248caf1ee432b46f98e021be433a53c98c461e7a9e3d3470aed4f1682c93c38c3e1e7a9ccc43101ea089c0c08187012a02b48a09398a73f10cc9cf53bb81e64eea9e0c26507594efe35986d6a77b1c543d053bb81d2009a092c12501994ee634a91d6a6cf0b7c9b353b78c4e1e7a9dac6110f294ece3628786a763184c826822b008e03ac0c08026a75f09f41df53ad87824eae41b87fea73f18449cf53a98d3211c29d3c6b9051d4e96309822aa7471e7c9ad8780a73b10c49ce53a18ff222129cfc7a526e94e763099342a73716cc5c2539981ea089c18b8311030e4e4a9cbc317272b0c449c9c69704f14e461f7809b04054e3e132938b271b1e2c189538b84ca0eba9c4c42526b14e1e8a683bea70b03d484b53838eca1e0a9c0c37304fe0efc41b88eb0f3d4dfe31485c70c954df603a8026a6f7026c16e53798b8e12340db859aa6ef18ac325431f863e0efa9bac7050f2d4d261669348a6e71c1c9b8c0f9062d4dbe2149358a6db16a431e536b8f3e416c11b53698ea61daa9b3c25506214d960b8821ca6c70ed49b0c40f06254d7e2058312a6bb1e0c9adc7bd11d54d6621b844aa6af184c91d535586e620ea966d2cd09d14d2e9a584eaa6a7107430480e126a305ec110534f87de02fa9a6c12d06754d2e43c87f4a693010c05d5347911a23ba9a2c69b04e94d0e07a822ca6831fc43f44273809a09ca99fc69104e94cf630990a49e6f184c1164e3d9e6e38f403480671c7538f679b8e6d00ca38f279bc05900b6017479b511f80b6126c355808f223e11fa99dc689254943ae25f90eaa673015c0a48088a66f075c951880900014cd60ad81eb008e0652831c07320c54cce35582848ad721ec2b55331a54a052c893532f82ba0dfa996c07524ad4cae017814b224e4be2994c63109e54c9e0a58000a4bb49743e353258d5a1a44991c7410db545ee01881dd22f64652891c56122454c860a19120a63f1a742608472a29701d48a5531d8cd61daa98dc7c520ca234298cd04f032d4c5e01684a125014c560248276a6270e0c12d53118e8245ba987c2af0d0e0e24044930d90120982963c04d258d486e344921aa61718c483053098d1a0b2488a530789221b5a982c75506fd4c0e03c91b8a603013434d83ab04f14bfe4448572a5fb012c23752fb8292448297cc67f25494bde34e805108e94bd61bf865d04f14bce3db884908814bc6351849d005e4bbe33f92dca5db00ac89052eb8062023a974c66b0cb61daa973c67f0d421ccc94592a4a41f00ac02b920ea5cb056c1d18194a5c713048eb52e1858242ba96fc587095e445a96ec8b901194b6e34e805123ad4b6628692d78b0215ec2ff52678096499a0bfc17f04c14b562568472a5a71a3c2618472a5a3013c83452cf80624482966c87911294b2e27190eea59312c48eb5277858a49da291c51f0a45225e3548896a58f0b3c34892c5874609e2961c6a9115549ae1c2926aa5831a3436b52bf8d121192935c68704c1136e26d86ec82ff49ac0bf52798aba49e295ec15b09e54aee3548284a573133436f44bb8d6212ec36e52b78d661b7295ac6bf05214ace0158145255f015c95752b189221b72957d1bd223e022a956c06f01754aae8cc847ca553018495052a78ade1732952c03505fe443a951c03b070609828c3c4d300860b448c352a18186051c8be529f8d3609e294ec42b21094a6e34884bf0d621b7294cc1b102c94a5e1528323181d4a5603681ed01754a4e168929180de49da947c69104ed4a3621b9056a517435445a86c8a5131a3c2ce5287807a1a249408383250b216c3dd8260a507157417f9278a5031574233527fa48e201a93ec03d0cfe49ec23388532162419445a8285068e1b2293dc2b1093e49e21b7c06106461a941b752338d5a48ca93cc689221e428c23352778d6646e254aca95142a068451f5275884a11142058316a4e7011426280b8a4e3011423751ed80da07b405a400d807611440ac800d23d949be86a83cd04c1) (q (ReplayFast.packedGroup 6 0x10342f88215126e24e4126825521ca263c013850b08b6263449f830328e634fc69a8d371a62260c19b8731064a34ec4d682d10daa341424b89a0927f116c2f885fd0a16104c107840d1a7a38146f08def13360cdc6e18325134e038449f499b8d4e00dc14b82c3058a346c6fe814b092e0174046873323de48724c6cd9b080e104c18b85f10bfa0854109893921ca142c126802704aa24dc2069473066e266ca384939926e101c20983170426103410a9483261226346ad833b066e093c01389391b5e34fc398899f28ce34ec3a58d449b5f11642728d9292734c2410789391a7a36bc06b80dd120e51d46fe815328ee0abc68d4d5ba612084c10a821112fe51c44cd8e051b5e0c9419380351b86356c1278141004e050c3339475052237f414b9476933725fc4c684e5133617f410985f7042a46941278027290f116c293499b8426085410881410a7614d4a4480270cc2266c2389486a91311644cf94878e62378aa38c97f042608541088d3d1a7e1cc419283271a6234941278141004e14ec4cf5309a61251c469e5483926e101c20983170bfa084c20685f1042a142c22c8027049e0cdc6ba91a512fe4c24a438d3ca6130bfc1818daea34b469419383231b8946962fe85f70be217ec6a7832521b535d610a82110a5e050249bc40708260c5c2fe8213081a17c410a93091aea146c19a9483126e0934872898f004e142c22d94891a62349469a8d3700c2469424a84971a760b446825489860652244bf4937881a101c20983172612146c19a8d750bfa084c2f88215290e0c0c49b897f004e11642859489931a13946dd83231aa5521e6988d251a5e0c8c180897e926f10342038413062e4c2428d83351aea0c0c4bf9487126e14bc296890306a6266a49bc20f060624dc330898d09ca035c48185350a7611c44cd87351bbd521e181897f0cd219843a0899b06a6240ca42c5350dad520e9848213042a0a5ca41830312fe0d344c7947d290a009c3a0899aa90b1d044cf498f842608544c75483852e34c414c82a51a5e4a3c69d498f84ee093432f8026931b084c10a898d131e009aa40d48105320abc68754819b460a8c686547da8fa0ac41528da2a8fb36b414c8dc09aeb101c20983172612084c10a8dc31aea009c1268daf053251f46f085151bde1aac69e824d1b5e0bfc4b3820f126e00d43309481131a11c406b8491120644840588d1aa90334f41268daf05fe14bc28d8903028e356aa3ecdc3049a36bc14c8d3d2676201c832947d0a2a37baa3ec6ab00d251f26bac40708260c5c9848dc31a7a116422d8de11bde00dc35580691aea36bc17f86890532443c403906528fb490428d8d5a9aeb370c22d8def0d5611646f080370cbe09dc13d82971aea37f41688d1b0296125c8904d75852e370c22d8def00d21aac22c8de1092a35d4a3e886508f951f603486ab042a084440c9225050a356c18e8e0782a605026bac4591bc2116c6f784950d820a5c6e18069006e346c16d814b07460e940468d751c0e1f1c8589122a61317f410985f1042a093c013845908b6197c28593091a7a37846f7803728fa36bc13b829705860b1468d8dfd0296128ca3fc6a3224151f622c8de1006e197c35c820f05fe263c49c80d728ea37f43a09477052e0abc36d84d11a3551de22c8de10d120bfc01b845b1bde25a41658d1b092e51daa3ac90708b637bc22c8de1092a0ac444f898912d2203c05887cd1a36017404653098be217f422c850b08b651cc1808683131e51d469a8d37007a4c2469d87350d461254a3dc2b128f34a2c44f53098be217f422c850b0602263ca3a8d35007a116c69b86830cbe1ae420387411a8a1e6498491d9258234cc14b82cb092213348878d051a72203c02e81dd231151d6341865f08b6116435c84070be200d42728dd928ea377c3a08de90f324764960829705961244689947780ba4cc2a3ac30108b21cd44cf87431bd151ce32f845b08b2083ca398303131e24e427280d71b4e3764483827705860b146898ddf093a1cd44c48549133d51ce109820f1a6a34dc697868104ee0a5c16082c3058a34cc6828d3b0062128c02e87350d461b2445b87cd011e07240eb81911a4d519e2038413062e34f410982151a7e260c1279467004e0a5c158865f04ee34ba4c1cd3f1a7a19e42038413062e084c20682151a620cdc192897f060234bc12690e5004e34d422d8d3700d21254473497f842608544c1897f004d519e35086790e5a084c10a824f004e116422d8d351a6e125436488b31e8e51bca339471860234baa37c24f04260854a378297057a341402180270cbe09daa37c2150426439469a86a1049e51b4013845b0cbe34dc13b8495058646ec682546d842a084c8728d350052010c0268d051a4e128c91386c90ac222dc6a087cd0d3651ac0eb8d33058209d2a35c08f2672017469294698a2e34daa33c45b1a6e1254299898884eb0e9413a546581c2087aa31ca730b6229baa30c8371095517e128824f066951763039364a8b7425c0239418a8b306e40dd8026a8af187c1048607107d51562ea859aa8a70bbc19d54518dfe1bdc33a544f8ece1da433a544d8c3e512e9e19449a1e218e2a23c6650cb21daaa22c2110c6604ec26c907b004e1d4c330876aa88718c40da823ca88318c40da84f2a87f181ca15543d8c0e50aca1dd0ad0c71) (ReplayFast.packedGroup 6 0x209c348874f0cd6208242bc4e510ad209e1498db48e9f452c3568017042608548728691225e1d3c6a88dcb09ca4ac442b474f882217ec1498dee89cf24dc00a8017080e104c18b85fd0bee10342f884110bf641142738337104e0a5c4c182af057a0ae46ad874f1b6237fc4c58dd09ab710442fd8d2f1a7634cc4c5c6910d660a4c702474f8be217f449b85f70bf64114209840d09ce0cdc413829713060abc15e82b91b5e142c19d8029002a005c203831702961d3c4c584e51ab5262e181813114c51d3e3a78ddf0d0222c4272849711822164232474f8d4e114c18186e50d66381c6d28dcb0d221a0445884e50cea22ec4c5874f115d381e35984110bf60a4c6da86911c0b19d46f7c2750eb936be00a8017082217ec0288def1b59260e41382970826103427383370be217dc2fe85fb208a24dc00a80170822260c6d78461113a0ac468c8def8d661a3c14986750eba130c8c04daf930634142738d9d0e621b9418e8d13116222ec46291bf1b5d260e49b8045082610342738337104e36744c1889d055a372c90c8de69307104c20684e7126e010c98485f10bfa010439886e5104e0cdc18e8407062e17dc2fd89831a5e22c445d88c50e361a9c85f922a93071cc414b840708220ac44c184e51a76349c26886b3230237866a083b50ac20e2462549838d021b9437a88bb118a1c6c34f91b8904f139c49b8029104e260c44e83010d06443c40388c51bc234740228de29bc30c74209840d0dca1cc438d86a71b5e011485f8dd89b5f104c20690bf1a29260e2038413062e0c74206833b0bfa17c4230850b130636bc37287311b86341445888bb217e23148df8d149b87010c6c54daf9a3a010c6d849838d0200a41078301221e201c405880f118a22fc42c8daf1a7e3474272804116a230144c184689b5f1b94398871b11621a9ca344d1ba1aa208a44ec89d00a20114686489d9a26010c6d3482788261034273833706760c7449b8029104e4c2468d8683221e201c40588c5104a36bc1b6872d0e6a1cc46ff8d3f0d66145c6f8805d2662126c24b8dfb113a378a6d7c413081a0c740a58d3f217e1b94398871b0d4e34da413c413081a139c19b833b063a24dc20383170bfa084c2f8821521ca142c413814b1a7e37bc85f86e50e6234dc353805d0e3611f4465c8651195209e02682150426439418e8029042236bc6e187311bc237bc181836d1046209c45e87cd116202246b681c9039637f68bc8d7e9bdf34d424b94689bc31cc410a821321ca02343e387c50f9242c47a3882506da0c0c69a8d270d024c5c8918d391a8251bc69d82c50d6613348c04dc39a7e378c18184e5180a09ac1608c49079a37426d7c2150426439402e94691b5e145c6f84daf8e620c0c1b68823117a22c46adc5171bb1346e01485fd0bee17c42fd93091a5e36c40a5873106da208c41388bd0f9a22c46d3804f1ace24e468d80889273084c10881c9039606f46bd44e79272139c6c54d3d829600a42fe85f70be217ec69e808d264e017402c81dd245635ec4638daa9a7b052c01485fd0bee17c42fd8987267202246a68d1b80ba145c915498783ae07740e88d671b5635ec02788c71b4e125c6d4493fa3de0232273c93f1272139c14b9481055e0ac414886b31a31139e49f8d0b130e24e46ce86e526121cc4341825f101622fc37a84e7104a269c49f814b2612101c2098317042a084469e8d1b1a9534f6534815704222eec29a85170a7236546318c750936302e3109430930f24fc2038413062e24dc49c8d9d0e624c242f885f70bfa17ec82280291a5e341434182af221e201c8328c0b130e34c402d8896930f1b943988d2f0d0600a4157910f21aa22d440787cd100e091400a8017080e104469e8d3b0d660b2469989871a6a11446ad88af0e9e19d434686d11a820ebc1c28c4e9ab71a9c6a18d3721ce145c69c8d2503ba4ce24c3cd331a5e091400a8017080e1044027868f1a4e0eb433a83830e9e261c61c8719115d34f635086c9093a488c69b4c0b880e104c18b821504222ff460583271a4a346e29d8140927f24fc695499b842a0844703493f8be217f449b80450a16101c2098317127236743989309042a084449f899b04be202c45f88251162269c7038d52934f0c9c0a3836c9337011410a82111b4e139461f8c05064e028c0a08d4c927f0114398893f1b4e13944cd493f852e01141588299134e13946ef893f1b75269e398899b987e266c634499f89ca30124c1c0a71aee05cc57249399272367249fc6b3052124e62f885fd042a084c872850b126e010c2038413062e1b94398893f130634d46828681127234c4148869f0d6634ec15e946c92730a8c49c49838e620c0c4c184e5187e31a4602899b869614ec531498386061cc4689814b130636ec14886bf0d6637646ef849d057a300c60585491491260e19282a317f924fe398804d0086085410990e500520a5c135893f0606260c6898d6d0296266c6dd83250d52016c1b688130509266e14b82150426439416082c51b96377c0eb86a1131a238c8f79326931b12749118dd893070c0c10784e50d0222c461f8b5118922304192885908ca11a40bd8d691a120b142518d72927f0a5c39886e50086085410990e51a6a341434089391a620b1469d86a128d924e619286a900b646a41424937880e104c18b85fd0426)))) (q (q (ReplayFast.packedGroup 6 0x4692703c14902963492702c06911cd37de061814723a5362603191d49ac30ac497c46b7800e1adc6b087771b11379e28a8dd89b9307240ec8e071ad9371e27f80909ac30af40038213042a1ddc6f390e51ac237246a08db326564b9c02d80571c12371c92b8d5e9ac30af46a18db526564b9c02e80571c1637d42928d609b93085410990e508b20af43c58d451b6e4cac973805b1b91379e6f2878b1bd11ade00387771b120af435b4d899a3e1e2c69146b7800e1ddc3be80310d6e362442990b120ca3d1c45a92031bce48748228e051bee017470785af011d37de6fb8df2a08b016c14283530119379e003877d0d6e362485888b524061ddc3518de69bef37d46de87512111379e0038e051bcd1ade01887770cfa1f1c3e690b1116e119c90185a70d6e1a8c3528de708b637da35bc7cd116e480c82287c51e8e4874707872d0d6e379a822ce0d0f16382235bc6b70dce116c3e688b724061f1483287c7216237dc02d8285063a1caa707c05d08fd381628a85171a7e483c6ae4d89857a00c42308851232a363c822814b264e02340e48d8900b6083c6e391c91ad13626822814b011a017499381d30392084c10a824f1c1e0b046c48d6f00a638126c4c20f04223622822c20f1a4e35041d38193039207a404780591a51383e107821102964c9c04681c903a601747078d89a7e2064c1d38d889c1f42bc6b74e078426083c02681909c0b116c0134df7a356379c6fb85151c1137de6e4878b1c1d372634987510f1638346e48def8dce44ba6f3cdf70f1637ca6f0c213041e06426d7c4ff08d906fe10982110b0e06fa6b5c26f0621356e10982150ce2459269ec6950982346627f847098d312448eb4c0580ba0acc6024c5d854e30160ee808e9317084c10a91c4930f1d1c95c49838e8e1b7a49bc68b0e8e133436b489d8d161ce436b48278d1e131c95b474f9012022200ac01504bd139e5308b4f01ae31720b4c2bd28fd001e0038d9a814b01640e58088800f24dc2038413062e17f42f884e7000e05a43a78827008a142c4c380a50156262c44e8ddd09a212e46ef89831bb1262e18184e514c630141a58365187e1c9463449878be2011402085fd0a1605a4181898709ca319468c8d71131614546b74d198aba365a4c3c0451b25260e341873505621a8c24c8986904f1d3c2038413062e24dc273800702d200a468b89830a2a345469e84e5113a344c341804f1a12209c86a88b50eea346439a82b10d4612643644d3d800e139c49b840708260c5c0b4874f1306145468a8d17060600a44c5889d1a26013c684882710161f544cf851b1a0d267e061814701c9262e2fe85f108c2124c2858c5c930724dc2738007080e104c18b81690bfa17c44c5846109ca142c4c1498b892222746898683098612b468c8d150e6a0ac43518987a516097a4c1c93709ce001c2038413062e05a4181851b1a0e051c0ab8a628e9f101c2098317126e139c003874f1a15209e34182550606097c131829729020ac41c486b91a32460468f474f82d201146c985f10bfa01142858041060613943a784e50be217f428584cf0a2a31746b784951ae61ab43a092c1104d1d3e267851518ba1d3c45ccd95092a36623a7c043008222e4356874f230122e61078b51080e10441da898718911d3e1078b510082010c2038411014e0b4c57283ad02e231220b4c0291a0a011402180411a6a4c2469781691a761d3c35684d10e824b023a7cd271a5e34d420384111bc105a634087350562227c86a88b50a2a34dc24a86a30d91001e69584e7126e00a40a580070e9e05a4411851b1ab1208e02e87350cf20af424e86a325b905a602e845302960c0c01480c3104622e46ef8051009e36b46b98245055e097c403880b101e1eb43ea87cd01c605a404448b98296125c42b48238e6a19e415e849d0d4622e4907474f805214540a583031bda1cd415e874f102a208c1b6831d0a36355491291971b791d3e33c85fd042617dc2f885fb042a42c486a825f245643946ec84e50946119200ac80f0f9a4c9a003c01509ce24dc41382af0d064a9440587d50d5a052c18180290d1a1d3c0728007266212443a086d68e9f00a43a784c325951dd635693108e9f139434686830d5a1d0436b82af092212dc998805d1bb10056273814b060624dc014840708260c5c2fe82130be2085400a874f13064394026869104d60b3c2858827131613943ba8de693170a5c35684070be231243cb873f258212444c58d691ada35ac02d868107c24974044498b841e2d444c3c17b18c9260e01484070be2368c02d8799052e052c34689830d5a1d048b786d71b4e12443408465224a02324c1c6ad09ca4c446d3474f802a139c3a788270d1a47646db4827880e20862f887988e9f139c2038413062e17f410985f1042a4394348850b0e9e208413a879890430c0c6dc8dcb0546267a3a7c3030572209a00ac30309ce24dc2038413062e17f410985f1042a005415c874f10424394348850b104f30148ec84e51bd120863568291063a0ae41e2814b0606101c2088d3d1b6e1f248ed8825075e0da41ee8bfe8e9f005427386ad02960c0c49b8029058a146c6a680c30e821d3c3e387d301ca13948b78da68e9f015c15c8029011a261c99c4015802a0b141648da4802b139c356814b126e005400b840708260c5c206914b0522) (q (ReplayFast.packedGroup 6 0x1b6436b82c9096e0cdc371852681a30d7453640538d6e001c1b480d100a60a5c17389ac80a7001c3a386b7042a084c34587110cda19bc01380290cc60da40688dc7082610340298207009a0cdc1c386d69a1330f4649835d19050e1e24884cd096e1b8c7038d091a1a1f1c3e290b11e8e34441c38dc91bb934466f98e09237a357a686c08d1a2201746e64d0980021f1c8588d091a6a0e1c6a04d099a120e1c6f18dd92566354a684cdf31c124acc6af4387a24646ac6b84053800e1d1c20386b7042a084c34587110cda19bc013802906d20344107841100a60ebc1c38193039212442668d091a5e369c6d58db3264e44948d54d09a1ce133425b8d091a221f1c86a926b1bca4cec6a046b7842a084c00387470d161c44336866f004e00a4331836901a2371c209840d0f160e1c24884cd096e1adc3718337040e242c4d68d091a2e439c6868d109a2f34bc6d88da90296344e35391209a230234000805d03ba37aa686cd450f8e43547058de89a1326b46998dcd1b96369402e8689266126b615782b91b49242e16486d88dc70854108853502811ade1c384b70bee371c2fe8526870f001c3a3868b0e22198c36b43698e8e1a2c27f87110cc645ba068cdc71a0a03440034275a20a0392068cd131a3a1d1c3458413081a03441038d0f066e0c941b482cf04ea4b1c68f8d090ac2310464f835918210da63458747040e343c1928d230f160da41bbc6af1a410da6688824d1a26347c1738369009a09ac6848561070e31f21b4c7470d16084c10a802712fe19b44d6835f0e22242c29f86d685cf101c208933f131e01341d842078d661ada068cd1d0e8e1a2c68691651bce138c38886e301a2459417382071a450b9e16482931a41081e688878b1a3e24dc3bd8d1681a3343434482ff048a114468e8413040e083c2068d0f066e520419286a926762ff45a4880710160b5406b80d1115e20941e2836905ce0ddc20d92f2a2cb343434f86b30d62343ca408d15064a01a499d8dfba0ce0a126f3cdfb1bce4cea6fdc689006e203c42c930708c9371e003873d1b8e45946fd51bfa37e126c24b8ddca37f37642508deaa32b00bc0158d2ea2cb1a2c04886ad0a521b5a705c2af267537ee0b48d989b8f05a46e38d989bcf0a5c36c4daf882610346d74dc78d5a001c373873d080e104c1888697081a1b641628daf8a36305619a872a8d6f0b1436c4169800e104c1098407042a05a435b898d21ca0c446e3498d8a2a2634251849d1bcd263668a84951a251ade0b48491000e1adc4c684a3093a305449f8d34982b30546d7893f1bc536be28b82bd127e1ccc6d38d5305fe4be468d89a6982b24fc6ec498d8d6e05a424880071a0a3474686873305fe0ac497c880b104a269c68385171a2a1254689893f8d2a36ba35bc1690826084c206821521ca1adc6828d1d1a261ccc24a8d150a2e341c19d8147064e24fc14b82a5256a343a49fc2150426093422d8027041e24fc60a8a7916d2099c62280e10a5e326249fc2150426093422d8027041e14ec2968a4b144a29c413388f381c2296a35bc21504264394209840d057a128c24e8d351bc637640a586a10a2e0cec6a980c300ae45f44c68dba837f1f1c04441698d6e342c15e8e0b02d200ac0a588f3037e51fc8b241bf91e6342c35b8e0b02d2085410990e5127e052c15e8413081a145c85f81bf0f8a1f3483288b71bf612d48df8d5d11a2371435f9194a37f1ccc9018c93064e354a8cacd5d11a2431c6e24dfb9bf6480c6ee50d380ae01646ab90d31a9106fe0159327241e02340e48d5700b206fc6a45165829600ac10a821321ca0af41088df11bb2480c45b87cd264e0234822c1c900b206f46c048f39a161adc7058169029600ac10a821321ca001c34b824d127e0af410786e7208a379c228867d0a3614546aa80c300ae483c3e387c521621f4c83287d908ce1194468811d09c636f418e87110d720a4417b826704ca038c01381971ade05b40bd88f30f61411668586b71c1605a40a5916482d3085410990e51a7234d482281691a7d411610a821321ca34d4018867d057a1ccc3509203208a22cc69b8f47237505a601881689c17342c7058733232a34bc69f802f02d3145469b91bf02d1471669a8dc78d2a371a8dfc51b1c0d465670587331a160af4015814b238a14546ce4e0b927e342c15e86b7000e4754015814b23b646fc70591951b55382e20384130622083c28a84b51c162e2463180e10a5e33a28edc6a300ba42e40468dab0f9a22dc364921d0cee369c8ecc4c11b5d475615e8d391a5e19fc01790451a6e1a8c02e92aaa08b0af428a8d3f1c161a840a186c923de41128e4c1bf1afd4716a3f91bf857a17f42fb85f10bf648ac99592e700b6015c6f88dbd24ae35528d4cdd92172369a8cac2bd26564b9c02b8dfb0a4a355a822d46b011a072402c81bf1a5124fe6859045127e439e0a58d2a927f001c39e872d057a17f42fb85f10bf624fc873916524564b9c6f85165805605a2873cd2f1a6e42e602e92f0927f001c39e82bd0426085487290b91a6a34fc69b80312406017449f50b9842a084c872872d057a439c6f18df10d4642e2873c02b042a084c872872d057a1a8485c91211bb142e6015921d116e1f34046805d1b29411668586b71b2e001c39e853b1c17145c25a8413081a0cec7038a6f2172) (ReplayFast.packedGroup 6 0x19be15c8db88a7f0c948fa88968163074c2b8911e81471d1c36c4053800e34ac0a3814b1a9601ac6854007800e014c47f853f0146124426884b9016219bc1618d2b1b2636646ca8d8d028e19f47028d4b0a363672337c0530146133c00388ff0a7e02cc0558491052e37846958d931b2e362c6b28037250502c6003805311fe14fc05180b10156104c1098407042a19bc013824d062236ac481466f80a6028c00388ff0a7e02cc0588491052e104c203820f11ee23ec695866f062222e407089068cdf0b341ec8d8e8147001c02988ff0a7e104c203840d014619bc188826904ce099437e824d05a20b344c58d5b0cea116c480844512d2084c10a890d136227046c780ad07b62492480c00700a623fc29f8407082619bc1888267131609a41268d5b01461bf433a845b059a0b44383840d088a25a44f18367138119be051800700a623fc29f8213081a0854337824d0d2e010c16182d104f6009c22d890120ae25a44e0835b1311240622d88ff04260854480896912192406209840d02a615146a5833520ae25a46c683231a1119be003805311fe364c029800711fe14fc14b80a31a5624042718413081a00dc6c582ff2676202c3ea899f0cdd240627188b99b16364c01e86891c164cea337cd4b1336146c28b8337059622e2330c44501a1028e00384070826014c33080430622028c04888ff0a7e0a5c2068d2b1b3a19bc19d83370a2e0b2c4b489008cdf010c6c582ff1336352c0a383271b8d028e003805311fe14fc3308043052e1a2c051873d0cde24066cc8d2b1b164b9c6ce466f800e028c39e840700a61984021868b08260c4447f853f052e10344b48517217e34ac6c58d9d1a960bfc0a383271bd1028e00386930d16196c32c84070826014c3308043062223fc29f80a30be215343ca86490f5234ac051804100860a5c209840d0cde42fc49d89011b5d24ce49a8933092a127c6f5493b8082010c14b8413081a0cdc480c2c7120124d66ec8ddf09323772499d10b1bd924066cc8d8b1b2a35946c98d971b1e1254943466f933603440a38d4a8cc3084c10a866f0cbe1984013466f800e014c47f853f0826084c20382150cde009c33689010e8e0b446b84901842a084c33780270cda001c48087110e923682480cd2b042a084c337802708b6001c02988ff0a7e0a5c2fe8413080e17dc20682f706220b0c1668933120237646dd86a300d2439447f8dbb0a364a846a9493388b637046f686ab00d224cc28d92a11ab124ce22d85fd082617dc20690e49203116c209840d12020cdc4cd91a5134212546de8d551be248943998813134d240622d8413081a1cf428d8335120212546de8d550d4a4aa2490c06122f92406203840d13c626841a88445138119be00380530826101c107840d049a093c33783110e2202443a48337133646944bf893b134603846a248ff8d2a01142628d188a7f439c0298413080e103429f824d049e0c44a3e896711fe0bfc480899b0a360cda480c24f1a621034a2f8d25064625aa47fc20f1266093469780e101aa25c429788fe8a7f2404203841300a614fc0218311008200a488290e71b8634ac6c98d6505fe3584405880f104a21648c88d97099e300c45c85150a2e36746a58733134d2406029853f008644141588d8a8a7f441410a8213004e14fc152898b2372363229fc65f08b6439c029853f04f224d4480892112de25a645c8d929243133c2a380af12f624846cb85b512e924d6029840d028602e405a853312fa0d9c4b6453f841e24d422d91050826101c18889691a6a379c24a896f1a56038406a89730a7e2402885c4931bf144166cc90e780a6001c2fe84130bee1034345874709a21b6c35686b30d62439619b899b0a4d382e8518464931f010c4c74da59a760bfc6d64d359b4a34d2704c7450db1381e6c582ad1b1d36ae6d58d2a9bd3371c4bf4de78bfa17dc2f885fb1a6e0bfc9154dcf9ab20c8c6e04dc99b460c8c6a64dc794b6028c5fe4a91952228ac0708a609b570bfc6c54da585fe369a6bac413081a085410881410a4a0cda4b6d08b12d925a6109821512ce25a40134d7186221c423a7c74f2625357e15191ae9a3f0fb416a4d1d8d161ce48854d158d661b62688c2c924a1343e313936a9a0f48f42cc4d05811a44b444b48cd80b6233444b437782ae292a1b4c213041e01341d181f7031d05a615c8dce80a705a46cc8dc7000e104c1098407081a0854345874700a60c4412683691a0a34741bb8d111a2a1b6413382c5004e343c19b8325260e37dc4d086e31a0d0da61b48dc70bfa17dc68f8d218d62149a68fc3690826371c20380530622001c3a3868b1a220b9a68bcd311b8a36f46fb8d4e9a230934109821508b612dc01382670db50da6203841300a60c4400387470d160da424886df04ce34364c586d6935b00ac0188d3486d3145c10a8213080e104c029831121ca001c3a3868b1b8e364c6ca8d2b006201740a5836910ce1f3c04682a3057236346c7890b8d66242a1b4cd9d0a2e365435391ba80a7371c00380530a521d1c3458413081a0da49df83368d6f364c24b8d94870f101c206844486d3371c00380530a521d1c3458d7505ce1ac436b42e78bfa17dc29340d181a2081c52f8347151d081e1a1835114d1034652d80d114f1014e00387470d16371c2fe84130bee1034388866300a6))) (q (ReplayFast.packedGroup 6 0x193c90188b70f9a023400080552089193e0518d9b042608546ec84590096009c327805525dd194e051947e82d3093c0518d9b0426083c10a8029000600c401786550e66193c8e9865300ea009c22c91a9061e05a2327c5fd041e17dc2f885fb042a48ac3278dd88cab083c10a8de30c9e36c2329c20f042a354c6a6864f8a120c3c085436986d23674352805b01460c94399864f112d0da600e80a31b36083c10a8dbd1b8a1ccc85c8da3061e01240b4c505021500760518d9b000e014c007805502d2007403a807306d2249432986551a6236f46be802b0d4602343e287cd1e8e22dc37589011a7a36fa32ac0a3000e007403a83691b3605a4492865300e619544d6802b005a34dc6948d431a7e349c70283bb0cf634cc8ff8d408cab001c02a8053014602343e2906524ca0c9405186a500a644846f84653800e01540298d3b1b8237fc0158d0486d3146c00e411b8056357a00ec169000e015402980a31b36007408d8ded1aaa34dc0618369241e1f1483287d9244a36f408e831d064e37c46cd8697000e007c373912f0e7a160a1b4c491094612fc6ec411b800e015402980a30236127435192ed0d4612740518d2510ba1952173c67d08c9046e0038055001e014c0518d9b1a7635640158369011a1f14832811b1b0a01e46e081a78d5622aa08dcd9b1ab234ec003800f06d237dc6ff805302d202040cd807f0d72046c18e873d22d5046e6cd800f06d20154051802b011a1f143ec921e803b05a4003805500a6028c6cd8413081a08448999195124a02343e387c521aa3d1c1738453003a0c7419a833b00f20a1c08d8dad1a7635646c2824526620bfc06187b10c9a2e7c0d3847e8237014c00380550146465404687c50fb23d1c89986a308fe194c6a68d2f1af6030c0d5811a8ca7014c003805501461a8c6cd932b259e4712173cded1bce227c6d4401d85ce014c05191951b3605a4492947f000e020416c828b00a6015405191951b3605a4492808d0f8e435400e8dad1a76356499d93311bee377c3438dff1c0622a47004369893a126c24b8df91a7a377a173c16906d20b9a1bbcd4d237a36c21b4c0811b361cf402980a306ee44cc029808102ae29241a38a5882d30204003807d02d20b64206807708260cd402a800f0146366c28a866f06d237046d18d310ca636ea337c4ad27710da6003805506d237fc6d88d3f1bc6194e251932a86d34654899800700aa014c44b88190f9a0234337832d17fa34d42518da482d3001c03b807d00f6015402980811b3605a416d85150ca6028c1b488d11aba35646a792431aa5234632a87c50f9a419445b890111a24b0c6ff49019b8237149018dba8ca712b425f43698146366c24884bf135a19bc32984a3121a36ec6bf836911a235b440c87cd0149194e33789ad1a7636146e08dcf1bbe030c25086528cdf35642518d528ca7194c6fc87c506d202946b94655a41e34aa25fc4ff21ad05a6003807700fa028c0b48515234905a6206800700ee104c03e833500a602041bb40a39b360a5c0518d19120234244c7800700fa0a5c0518d191a12263c003890100ea34642fe85f70a4e1b9c0518297082217ec48086b902d24c0c15e82af1bda35646c28dad08a601740a48697131e001c69d801f001e00ac061912f04f209dc1d183a505ee35cc3ae81cb02b2485418e811d0fb61f743e987b110c21f244cf865512fa022c2718ddf0922435a0b4c2bd02d1028e05182971ab6263c928800700f617f42fb80730a4d028e25f82971ab6263c6858007014634a41518d7d24a21acc03e80751b0e24dc6c08d491b06126c6fb40a3852e261c05186b31ab60a5c345898f000e003c13c84bf1a1619bc1d292c70d624a3c6b483eb21064bdc15189b09ad307f41fb466f854619ba051c2970d16028a4c7c049131d356e25f829729021acc6b48d5b1a4535a625f9481052e0abc3598db71ab71a2c7044d45809e378268cc4bf1a1534266c582b71b31341e34a846c931f1a5c1878276897f341c6c6806f097e0a5c003898f1c0d341e25f82a11b1d12fe14b8d19097e0a4c6cf49a38a0a450a4c1c6b3014512fe4c181ed03f20a5c2fb85fb1346240c34584bf1a0e43aa4d1c9031a32342468d829709a2268a68dc14f000d268e4d180b89a130a5c6844d19852e01ac03780711a13240c2fb85fd1a11260e14b85fd0bee260c68d806b00de01c40368d7d054a346268dc983042608440de8d78931f0c3c4c74d199b0a342692885269307260c601c00f134700fc003498393460554003809900de0a5c4c18902934723fc0cd82970bee17ec05e80b5099e134425c806f0b2e37844d882a51bbe35cc6f689a31bf126c62fd85f70336165c6df8dbd1b7635a44d1c5710aba073c58f49a1a24a48220bfc687071205fa4cdc2cf097526260258501228525fe2098407041e0854082810900920c4a4bec49708f925d61078215020614bc0854973808e040a4b8c155007e02e24b7c213042a093c03e802692db1a2401e9127221d25ae34884ba8ca7091c3ec9065050a046c32981a50f59259e3138236927719e415586c8926b417c2204925800e003c6cc84a3094a12746ec8d3d1bd5243625184a51bb9241e03e92b48b5b16b40d08d82920736641528d8c92030a8c15e8dc091f7189c9db905b220123de6b088e39a360db245cd1ef11c5) (q (ReplayFast.packedGroup 6 0x103417b86df012e0b4c33046539b360ccc00785fd0c9f05544d145fd8002342a230c03d0d12443a199cd9b11a2366c00e868b1a1902462fe85f700d6149a00ec7471b3500066cd8091003a118400083330d6d0dde0a189a300a500766cd80010d161d1c1bb86b100390dde6ca80910002084c1078377005600b432789ad232a349c46492c71a7234cc0cb83ab0ef63502327cd9b000202441bb802f00621a2c329864f1b4d194e6cd809106ee00c41078215061e1954085464d858a263a1bbc09106ee366c4d1805d0146050c04687c721aa366c890864d12ea0bdc187910f1b150dde6cd8001000e24341bb86e70e721ab432980751b5d194e35686e70e72104c2068c1524a20b14899852923c90dde02e80a300a602343e28f4720ca366c000868b0ca6233435991210c9a1a9c69f933106ee0b1436c87451c1924366cd80011a3a01740518053011a1f14832868b0e8e194c9df88cd88ee345c8d293328ca70174029808d0f8a419400380751b3a225c6c6447d88ca428c887433389864ee2048c00f000e0124023804b005200040518d9b0826103423088cd0d660244199847d06760a44164865300ba243449281d7126e023c44e87c51e8e0dda49bcde31aa605249574925801e001c02380291aee2494689490d9ba23544455c6a725f5227642e81d72312203a329cdd91ade36a46aa8dcd0d12052499b447d841e003c003804b008e11846cd8001119a0ccc23e81510a0a042417b80490052028c6cb8d651b1649e46c9447d9b36000446686b3126d0cce359800f000e012c49b91be8123000446686b308c2003c003804b1b3622748df8d9b00022334359800f000e22ac19984610d162274282809101e611f417b8d110092011c0258029014626243e390d50ca635b46d393131b95194e6cd8001119a1acc007800711560ccc23080170d162274282809101e611f417b87130092011c02580290146194c0a489391249194e051865312da36a244ec4cd1139194e0518d9b011a44843e3864d216243548878da70ca6359a466c90d08c2366c00080a312de003c003804b1b7636f424b80291b8a233435392fb1a9d2436230800f000e012c00080a31b3609f402d890d237e25bc46691a513121f148328897050a1aac6f84989801e001c0238029011a023c0a4892503b2355a4b7c7470dce1ab46d7490d84fa11846cd800111a3003c2fe85f7126e1ab429388cd8826103419b8007042a08440a8814091571b9c39c872a88c3000435884611b3522a6344933690bb1a2495147d98fb228440b98a268fb305ec0ba8a068cdf1ac4230c68b0e8e007625b86d6800302040518d9b0826103400e80010922470c6cc849d094624342828dd908c2003c0148047131a35b46f185170676354c0a4866f119a488c6dd466f8392072c8e4446188b6028c6cd820f042a25bc4d1810b1b76054417b830f0d4a354c6d388ab005e419c44f4369849a01240134001800236620b4c6950096193a000c01d0102366c0b4845b000200a4018802f005a25bc4548368800305a428a801d02d2000422d80a308c225bc02580470092378c39987d90292145c6a94461803a05a400084610146366c4548dbb10ba016c6a981490cde0232454c69525a919be8d288d088c3366c28280a3001e015403e80772286050c337808d1b764c6c6a9400182d200740518d9b041e085423080011152003c02a80770a0a14544d1810b02860bdc187808d12da372446848a982d21454000867d08c205a400e80a310ba4694454805711a224060a4808c91a31f143e69065116e499448048a99a9e22a402d88e690bb05446ba400182d2116c00e896f008e00040a4885d0a2e351a42ec51508b625bc02486bf00fa19f40518149115223443508733116a22dc91390d50f9a157442e808f0a2e434a49ccd4d24f2355a492c1491a8d0006051816908b625bc00e8047009219f4000851508261034492833b2445249608788d1a40622a62fe85f70be217ec28b90da8003003c10888b5116e42c486a87cd08ce02340008059039221748bc8d6290bb1ebc49c47d98422369c6b6867f1bc61a8436488b70f9a000405281c91bf9194e89186528f5f05d413046539b6236d46d986e70ea21a4c89743699b4e35b434b898f061e09ec1d182da82d300746cd816906d200a4018802f0ca619562848d928ca7083c10a810b061e492c6d343699b360da432981431345194e1b486530146366c10782150a0a268c0a8810b1aaa0bdc18780571b520234404889e8c9f142423a43699b361b9c327850506d1193e024800f01460bdc079864f21aa227c6c5464f88fa217c9058d9488fb0854108805d00b6015c6de8d55066605021b4c049008e012c051820f042204240a183690f8e0234000805d00b207248bc8d8086d3028c6cd90d506d235b48d48da70e5a19fc130871107121a4c6f24369a1aa42c40518d9b0cfa194c6b78da9224609846f983810d261dac3a88df482d300740b481430146366c107836900ba1a8c327850513460424014804905ee36c444f911108f9193e35180a31b36083c399864f0a0a450c08480290096012417b8da70cfe51e2327c6a300ba028c3d7920286d3028c6cd820f1be214144d18989021200a40248dd905ee36a490190d9113d05a600e80a3042608441b4824f02d2194c6f886a10e66) (ReplayFast.packedGroup 6 0x1fc442491bf87a611028ddce0920c146be3d58f6c931b1c144c6432b9066416441d832b0f3946ae872821ea35318bc69951a59af246861448336a32b1fbc68d519184ca0c528c4c1af1c11142e26c850b0a524b6a8bec799289e0bc61788dd8a2df22f4379516785d24596217938ea2871e3483d944ea267346c680512f8c1636ca893c42f04ca1c14891d147131a445e0c583ac889f1c0c227510b88362492882d3b7175137ee0328dfaa1fb304c08a8ba8a1cf01ac03981fca1cb175c3cf50e385de10526c6cd8d11e1436e0db84890b35434e23184eca193416c11a50b9a15e0ce285ad4052192259a83bc1b51a2d417e20483aca08b4edc5dc4e0d8c4e36d218dc1b30635382e03580b89bd337a46514e098276459a703c26505ad0cae1fe832b077d380e09e92069c03084c1bc9074827317241014133827204ca6ffc26f03160eca6fec2d700de0b726fccb67124a325a6fad159001e45526f9c185031a009a6f8c3e307ca2b626f6c6e7062537ae1e98f6c9bd304545fd4de7869e0d9c6514de5808e47a26e5c40f080a104c6e54de3964a06ac5664de1881e10141d741338266009a6efc183004d377622e94868ebb0dec3ae4a05875e0ec402682768fdb1fb44264a019402281433a4dd989be1bb26e8c2e90856424c19d929d0626093c062807512fe099413791b920ea199c1bc80269b9f10ac83a908706f619d26e6c36106b630226e1c3371b860cea6e5d08724b610526e4c371081e0efc13e833e9b8f0d3c1ad8c429b8b066c13e83c2852701d41494dc380ea46e26e0c22d0456011c8aa4dbf869630826decc21069632226ddc0cb22b242026dcc0c5210136de1bd84149b6b045411b4db3972a249467a4db18cba19643b947218e420ed26d1c42b1b4536be6168925168936b61b0834f182536ae174842b000241dc1884da983360f026d3c36706b631d26d2c26f0629368e1898d9d872a10526cdc42b069e0d9c6ca8ca304ca35ea6cac36106ce30da26dc2ed09b536364278440820310c408090849b1706ac31282349b0f10ac132898d0769361613682dc8e43103c18c471d8e3a1c8433a4d83831210b41174d81885a08aa6bfc26505b935f621582711af70ba41894d798e3e1c8c33a4d77855e4cc26bacd09273135ce01c930e8d6f125435b493b8d4a24ea62ec05b18b9301624d8c049ae3180c9ea4d6f883a4f426b6c2b1265535a601e927a9acf018c8f3436f854a0dba68ec6991a39025e3438096840f0d3c103497d80ba25f2052c02d0149215e0a388569ac7107c9b24d5d88564e2a6adc0392625356615892e69aaf0adc85c4d5580764a02589c5bb1625354e03092409a571084695464f80e2193a6a8c03d257d353e03493329a9b12848d54d4b8076448a6a4c1e927e1351e21893429a8701ec96f4d41854a489269fc439233d34ee39886a7064e1b9438d489b841e226a68bc6331a2d234634b88d08cc30e7c33045ad8d3216b269cc42927f934de30c94269a6b132c91f4d3380fa445a698c439288134be14490929a571834a324d298c1a110440e94649a4f435c8e183109a4b08b4a2d81069a3b11b430b94329a37182ca154d198c4e41643cf49258c1a249268bc43b027e090a689c6bb0b16123a688c61f0c71343621893b09a1303d4a004d05a1fa08d260ad0590f39300e20584010625068631281a104692a56310863b21ea2284389905d22a6043c11b4a7589b2420c38790a1062a1a6402890e294ab1e9c85a49b18c6626b60979060934743c43cf498d881e100c132831293130cdc19d80c526f925d62159361075d25be5bb80d7198d25b603a829492d3185c11649398e1e113a49bc7c3046d249606b821e921b16cc66448e18c0a18ea468c049061e09ea466c4d909fa17fa35bc0310cfa1a8c35b808f0f8e1f148588f4708ce169c70746b78d4600c433e85b90b5e4684233466182ba4c12329c05b24c9193e25c89708bef435490d45ad809e11d21bbc03d0d12119a1b4c68f2591027e036815b03ce070a04cc213042a0da204bc38904c1024634a91d8803b19f424f88e6800300046858091003a01ac68d401d9b36007404b809f00e223fc04c409f9806027a04ccd931b2e124c6ca40978122300c00e80a31b36027c20985f7081a17ec1088071013201bc0368097012a0cd42cb8c0f248a1ada048cc031b36024404fc64f000d02460488c03003a028c6cd85f70bf601c4037809f013a01ac036859706ee103420983350422292c5058a3514aa068435b409181460074329800700a61034037841300d60cd42d6809100e217dc2fd806d0b2e366c10886610d6e293c04d8a948d6f35f41918d488cc323fc49945ad80e217dc2fd806d0b2e08445378a4b14ea28e404d85ad141d024632980071b36347403880908ca7366c60189a288fb1a2423e45fd8d1200f4329401d8bfa00740388c03000e193c6cd4333816e02e40fc82d6803b00046858c030cc20ccc00e8d9b0826103447f864f06ee001c037806b066a1adc0358d4a8d6f01bc4b48d8d252e0c8c04b8a6e8cc300746cc447d807a11f232ac06911c1194e891838925090cce26785fc803b000400e84d31a1500766cd868b003a4efc6cd8d1d003a028c209840d066e0ccc2fe806b234a194c32a8661012e1b7a330c0530826101c52d8a4b05a20c4232ac053080e))))) (q (q (q (ReplayFast.packedGroup 6 0x36f630c9419074e1e62380c0a30e0236f41fb510982e6336a6dec0a322ce30846de8705258536f605191670e0236f417494230856050c884929d0626474c13785eb0bde18548a28725067247be8578526a38b06cc91447818f02157c3c3510985d21eac8e24efd819e4d9a6f8c41b1b6608744928173163537461208bdc9b5b182c20d8d6b82e60872380c1431b5a47bc3808d6b014644246f88d8f1b2a0d843828efd15b247d429e8dd0a21330849598b0c9ad70ba46b5806b00de0cd2380c0a322ce273c6d691ef0286442484192cb0e0a374494e897f0e014b2e61092c386ca338a94bc72923720cd2884c0a3221147be6d6840908764a5c8f78361258547be051814318422c348f78bdca213442461052979b5a10ec20480a30856459ca118c2119b62f745bf860b2212420c1d88cd502ce035c10d91fd9a321fba884c76707ae3dac3b786af0d7a3d941528f50873b103c1ce83129b7737c46dd8c20a0eb4a5c57b4dbb87ce2c326d6c0a3072b36b46de40a38856028c1f4844507d210ac204840b271e02fa147c7a70e0a4d7c22340a3851e0fac8fe80a304824b0a051c28f23fa10dc17492b70df61c2c37793890f4e028c83a839506f636ec88a91091e7d36ee14791fd086e0ba495b86ef014636ac9c487a707d6050c19b91531b7601d491292cb01060d9459452b78856368c18985f1074a1e628fed1fd18264adc3d39188a56f47f495b828ea5bb30543f752b787d610ac2258439258547f696e92ce873310ac30c8d3727a60e9c1cc91fd045d0e562158395256d4b7652a828f0816110c8e28705259d4a1623a92f700960c428e2c42b238a1e4a147d08f051d36ee17486b31b76370a7b3c42b04de49726ddc42b222a494413883129a430f647b5919b1ecd112621c844892ef2e740b98d00851f10ac391828e8e9b10ac3b4870b0f250a3e1478ba906962f12147c143051e304c7068627100623bc942897712f610ac3d38705089e111c9e98793281a102c3b387690bd617bc18983170f4609bc38991451a410a3e1478dbb259d0a3e14793a70d664b3c3d387050e994a0e35792830edd4b5606b821aa59f0d2c1b28ca29a431d343768d210ce947be041819f07aa3cac8f78e44819b03ac066525b8e4a0ce20f1c1e30ffd43f670492289bb32f1447d8af68df31be46ec86749b7702fc6dd90fd07ae3d44152874b1ec936ee6dd8d0f24b5432631390c928094b2e726907505620e547204d6b885648946b54efd92f61c026b5cd6b01693ab677e81491d594b0e5d488fb15b1078e3f581e2a57f417490d52b78616105293cc4f300e64182936c42b031a03ec113423f842208fc11d5225807e02d290fc5eb0bde149a8f4c4d90a4d46261a9834b186d36fe0659159062d36ee6878ba89b7336fc13287390856111464492231b720b7435990c700ea01e411d8bdd022a3864770814b06a63abc67192d30daa3b7c24b8ccc9b7310ac2228dbf04ca1ce464489cb139e050c0379189161a36e45ee8dbb022a067c76b91e9037936e6936921f04ca10ac8f492790c6236e4830521f84ca10ac020803f243d36e6a2c91411b71462639c806f248636fc21584451912050c053918917ba36ec08a8eec9b7f10ac2228dbc8e7310ac2228c891b7e099416b82d50286489458683d91ea20d4c191832519c63b747b387390daa01ac8c892b5807e02da912c42b088a32246df826505ae0b544e78143014e026c8c48bdd1b76045476d8edd06a60c941dd8ce31dd23b5c39c91e9244946264e589cf231136fe21584451b7d481e9038e76a567020c1ea8e44a56323a49e452af80d64a8c05a52ab80d602e4951c0110281496e92d8bc4a54345e403680b4a52f2ca49208acca51f18949e481ab21914a2e94582a9054e3932945cf57057e390a942cc13186e49045d452838cba1b621cdc39b08294a0641987eea4b709fc92d51ef885601b48f780b4a31318cc279918920c147be13791eea4f701d403c8ed6a4f301b40e1526587b22c3292ec03f0621416e03980ca9b9f0ba419a9093021e1c4c82d896692eb09c44ba47238872111238fc06f23711c06380871f0e46373a92dc3d71ea1495e00c8104a4971c4c41b88eb0f394916132924505ba490c16b524584ca1b343a2876f0ea225d2921c06f0529465e0379196a1831c4c174843b2181490638a8e0d20b7416ca02523f8c464ef26bec2e923a91c063808d7ca3ab10ec8ea523d81f60c42915c19f0781489e0cd84f2a44b4504189521fa102103c1d6521b8c4e440290cd215274e488c146940900f2485a907d21524460a3403c859aa40f399c14f8ea4a3eb050c6f88c27017a021472251ef80820eb28f4c37902b60eb28f3c40f0769459ea119166a3b7178c3cf51d99772383462151d385d210bc3828799238b0e941895167a2ce0d6c6d38b5723a614b48e28c66982b1c5460a51d58e4a43028e9c41b08322d5a8b3c42f06c2459c1e283ed1b5a36545a282e90e0a106c1898441074a212484187f11b5d459e1b391671bce366c5ce870f083633f449287ef20b24f246818d1920ee2fea8b3cdeb06c2050c8b39127168a30b48e4c41b238b471449251678e0a0d3c2179083239209944c6919106260eb48b380ff01de094417681831356513c01386cd26f5472638283611b5a2d14618929d0836182c067821f238b) (ReplayFast.packedGroup 6 0x503c0a1942300aa042430a90e306f2008c19f800f031600fc10281fb23e6071a011c14300aa028c2179423086e0faca0790e306f6421c084861500460e7c3cc870926110e7e02a81430046028c3b49308867f050ca118055085e042430a92e702860154051842f284610dc1f5940f21c60de4207839f020600648b480c902120cfc294862f017217340e381fca1c7438c4b951d58a4e120c2a64dcb8c6641ec21d91d524b60a246e552cb801e0642502c42f140a1e624b9c973259516362ff858d02c5008e011801702054e2e26c852923ae428288bc26b222d4df63138234a6f70f5c6045195975230c468c9194a6d70f5c5a25367a6ce17042dc8ceca6cf2c842db8b14a4cb0f4c9325365a2f244329a1c143021237f475c534181464cfe211913ca3df27ec317907a867f47bc19f533785de03b426e525b827e496a6d3cda718b20d7c6715333961a0d6c5744bf78346067c5fb533184fa4cae389810f06714c9e1ab8c208f4336343d0531b85de500a98ac251049e0cda989d3ab07794c4657488fb17714c3e68c8bfaa6131c9c3948674a60f422419c52f3a52e01e419a52f1a5e230241af8c36a5e30d5c1b28c74a52f4a5c19d52e78a0a1e628afc5ef09c234924e5c7490f31028e02a80a3139537f66fe8b5701ae319a39cc7391a6d028e05183e90cad33fe2dc8cfe9bfb03548af49cb939637f2959d3470ae546ee2ab85fe93974b9c4e550758c6641ec8dd49cb939637f2690d05517b9272e4e5861925661e9c83792f120ea4bcc38a8d20a5f318bc8f452f3a5661e9c5fd8de91a1d4bc64e5861920de3762977c7ff0fd6077a976c1a3278d4b9e97389caa5974b2c98a83aca5cf10b439152df978a486c57b52cb875a1a6c1d852b380aa4a2e05f8656a48b14cc2ea51d989c2149a6e3d1271c19195e6e38657191145260b39418a24f200c1ff4a05875e1a5c502510985ae0b7403790c6a0ab04546875045868a2d9a141c6150505195e1a7834518b10a0e3818798834323bc40181a085030a0c14086569ce301cc0de4e6987ce020c0f249cb939637f602a8dfd068a01546e38c589bfb371c6444df18c1605cc2dc856c9bd710e48304db9887241524e5c4230e46272c1a28db89bcb4b745fd4db9939632745b38d1b0fde41649db8bc48aef15442d381ab0aed272e02a89ca9b53346c3e088ee9abb0d4c1a28c749397476440188ef2089263621c908a92ef39a472c82b51ce11fd65dc80d5167508fe9458e451ea20aac7b240a381460d141a58c088147304c1ab8c4280ab08fc02a8d37014610ac30c87990e031c143d5453d81d637f40134055847e1ce4215870104ca01546bd878b0e1e1bec38287690ece028c6f58143139e272c96f867480ab08fc827823f0e7214f46f3805488fb177c43e856680ab028c66a853d08fa2c3466d85b91396273c11f870104ca0a5c0a183d9283249b484b91491ebe3d047b1818501d6118c2a685f7096a1334013885f1ec23d9402a920a8a7b08fc39c853d0e021c1411f93d307a649147b5453d847e14f439cc3a7283114f63828db888fb508c11fc0a308fa1c1411f853c8bc3482c7b2423f8fea11f4380842b05d2099418885e10e0a08fc84187391be21fcc3f5898d078a0d9c5948d0112ee16e40ef819f04822fea4c6c2651aba0ecc1bc898c9b0f36a427947f58bc211f43828de68bc311f4377823f2106028c39c8b0d19aa183406b8d87191237943f787f520ba21e427785e1048244045ee4d87814608fc8418cd50c1a1ce46c38de5a2124b526c3c47d0e0a028c96e8ce2931b011c0c8447d82861c0411f908304ca10ac6c39127232108fe051823f0e0a11f429ecb7f06ce2e7223ec23f0dde1c3c3af80a30e7211f41e992b288fb2c3466d910919aa16e430592d501ae1fd43f9887910fe13bc2f28566847f10ac38082651af611f411f83c52322033c965841b0882211c42490590fe246aa11fc42b0e0209946bd823f1272050c05187390f560994215898d23220eb418980ff1bca094417680250036513c36682dd0a7a02da23ec42b0e0209946bd823f09c6028c39c829705ee2c3466d91090b7236e41d38f071e221754248847d09823c326dcc42b0e0209946bd8313081636e26cdcc15108d08fe11f8d9b078a1ce495992cb869e2d9a959c41b1be2207640e84409b3708fc0a187012566366a11fc14301461ce4380826508562c345bf8cdb2212335464485b90c164b543f987eb06a6338c8c892b30626451c1e2840b001e077c0cd819f047e2f72959c265085626348c883ad224f011c8a347398e020994051916707da273c4e58b7f0e72420c6ae83b319aa0dec0b3860d01ae4b5466d87f510f2449c377870b0df613b433a8463199a02cc36782dca24f028c39c90830e020fb40a1912708564aca39cc0a322ce272c4e7870107da09940a187390e0a1bec387944f25964b7e14482d70d9e1532965c0a322ce1c14891cce306a6322239cc70104ca10ac8918d7b085624e405187390f554b0e2a88d058c4a341239cc0a322ce272c4e7870107da0994215898d23220eb418980ff0306102c17691410e720a2ca2751238e02050c1f682650856448a884cb0d22122dfa959c7ab0f25495e3d58796a25f4d040f24d6b8c1635aa6f8c41b225e37c2912d159001e45126cacd95259547d6912803f24ad)) (q (ReplayFast.packedGroup 6 0x13bc2aa84d70bfd4e3e65c83ef0c5e26d44dc8425086e0ba46bd897f04d20b0c20a930904021d6c3ac85a10b92167c65e8cb308ee1b0c23184a69b671c3438790830c2a136498490851b6635ea925c41f249641149c750b5a0ba416485a538f883e2fb41b983cd124a1fbc82c88330f3a0efc389827d2125492e3879083210a35ec8d5c75f019e095420f8373079a0e34414882f20b21f048d54db381321d4a17dc0d3084a0b8c011940f05f62dcc55d83e106e6345c09f819b22a6492c1e042fb85c6034c212940f042210dc1748023082a0dc46d982fb160232e41ec860d271e1fbc97392d4a11b0324846538f906641561e08dc58336345a17dc02301a60b8c2128211086e0ba420a8db306e2503c20f83cd1b8a249417d8b1b019e05c46b183110bae09543cf88e591ca0e2a6e2c0d305c61094108843705d210541b887ef079a107c1048437077936ce2128211086e0ba420a870d1b8a420a391c3cb07150b8e17180230e462d9c59d8e0d0ffe200c41b88ef1b65379620b92ce9b67189c5b98373079a1e8c19283be8e470b8c3918bc5004631fc68c87ef27311c8e82a82e300462f4420f872317ba4b3c42487f11b651c8e171802317a2107c06984331bca1c143d3879312721d7c5f9872306e60f343fa4de585c63794171802317a236ce8b48bf28e47107c8b48db285c70b8c011938f274e2dcc63f841b07a61104423884920b21fc49f289250e4633129d3c417069e2d9c1e3844110921fc49ccd16919394e3e0118b7f191232b4104841f06e60f3419587ef212b45a466d4f278e0a0c4a766c1751729361e1ed881d1ac50b8e0698023084a0b8c5a28c191826082420f8373079a49543d3832b186e1fbc9f28daf11d21c3c84187b705be0e7a171c0d3084a008c70982e318fe3b343d38d869d9b008c58083d916e6109449c8cb90c1a035c6fc8705281a1e4c2f68cbd0326511c0b985b91d9a086c79387f30b9e17543f581df033617ac25a859e9bf331fc6c3c35319890b8e069802305c60dcc212843916ce384c1e686331b0e1e9c5ce909527c9361e55d84251b0e1c143c98b950326511c0ba85b91d9a49147934d8796ce0d4c5ce42e381a60f34011938f0c66107c21c82e31bf21fbc1b988331b0d0b8e011938f083e08243b187a705c51fd60bd87f4a71f18cc21c870f2106185426c906120fe04d4a22934184ce03fc18a42e386a60b8c67e5273832605cc785508d84ce0412709c4392119068e0d191f28ec710e40e3c4250895034e0e38b5701a631640118c4d083e49cc3b184408ec3211c37fd0592791034e0e38023189a2d5c20f80d3086e1bfc8228bb8838f384c0e38760a61f4edc59d41c79c261bfc1ad81c6a5cf05cc65e525b816608028d0c7510ede233c8d041c797ba071c9db513382f63ac2859c3dd07c22c32709c0d3004610dc7098b73083a41141208b3aa08b0f341b9820b0c4e4edc68793f711d6043c16f8837275e0cd2709c0d31c2609043d3835f261e1fbc8994ecf88521112766c7510edd384e9b780d29bfb1d946184dc58eaa1daa6aecd171b8a496a37fc24101a50bee492821902e22c6a17cd09b0431034e06982f916ae2ee46218023189a107c70687fd0fe224946338615248231d485986570f4e503217cc657208a050c2148d5d0f4e113c0848dfd01a608242108345182637e43f78bc520ba008c63f837312ce052496f83ef10760bec17c83cd1d9e384c76686ff014e09ea6aec35f1aba328a8b3c17b132b1d941c7476390921fc4973476186b62dfa391c52d1971034e069865685cb05ec59040d3885210e4011934116ae30246268c430412107c06987a7089e111c63383c505c724943f7828186e60caa069cc4316ae008c626841f0412265c4ca8c750e460f141f78ae902e20dcc9f288e911d6459c3f887b7106e1d843b1821905c60b941df83c101a60674140538b8ea2511c3b75341a6824dee21c8a54a6d71d9464e5343a2ce4f9241ec82d10794d061a2835f19451c8e2148722a6671fdc10c52e7a2d231b2967c3dd088149ce1e38c58877b20cc41d82df1a2e04fc0cd833504fa0ef28f9d14f27910ffe17c83fea3df1b0404083bf04fa0b628cac697008609e28c4c691062945a620f860b02f608728b3c37311d223ac41588370f7a0e3c1e081cf0f05438e16f83169b931fcc416838a9b5306ac31283c1275608d2502c3c9079e32b23fad09b071d0e7e18b8313067f012494f40a3a3124b3c60940558092011c1d6402381460904011839f067e50640b3805526661fd41ad93108feb49945ee8cdb0fea486c2dc92ee92e7486c59447f597ba067c586433f80460154988835b067d104668c8846867f0cfc1cfc05501460dec9a083e925e10dee21b8a548047508c0119167067f0cfc5ee402380aa0fac6d4842f0146503c4b98615140a0dec20882530f321c2421b802328460e7c75c87f5251e47bc9db8d0f261223ac08788371b9136a60518437281610bca0783eb0046050c3b4878d0f1625cc9c5850b1b52062c20883ac9b534e2c29484d9001e062ca149273040a07ec2bf85cc92e7028c02a842f281e0faca119343073f4dac9bd83d72329008e011916717ba459ca11833f96fe189c02a8c590f3e071e6d48cda8047508c21780a300aa050c1f5940f0046085420889728047028c21b83eb085e) (q (ReplayFast.packedGroup 6 0x1ffc8825313994226b41958ba90c4e107c6e28c0927ee0b84214935918254bc665089ad065630dc5fd8627079210a49ac938119454b7e8598c12a2c30f1405f4ca186564dbc6504dd9833e4bc2650c0a3154e2fde53b834d14ad2a9688a86ad22c125ce3b293a6865702fc1e283ef154a26b419593428fff4fdc4758837063d0cae05f83c507de2a944d689730656083c9eb842726b2186469b93d3270a1a4c3ff8711194207045fb86e70e2a3cc2195c9ad07de371419592df1bb210dc1068da715754b7e313837307de0f141068abb083e4f949fb8d0f11d60ca441b83be865710a41b989ad1b8a0fbc1e28b3b159a107c989905d20b20cac41d92df0f3a0b7c21b93e2935b18cc21c89ac954b028c5418aa714360dcc0d18aa50c5e4d141068a44a68b10e42798241033629dc1e0914d27c94c4e3f7882926254cc63068d62a627107c0b88d63071e18043af8794a5e34c4c90d50b38e2a189c1058373216623a43d150b586e642ca650cc7f178a42d4650489d80622272951c08f1012443a945c3e906fd48f603592a3016d39c603c90c69bc746947384bf797ee378a502ca0518320f1c610522b84ce48f28edc0fb030e089a8e2c3f31ed902d602180b4a34b008400d814082c30584891c75906fd42d61b98da89d9b04f419c4de7883e379a6f4c2571841379e30593509b8b08241058b3a8bc7185c0c385e29b2b4f949ad878691334fe411540d387924e02051c0a301a63652051c89901a64e240514da7883e41126bcc079218935be1179301062134b60b88ecc8fff1a4c3ff495f84ae3d3a44cc0d325e1207e9a293e90f2520061b993a68fff18bc3b5866b0ea6136438840d3852e034c01187ff06ce331420b92cf108e416441993b7113237145fd47ff9bce034a36ac417071d178e07e822884b341648ed832a833b123403f40d381a6369c0ce80230bc610d422793d30e0a050c3928cad18b2107469b875f275e0dcc36a8bdd041609643db882b1add1b5621a861908761b3684b945b1a4a4554a2945e3a7a61c1432b4281a0b2476c14043fd8aaa17fa183ce09238a009a0cec0d30046109c9ea844f27a61bbc382938f1bd249241e2819d17a22c0465c8c4d0c4e486c0cf80d90ffa20043ff8803103e1f8441b88ef07820f0c3d183fd07f209f438983070672095408786d502990676069842727aa113c69b93d30d261bbc382938f1bd249241e2820f086e421c37b875f0c32008c0ce820b06e608344968ae9083a096440f882b0f6e0e3c16f8167082a08bc3aa86751af21b3414493cc84b3189c47487fd106a1e8c4b39331077d0836915921a833b083c84393d30dee34dc3498963159a067416f84150eaa469433a419da7a61c145dc841d089e2fb406c83731a6e1d7c0a1819d105642d20cecbb9083a0dcc4b0895f063a23a441a83c1077e01940ce827d224620ec2f1820d0f461c4c3548339050a20543d8802904b250948aa8d2ca2472ee420e875f105242d61c7817517e537a60119123216a0dcc9458de8a71f0fbc9ef4de9841637a457b8ae921661ff2945c1c91bd248ae3ff88371bf142d65e28345177142ce170841d0f6d3ab647d8bd09bf30dcc1e5922a9bd3383496f4da781a6008c69b875f1b4e37a46568ce317ba189c9208c891bf24ebc1b993a31a1e4edc85a810f11d6333441b80b3077e3ab413e8751119e0ce26fcc023195a42cc1f991ae9bd3034c9e98d37086a008c6f486fb25164d3c6fc528b8d26083c21b82e9210e4e3c20a87550cea0a2498490929bf3008c6fc83cd004625cc1a98dd89bd310d46f48437088e0f141f7928aa6872f4447d8b00a517008c4b9835f2621449e20e904492e733145fd8b2912e60dcc0cf93ac9bd334dc3af8de907de4a2a6f4cde9224e37641e6924117722b3420e9342834306849e451d58c5e47529fec3cb071d46860088021032937a60118cc506e637a2893c023224731341a28c7e9bd3008c63a8ca31bd233145fd841d05c2259c10591269b4f034c69b93d51b4e448c21d82e923423eaa9f8d41928b606526d3c0d31b4e4f562139254913718cc10790870c2e226c26c907f20e924e62198938a7a30dcc2209461077d0bee13382faa71f4e3c9e3c43308294ec634c876aa1c7033c87153a7883e1fd48b450b58d86338a84dc3cb07811b56040808505b21b546594daf82e2107c104883d07151d6e84d8d6285f703fc18842e38eb6155c1bf40d381a60b8c174802305f62d1460c841f216a30848d58daf0fe2212496750b584822ea4069802318322d1420f82e9086e46ac6d790b50fdd46ae219870f073e420a84ac705073e1e4a17dc2e301a6008c17d93a7275e42548d58b7317a2106c987c411088146ae20b8441108e212482c87f1261e416449293b708660ba45f6870f210635ec8d58316a12b008c6568b7f17ba4edc47487f121294ebe1e683d319590e361b9838ca75712e405b53a784820b8a1bec37d08294e3e338802506fd492e0108013020926d6010810485f70b8c0698023086e0bec4da8b731676373c13e83731b670f349c393b6936b050c2129359086e0ba401187a7249626e44da8bd1198a189c6e790b5251e0a1c3f7886910e6343c9db8cc1021e23bc3179153100608d490d819b160236cc65c860d01ae4b540b393a7271e42129d3c6ef0e161e3c6f780012733) (ReplayFast.packedGroup 6 0x1525d1c5bb0b7e285256bc4211a512926a3085bd0b622b5c50c834b15e90cbe3d3852d14921c141979423210e3ec494e949f0b422e8a94ec42b026e0ba4a4d929ca93f10ac6df946300e60e8c8a350878c6a0cbca118a490e0a10ac2998135210e1734a20840b062e526e18980490209421e09f8533149210ac1979087026a508c382874b0a2e1cb47309496a90310ac1378dff073a0eb2806c41b043d37ce8069015092e408a197ca490c6a1c14299810f0e5a17546f9832f28f21d2c28b948127aa0314a4b432f8e0a10ac3968619031a50646de879907560c4c17480cb065e01dc16a8e610e963eb26f9ca490c6a1c141088633026a04ec6f9949b027e14cc2ea872d0e96145ca4b8d7f1cc137ce215861928321e6483d8df3075652761288312a937292421586350e0a36f4a3c83c5026a04fc29985d50e5a1d2c28b9497216e2434730834f23222e7c06794998836207410f5497a7aa3eb40258104a92b40347429493892a3a32806c49d09464032a48c6050c063342a47c6050c063252524c52d14914eb63778000949314cc9d68a49085e421ca1187a7021e51f49d3d479121a24dc9d3547d8c3e268c31e5087827604fc10883ed285e1d2c16d82dd218e09ac3339086a533155c94c47cb8f9606b29f4d3e9169a0d3c5a453e986b60d145ae53e38b762e0a5cfc5bb16bd292629693ad0a661e9c087942328f22924486893717fa04fc9d34a49a8f2043c5fe8a49027e2e7c60593e8a79b18143018a9a949351e40878bfd027e51f49f18a4918164f32a3ec90d26d74dac2d9835514a54eb6a3e86350a661754087852d0e921d2c28b948f05ba09ac8aa87a7212e51e49d6548f8a2e1d2c3a4852d0c6a14cc2ea842f0f4e522408493d5291b509485b83611219522e86b846d21f61a641d94ffd9ffa0ae415d8e9a9ffb39f415e8ffca91318646e054878c3e18eaa41c603289951f631a948307d214cc2ea810f0a5a1d243a5851728fa51e408493ada7aa243485b8937284e04fc9d65429a8522a22a41c7a707ed3f9e15182bd1fcd06360c6846ea90324dca13547f885e36f2a3ec42f212e516ca0c9155074e0a0a843d453210e07ea438c871109951e630386050c062e2a390c0510e412fc62d485b317e10e76215839c93cf181430189e6a8ef1814a265475885e51cea278798a8e3102c279418d885a06340258226a10f04d418d8239210d4d463038603145d29265288a49149a18149a8546f841e51b630c85fea8d748342ca546983363672a17c24d285d4eb61ad834f2759519e02a810aa5330de494c546580ae052429f4ba38c7a228482e810f1746188411b54638022003c0a05461a8c2518c1b0834b1905518e543834914dd51865278c0f069e30724eac5bb0b6627529cdc5bb2735517e7c58f5505523d8a6efc0471bbd50be12782d4a7031fc4695536388564d8a8ccc04107693ede0a481471c213986730890c9f6310ac8c882651af648927d6cf7f1c963e347c78f8b1ee21a9c24e897d0cf20af48cc4e61a702518c2d9834914a52c7e2df8b1e9cb701c402180b88ff71fec11a4d9d8c4250bc11a4b1f8b522c7a4bbc0431c150e861d08d9c874707f41d1820285370a6c7308e5b053e0adc4bb4e6185360afc15489769cb7396c1558fac853739847d8829b056625da7d8cfcd053a39fa730cfb71f620a9c73054538316060c70454258b7e16ec56a47218856012c02787209dfb509477e54458b5216cc66c51e78d221a348a383150626011c8f354338b16148aa18c1b50b92165a9f1cc0b27c52e7e605836106b62e7aa14ca710686298a600c0d716992ff65fe8c009c0f0fb47034f59864e0c8c7ac5381869e0d842d98c10a16f16cc2dd8a929dfb2ec45de83451479303621682dd05b609ac91185270bde43e41174c01981a3bf49c08c00981b30ec606835714d92ff65fe90b6a84f16fc2d98aca9a3f099468f4ba3a84e2e8c1a783611741509e51c8a3d069228d25d1cbbd06962e8a4b4c0f712d15096a128bad069e28daa12c34306b628e2a05c5b315ad24de3108936a74f4e9c1ad93f98b66290a9f4d3cd17454f8e51b835514694f567bf8e4b1d7e3e347c5802b0296208a9e6cbb106ae28f29a1c5bf26854eb661e85bd15b94e9e5d985b7176d24362dd890ca7030d041a28a4ca6d716cc5324be58c4218745f285b717e14d6e2d98beaa6a3302c1ad8a34a68716cc58453138bf2149a58fc5b3163d42de85b8a5b06aa292a5fec35b069e0d845fe44a9810a12a2978c5a90b76309285bc3430692292277ec34b0682297a5fbc12f28850e2e20f82090fe220ac3db82211dfa0e2a1dec43b07791ffe338865f0ed50cae19587ff084e2fdc6628c1926b24d425fbc7ff084e0cac05192f1262642dc9c48bf6a6274bc43ff842706564d0c4d6935926262ea496f8c08a6874bc419580a314ae0d6453350b781ea089c85b840b06220c5c02693928fff0cac3ff8cc518324d0c626938926a30d3463f53438ffe33141958ca186b230623ffcca1135a0cac3ff8b3b168a189c9a1938901a62d9a9a1c7ff06562d14978835916ad1ffe9788ca1135a1ffc9a180bf27120f141a68bc50c4e1b149a2d36b27454d0e3ff92f1194226b4214935926270d645dc8c43220b189c06947ff883e32844d68dc506562ea43138373262602fc9c483c51826)))) (q (q (ReplayFast.packedGroup 6 0x41b625192ea897b12f42c381ef20d9419e35582991aa6419c23050878852421aa32c06f058e02e2a30c301221d51760378043058602e2a17c64525ad50b62138226a84b1ab435c82d8a7ab16cc3018d10a74f1c5487a536b8c5a10e42795315833e44041e592ee84c700e4343826282fb07340ac803b02f94a8e18082af25450cfe1d2833ea3bb01b402091dca6274c4c98a8e98a6372024935503d8a3640f23eacd53133e1f5440b5315a02612848165313a6263a8424b9016a627124c24d8e8a902701a4192889706d7204c1b552d580d602da900c02b05464802965c05b0546023289cc6ab2271232e4658d3aa53300f4131527d8c42491631d9237a1e24eda8e9cb23165216c458b49a38c3e268a8d6c01b259545f66148adb010a29628afc5bf0c7943ce0cf8d9ca10f1ea43ca4ffda35a08d20d1c37303453fe62148fe78f52112a7dbc4290f4e113a7d6c63d0bb64b3a730d0f10c79210e17088432779377630e85a90c7136f620f821c8aef18942bb4d858c1a4b5235bc05d0d6d30160178c04812f00e404b490b8d1a242a6b3c41f28b934a609b931a85e31c9c1784407882600043778407062d3036352927c93134c544c44bf18c4e50b21bec21306f925d634689749747187c8798638962706f4a2a4a4f8842087a02ac53b00a9293607c8a74949316cc59c46f983064a621b7c6210c72228482c940484e30454605405584e2015431a9244865f51e4a264271a84601542969479031b1684a2640558f4e1d0c1b7818d08560154197872d0e9635fc29685330e92421c52482050406522c0c58189228e51e413883ab149a066c5278c0d0c5e17b490f8ddd0916164c37c4a4d85ee2fc48578fac94930634299832f0e960dbc5248d7f291929267258ee3029235fc7b18ffd1499215e21e841486df1d0c197836f0e9614cc42b80550e5a2f94296874914920fac6948ba31626144c31785970a4e45e491b4d299c963b8c7c78f8b1efe525c0a48327093a03046b34a49831a0dbc197874917ca487c3a585330e5a30348e983a50ed20c542398fad14920fb47304a49963e292431785950b2e483416c436f8e861d2c0c682f7065e1cb4299836f07d60fb485783391cc22fc67258ee31f1e3d547f3946486df14cc3a5818d065e1cb45f8843f07d2110c857836f174650942898f3f12060c241d0436f9c963b8c7c58f5502920dba5f8c74b031a10ac38283f704ca0b646bd922290af063421587051b7916363178596831b06342c68205031214b4084853329161d2c3a4832f0a2642dc42b4be58be64c4a527cbf117ca1fee3fd863a93ab1884a1b46ed914618ea289cfb71c32052c757418d8e8601540c694270c4214b42998ba30a2651e4084863b114241747db89668a2706342998749065e2c7c317852d13aa10b48af8527091610b469486190dd906362c6832f0a5a14cc3a4874b2916361419785330e961634296948b1ffa293c16d942f0e921cb40c6842d22be144c17892228a2710b428986bf1a51293e7c58e4b1dc63dc42518149149d39ee52985b5141516363a18055065e1cb42c6852d0a661d243a587a71cf506367d693d5031a042273dd21f085e30343b4846d1b7a04247d6890d274e39ec1f68fb7174539ee7db936a8b1b1d2402a832f0a6614b43a587a70a1a144c22d842f1cf60e943c6858d05b2093c35f917d244516363b4846d074e10bc6de81091ff207f403d80070b193fe6217845b2936215c24589d522fa29227f9c6050c0630aa73dc42f181a186473d90d721f60ed4204840f217e488c16c8bfc9cf7042473d83ed10ae2e8c7db93a69cf742bc19c8bfc9cf317ac60646ed9a4a0bcc37640558e8601526e5ce79092a39ea390cff3092e3fe237cc75d09bd1736390846e89bf19d417686f880ab0cbc31a853328de0cbc3198deb0a660cbc319852d1bba137c215870528fe522ca4e852709c21d2c6bf8d7d28c217346e5805506295186a4f9461294737cca494dcb849a09bc6e5549d865e137c3a5853328fe35fc120922306723984a3e547f89be1c141978633085651fc29385ef181a0e94189840b20c1524e74294931d3551fe26f87050a660cbc319852d08561d2ca3f824128f24184205831304ca5272a50d3c511415276730944c9fcf3f9c74d82a51cdd51fe3828619284630348e983a5244651ce16c83f6a287196424744df8e92137a6dcc4210439303621787989347268c31d4a4d94160f4452646bd881210041d745cd8312081226fcdb928fe1d2c16d942f0e8614cc296863304220cbc31a8c0d0482488ca3985270baa17342f784df036a450c35e9216a8e7042416e826b05b650bc3198ddd2446149c2708dcb293a48a26e5c42f0bde13843cc831b075608026c2c10910ad3036217874b05ba36143a18633042218643cc87670756372c6064db9a8fe36e4a3951cda39a149aa4fd425163e483c11f5143885e450aa3fc743065e18cc6f5947f065e18cc29681091bba1cb431a824128e60fb483092290816500c299874b28de527416c920d2446149ca4b85f90b2a2c4aa4ec24d25b609aca2c949b9626215e7b88ebf1dc63e2c7258f8d0946215a8a1d1430f3151ce1208bfca8df1754a2185cca6c300840098106a53b057c0c85087849a52727d8c6190f3134a6a37861908be51ca197c743065d0156082826f26c2) (q (ReplayFast.packedGroup 6 0x3e63828d24804b45a49d08566803f11643908e7e802f005c4a6801f0eda0094a1189f513721ffc9894025802e253481e8633125a007c4fd81a112c5007e00b894d0c5e40f200bc017139e106c8df8017139e106c1f188490fe2087430589f4802f19c432f86670cda005c50080f9078a0a444d581c31372107c1f1818f06e60e3c60a8828802f070c10b8025002e065c07c82911356070c4dc83e30cce007c863837307160fbc3ff897b031e09fc78e445d8f4e1c14a06438b81f20f140e189b9083e0f8c1c5818f071d0e2e41787c1125a070c4dc838b0f4e358c300940c87171c1407c83c5052226ac0e189b9083e08241f1899905c20dcc0c7883d071d063e3b289f481f34f7c338865f0cce19b4500845d08520a444d581c31372085c1f18025002e1cac38a8353069a246c4bd80f913da18341c5892d031e0f8478f438b838626e41f18e1312c650141b983cd071623a222ec291135619b4333865f0ce226649ef834714010a46148843703862954195445b8e0a35ea148c65f002e070c148827912f619b4333801f0ce246e43b787a714021b643628feb05323f22148c437042e0f8c3338025002e19c43b78ecf227e3c620e1c423038625ec1f4913d038625ec2f081c312f6108c1f48445081610244d5866d0cce197c33893df22ca28041a3899883870a5c10b8025002e116c1488191038626ac13f8667003e46e41f18f088387009400f843708ba04b411d8e85038511763338297003e46e44fa892d0b720f8c0128963037a067c7808f03054a0a8c2ea8f0509a638a2148c297003e199c9ff829113560fac338827f0ede0f5c7e7445b870252ca1f1c3e308ba186422d45e187d202fa22dc16707c624b44fa817508b511764e0894c88b736044dc44599b9612742518ff087c711744e783d320f611744e7930b0ee60f8c72981430392116c22c8f5f1ec2391401d805d01161f147a385e1099a277a729c3e308b611641e98fb287c7199c32f80af015a277c4bd86dd0d8e0f8c7b24773a0f607e4333865f08b6116472989b907da25ec3b992cf13bd1dce3338e5313720fb400f91b912f641ec0fc86710b921dcc7ad82a31ca9394e83d946103f2394c4ef52cf8dba1b1c7b98f811f0b125c7264e538702197c33889f50ed61d9422d84591ca64b3c7c254618702199c32f86710b921dcc4fa876b26271d947d352cf892e3de27d9ce451ebe125c7b04761882e1d849674e758f56028a22ec45d20f6199c32f801f002e19c43d3837b1356431c9a7911d017e25ec13c876f03f209fc7d982af1ce9117622e930ba2924c4a22ec45d13da45244a686710cbe199c3368a0113ea05ec4dc93ff13561cac38a85350ce2197c333866d140211644ef86d708c61b0c80c445da292253498580f9133219c432f86670cda28049ff8347135503e622e84590e1e03e4850511d87d602fa83dc16713ea41ec4dc817b2832253283dc45f13be199c32f845b08b2508c88e931307da41eaa18c63128614c4e989894ca6174c2c4dc511d929a117c4ef8167223a4c4ea59930b82f627d288ec0af040941ee2a480af0db2135281ec20f0c3241ea81dcd2b13c742b431e49c193ea05cc496491188be3fa429889c10a6e278c29c836712213fa63d494c89d0b10e49854933886e447222fcfe908b61164742893308bd3a1624894bd1fd1117e22f8e850b7616dc4fa4fe99d0a116c22c8f8909263df277dc6130c951a0e34194609d0b52fc9898e85292a0b447e394931fd201a4a5f931329720a5c22c90172076533ca6688071df6419444b903c9fd352fc7429313292a0b2c7f454bfa97e5252a67c30108c153361809066a92b52547c554cb8bd608aaa5cd49529721d1c3a49038a9735254a5c8f8aa92b524c24a84591ee1524e22d8f7ea627116c7bf84910cce197c36e8459201f3e2c24a8f709d0b116422d8e851be61244333865f0dae116422d8e851be61d2c9894df39be6126c25284a1201d3a1674294cb0e965254a4954cb88b2116c989549588b61164a668e8789261264743549388b61164a494e858cbe199c2488e8508b2116ca4a86d71d353a1632f86670922116c742849329953a1622c845b0922199c32f8e831d0a126436b8e86a99b3a0c747c49f1d1d532e24f86d71d1d53263089376a98f3dc47bf84971c953a7e28d8e9e8ff718843fd54c587763daaa61c43b20c1117e22e845f0c86530632385fea97f1244a5ec6670cbe1d2c36b54bb82e63c42a5cc4910cce197c36b54b78492092c3db534b81ae4d2a3b6c6670ce21db2a5ac7f310fe1592a59c91b004626e26d0c6491b421904322907aa963158423452a38d064a8a331c6590cc61c42a57c06f11a552b60a28088a9530164a5454ab8cfe1b22a54c02f03a20acc047512580b648048928036a94f3d141578e4aa94b18b4325549f9c9605247714f17808a41a201bc681006d15c67c385711e653c36a4e8f0d0ab63c5aa4ec55f0aba3de2a4bc683292d462e0d6918b0901526ea4d8c370d86309aa4dc6c50d8e33ca233c03d08cd421e3089086a92f0c04156910ea91b131c96d548b80b60a8c29f446583f202ea01bc03708c9027e2b7809ea8ff017401681d7011d024e0498d4aa58b013496253238d5a4c8aa37c7470db54bae02c81d120d9478e8f1808ea5cb0134972453f8e6214fa232c4e508c9) (ReplayFast.packedGroup 6 0x491c403885311661b2439a8fa11f5623fc7bd803d06ee09843b291c18f163e9a89ccd411dd900d6355829902aa054c7648eed05fe00d46a987d520ce20542718f7b21aa34d444f8f9a813f027c78c885d250e201c7c98f47227215bc8e0409f8bee217c04f9138a9cb0a64a7282d3076e3e4c612c59b0ae23092a72d4c51e65538e28b8338a9c345540a8945b021152c63be8f92a95f1df47b554818c1605ec2b34fb1886a3ec2a2cc68d0d161e4294fc3a5253d45ee250917aa55b010c95653d18c9213342e94e9b8d8e021c2db8e9aa6db084c89f8406a5d70f743385117882e445a7e7c60b1f9d4b9601d94b09d0f126c7435201857e4baa83dc05b2401068e1e581a28f5f016c9b6425184a21eba269c4d320f54a6616394ae8dfb07a497243898d124a62131c38904c508ce313823289b71bf426d453d81f614f283ac21120e930361528c0ca22f0f1c9e84d6f886235ba0c5c18b2901173668385cc89bf1c7426f428f88660a3a1ccc20f073135de01a8d7691530acc45449758d1625d27f9c3ed222d301e30386031fe62d0c2968c33209e0d7c60346718ce218e29b8c4330e1e4dc27a4cf4908813d66a2c896684eb00d413a910e9dd33d6477454df80ca225c7d154dd8c1a5262a6dc7151f4953663d593d2a9af0f1c1b986d4a78b4f1442347c38c421f0c6da54d58c1a442ca69c61f286d116e219845a9dd33b6c1928ee8a9a3107c49243a7874e0fcaa64c5c7036a510c28b859aa98f106c306821c8d7b1e2c35e532b8c16063a7a4c84720ba41649954ec39e923b0c75ac30306023ad26b4c2ff1ad14b0e0d592c2a703106c9c0532b92ce4caca0254c381aa08623e0c5b526250ffe3e083fe845318641144ef3864e0c9477947f78fee4d4aa5fc41d041652f631382e127ed52ee2da94baa1b34364a6351cda1be47326c3c19b26f9094e20f8d8684a3083c1288253086a10520a2c1451cad3d2618182ff1e9152e67a082991ea1426e1b9909aa967029c13382d4a95b0cec6f78334a92b42bc500549380462a5a741ce871d0551ee00c800f020951d621c8ff8a0d706ac1e6906aa587169c9614935926a08d238fc2c30e3d51be30680d72931518627585e50ac951661939404a8a704bc9145451887604b411d40178876005a69fc4270c263cdc69f822aa89f1d942b3543ba0a2235a69fd36b269a34fa6dac6211b6904063878100913710e444d54038906163204cc2e9066a421404c8310826f0ba407581372805503637f863a831f106c0c747ed83ca1fb422053c188c613a200bc62d233e005c27953bb8c22192a977d2ef04694ec62178794a743106c1f29381903a35aa012c60b02f600929bac0a9013a009a9b6c2a3112d4d7e18180e4a69b03140238016a62b4184200822c829f01ac0a791e08f5f1844316843504563cdca2d919f09e6031400b46b58d6a1e5c373819888cf00e485890d50f5e119a480c057120144b66a0912d267100ae02b802b29594c4e3018638a6171a2ca37515582a24552984c04b02d211d4831c6990f31005e00b906289bf005c26f52cf802e51d2937c01728a5377e00b8dde860f005c183431b802e0c6a87ec01721f9469e00b93088e3b005c38e453d802e14f2701c0171c05382600b8e088267005c0994989802e26226f7c0171bdd343600b8d0ca2ff005ca2c5177802e51428a0c017289d44fe00b93ba9aeb005c6ba5133802e45020ccc017033119d600b8674804f005c01350cb80b60acc01790cb07b2023a865c67f24de1f1a1c5c42307151f2e02c81cb02b21f2c865512f82a6382a4d0c9a1262d436686c8e490926391a86cc4a109363dba865c02f00b2023a2fbc15b03ce01042fb5093a1b2440a83fcc4b16e2038465b507b80de0b2c8f8505f8d4652aa81ec7350d0200f4180947a9fe3055495a48f7828e23da7f6c04100da079c05b4feb82be41fc200822a93ab106c30389d5043d3f3e0b9821a9f9b005c18b8313018a432a1d6c40f080a0eb247bc2b105fe23da7abc01701e2469a6c4c16927621e6204cc0170d2e37ba003c0170132001a001cd89000644826d0c01322ed279e070913293b3276472682a31ead276615e82a51c8524460c493c088bf0fe422040179222005c4f38da10b42117c2d989d89f932fc44504fad882e3eb26d0c91128fa005a4f3cda10a5224444f380169f67213c78fc41b237d21de43f88769e3b180c4fd4f058c06168e2d18d110dff1bfc45045db87ca181c68885db11ad3c0e303944c9e03105c1ed84409d9f10ec9a64e7f98160c9c5d14e538c62246a44ec2b3113938a67248e510caa38626e5c8a10c79371e30f93bc9b4324444d18016940310dc849432d9eb63e8c1968eec93f716cca2649f58b7e51324f6c4211ad5277e903829d056e3fb24e7cf8f1efe3b8c32a8f54855b45fc15682b105323f324e0d4a126d926e61058dc6935704c419c499983f207b42cd497b8c3e50f24b1c3e5293124466d08910929b1c4c87a492da6be071a48dc12d298520f61f7876c905f000439a8d988fff059c067821a8f3705cc6c247738c3e1e6a3b6c42708891c86a1d91688e0735ac0b9912e8ce3176c220466da702228a333c5cf1f29197e3f88d6a889f1c0c9e943e382ea4c521c5d05f088d03e630c843527a6113c07c429188661c143c941c388664dd20c7c81d0439))) (q (ReplayFast.packedGroup 6 0x1743648303829622dc76487cd263e48247c94299800619ba146c0b11f4200ac7cd80a51e9a000c7768f1922960b047b58299057a127435188b928fd09d67b58779023b47047d540b180563e6c0528f4d00a234f47c987770efa3e9c7b582c1253d02960018eed00563e6c78c8039014a04747d080b1116a43546b081691d9102c672a8f9b0562145c7c380b10e66298208ece551f360ac401c87350d06435445a87750163127482f40a5803a3d6c7cd82b10cfe0114052880b21aa22fc45a88ff1f421cd418080b11f0e1a8c13a94ab1ed61244163912e81633e84022852509663e8c8e584e308dd02961588d61113e1a0c76482f71f4214248c140038162000c2628e54800702c424880031e9a00ac7cd8057029235b405289211d9102c60018f4d003a3d6c0158f9b05623c6401c80b1063a0c9c7d1811d1f421cd434190d5116a0a3472a814901490a360158f9b22563dac13a8f872442027a13ac6a32956126419940a580563e6c0018f4d05623c6401c8683101e1f3439a801d1eb624040528d57094a3ccc7c38d431f2504760018f4d003a3d6c0158f9b1e3200e405883271f461ae418e82b10cfe1a548e18ec9028e030c17f827509c611c400790c6816302c472a8057029204747d091c31d9223dc6b68733093a3e8c28a8f86823b0ac439a86830602238a058c045023a02c4764411d856219fc0a380c311ee0bfc13a873509c647dc7d040b1808a00747ad82b123863e8439a86830602202c412836d028611cca3286990a7d000e78c869d000600cc0168ec91caa1314239400380563e6c0018e5501620b0c03790af23723e1c35c80631f460474248920b1bee218476491f9131e34ec7d0411da1ae14bca2e40b18006395434e802b1f363d6c6a088150fa6131447f90d708e63e842718ec9028e030c9af40038d3a01440158f9b1e32052415e80b103ae072c7b58f3300063d6c6a088190f9a31a4965400385824b8403c828d23723e1c18e869f093a000a058c2bd225a3d6c96d80b11f0e42bc25782c101c752bc7c940b1a5b6124415e93390f8a3d1c02b920a80573c640588eed06063e1c0158f5b003a12c47a6402ba51239540a4802d00ae0da4258804b1e9a3b2415782ff018600ac08e831d120e0b247b586531ab6202499c402b818600b43ed87dd0fa643543e480e304b605c4015430381623bb478c92d309863b2401983031eb612fc69a90d71caa3d343a788271f2512fe1818f5b25a63b24061814709861a3c27184ff1f424d7c3e887d7118a203c69d8fa326460a5c162825f1e990c0e9698ec90186051c261868f0d5600747a684bf21ae3e84271830326be1f543e88297118a4c8c69d8fa281633c646a8807300d601dc03a8f331caa3e1c7ad801d1e9a00b415180b122dd35466a88f4d1d6a45bea468f9288cb11947b54eb59aa23d342588eb51f0d12c625892da9d6b35447a68eb51caa49dc7ad82a31e320764016805b0936468a75ac4cb25b5354678c801d1eb64b4c28b84c31d923e1c3a78f93104e39541658045225d209e17f8039055e052c0ec805d093635cc04480151f4e1f1c7d090d50e8e356c4858f6a8e9f0bfc01c91b71caa0abc0a5805d104e0b247b586530e9d24860b48fa08ca707740eb8f9311923c6229fc09f1ed50cce7c9918d013f1de47d3403583ce3c6200ec09f1caa00d47c3801d1ef64a247cd867f0a2a23fc7d18fa10e660c043728d511dda35048b78814853314947c3401d803a3544776401d807a00d47c3809f1caa01c414c825504fa0c8c030853f1d9200fc3298143097214547d186a9112e205440b90d523f21a0c2308fa105ee0d7c28289211f360ccc00e8f9292431a2c3a3925f0e21194e01e809f1caa14fc764803f00c200d47c382990a2a05547d186a9112e205486a868308c23e8417b8505020e0304490453f80c200d47c382990a7e4cea04fc09f1ef600bc01a8f870ca619ba6afc8e706ed027e02d80351f0e0a6404f8f9b0d4a357c44b8d411f4614947764d5f805e205483290d5250e358434184911d92470c7d04d51806a1dd628b8f868cdf145c7764653864600d47c382990eea1a0c7d086530cde3e6a329c05b05321a94251865320ca4a1a337c0350cde3e1a3bac05b0a7f201c832889706ed027e01a8f870a2e3bb414c92d31d92027c1bbc5151f45027e35492a8806b0a640348377013e00d472a849709363dec7c992d31d920bfc0a587751f4614fc0488fa0806b027c24883770d5601a414c8d511ef600f434484931f2600d41db8f6b1abe205486a92a50d0611849358ec91f420bdc7d387470a0a198c9604d5f912e354c7d1851b1dd9354604f8491245e0dda530c51b1f45027e1bb86ab00d20a6412a8d511caa00d4268809f1ef623fc9698fa1062a3b2475a825f14c2201c8328897050a3e8c1a9874118c5027e1bb8d511caa134401a84770532539404f8f6b05a607b405e4d51805e3544764814b1abd3546017837705324b4c7bd8689248e1f1440388531202443c6a88eed05ee138ca7043779f36499c1bb927f1ac1499e7cd86ab0532095413e8491093a125424c8e551ef63e4c01a8377008a0ccc6b0806b100e3bb48328d5286ef3e6c7648377092212549338f7a86ef1aac034829906ee39549239287805e19fc3e2880711660234887835f0d910dde33f86ab0532) (q (ReplayFast.packedGroup 6 0x38246f140a582923bb2045c015016101f689d8f8680b33d6c7d1832d25750146052801580063dec3598015052e0b2c16282c91caa3d347b5803100a2124424b84a11f0e3e4c46385171e663bb40e893390f8e4354935833325823e9a028c0511e32000c7bd8015058a3d3434482cb1caa0b247b58297049e01647c3805d1aee3b2404587c721aa01f2045c0031ef600c448094a9056901f60018f7b002a0b147a686890596395402c8f8700ba35dc764803105923dac14b949708c23e8417b850523ca53847d188ab1dd901660018f7b002a0b2c72a803105923dac1628f4d052e01643e390d5292e49ac08e8fa080b3000c7bd801505963954018829700af2404337405180063dec00a82cb1caa00c41648f6b058a3d3414b81d700b2203c3e693391dda1dd4016c49728fd005603e8f4d00ae01440168e5500063dec00a8f19007605241578eed0a2e3e1c24b805d254622742fe8fa11ed63e9c3a3890a80fb015c0168e5502923bb403a927680b30acc42e405780a200b472a80031ef6005478c803b00b23bb402b807d10b61f3c99c808b055e125c2508f4d1f0e25ac7c9407d80b201440168e55002a3c6435980031ef601f47d0930b053e12442668f6b040a22a415c8a0b1e9a19340ab407d805a395402c8eed00ae014400a8f190d66000c7bd8681262e3e4c26691811f4e352c6b984971e9a3e1c03e927680b301440168e5500063dec00a8f19007601d428b8f87092e017404587c72162352c7d380591f424a8c93b8f4c80b31a344c14051805a395400a8f1903ae072c7b590ed1e6500b600a8f190d664a4c7a6802d1d92014477684d126163e8418280031ef6139401d899f0fae203c8c082631f4d01460168ec900063dec9498f4d0d121acc00a8f1922963e8c268930b1f42139445888c110b246049728fa6805b01bc2688970802b00b435980031ef6016472a8031002a124426684b71f263e1c2b8805d21da01e47b59277057207747a6917b011e3e9c3e3868d21aa0ccc36c401580b23954016856f0d66000c7bd930b1a663e847c38497002a3e4c8c08fa701c63ccc0288f4d258e49dc7b580750572097c776405180063dec01881eb1ed64ae402890a3066507aea5482b32635038e00a8f93005a15bc0f593d11f55005602c8e5500063dec016856f1a663e1c24b86b326163e84127857121da01e47b5927705320ae40ee8f4d1dda00540714059805a15bc26984d121d63e4c8ee8570805b00b49638f4d00b23954268929880b3000c7bd803d21da3ccc02c805110b61f3c3dd833325723e4c25081d3055e023a199c0031ef61d1c7d082af299d0146028874b1f5501460018f7b2572014214fc0031ef61d1c4c3805192163e4c6a68fa6805b0144776802d2522395414ccf6b05720a648578f8685331acc9858fa104bf000c7bd8497006224043e387c521aa3d1ca6791bd1e9a4c947d14051805a4a4472a8f6b0d66000c7bd8075229649dc7d182b91e9a145c9858f871f42125c02e86a7299e444423f402d805a12dc7c3402da522395402e84911ed6000c7bd84cd1f2611ec42f886721621f3c6a68c051f4e4c047a6400380a239540168f9b000646dc7ad4003800600b47cd80511caa132c12f91dd1e6600747a692c72989097e0168f9b00a2395404fc2d1060500b60288e55098a00b2028c0511f36027c7a684c325b5027e00180511f361a3c027809f25923e1a04fc2af000601447cd88c91f26126c02e8477005e027c799857103a6478a04fc01d1eb6000c0288f9b11923e4c8768f6b013e3e9c26192d0813f1a1c0178c05070a0acc9864051800600b402885ad1f4e13041464051805a124400184c10a0213fc7c98ec91f4201447a682b7002a07240e9829f1e65014602882991eb50146016849100061a941558051013e1f1c3e290d51e8e0ccc26084ad0a0213fc7c98f871d923e84375825f1e661bf47a64333a5ee0c0a04fc09f060700747a6429f82b6013c28084fd1ed2043204fc02d092241ec764850125ed014601684911ed61b040408003053e3b2404f802d092201447c3805d1ada0a647a6409f9eb60b6c8658f4d2602027a15acf33269a3bb214fc2b51ed50a66001869d053e0a647b542b5800614042d6809e85330a64a58429f85824b1214cc4c10059038e9a68ec880a312b4016c00325a23e9c3bc802d1ed6014400192d11f4e19ec02780e3053200747ad82c71caa00bc87d93b909c63e8434187350602202c86a88bf116a1bd432886c88533038c05280031b3e0b1c14f8e5481c7000c6cf80e31caa00747ad8299053f129424e8f931f0e46a4699857b119a43ea14cc01d1eb6093c028800325a23e9c0278299053e43ec8eb93b91846196432d85d50c1e1d949678c16853f000c968828d1f4d0a660fb828d8eee3e4a071c0032532029600e8f5a80a3000c14b80511ed602947a682b7053e395494c8f5a814b1a749624051856a00b696d8f4c80570a5c15d8464800702947a6869d000613240158f9b00063e4c0528f4d00a2113401640b1a2763d6a028c0e31f3500b63bb8fa68007000c77687751caa00ac7cd849d01623d6c02d82bd1e3200b40528f4d00a23e8439a893b0606208a028c05100563e6c69e8f930eee0472058c02b1f360af478c802d014a3d340588fa10cf21cd41468fa30d420a647c3849d1046) (ReplayFast.packedGroup 6 0x3e1c28a8fa30922016403880351ed600ac7a6873300a2205440b88bd23f21de47d58fa70f163e8437288b11d9225c416191b31eb5014600a8f9b00063dec00e84a31caa12547c3802b1e9a145424f8f9300a2161c79994df1eb61afc38f4051802a3e6c0018f7b003a12547c384911a663d6c28b9138805700d47b5801d0922000c7bd80151f3612547c3849f1f26128c72a84511b3e091401e805103de07d47998f1902b2440c1c18807101a1f8c1dd817d1eb6085c69985170a1a3bb496b802b00be3b243d6803f02aa140c060810480a3007424880031ef600547cd84951f0e128c72a80711fe23b24015c0151f36000c7bd801d092a3e1c28a8fa30cfa1ccc0154035802a3e6c0018f7b003a128c72a84951f0e14547d18071093e3e4c248867d03f23fc4764873326923d34015d2a505fe202c41289a70cdd00760018f7b006a3954018802b002a3e6c00e88b3116e3d1c3e689011dda146c28b8fa31f0e1a844be4037a99613ca00ec02b002a3e6c0018f7b24063e8c28d80151f3600dc7c9801d096a3e1c35180031ef600d472a803100564bec7764037805600547cd80031ef6480c7d18015000600d400e85a10a2a135201ac01d002a3e6c01a86a309723e1a01ac01d002a3e6c01a87351f423eac2678f930eee470201ac02b00063dec00a8f9b0cfa1b240018f7b002a3e6c33e88b5216222cc7a3802b003a133c25c8f931f0e1ddc6aa86eb1f4e3c6479981e70bee056c8678f4c805700547cd82bd05620aec72a8f4d1ed611347d380151f360074267828c803b00d47c3805900063dec00a8f9b0cfa014400e8e55011a3e9c01590b101263e8401b8ec9013e1b2445b87cd0062015a04fc0151f360a5c15f82b71ed60cfc7a64093823a023600a8f9b003a39540018f7b005642c46a687791a963e4c7b58fab1e3219240fb85d480b300547cd86a106ed014600a8f9b006a3e1c28a87331f4500d600a8f9b0d46000c7bd801d1caa00c401590b105ce138c15e86b71f2600d490e872d1f561924990854c806b1a8c02e88b3116e3d1c3e68e0f20da15bc3f3402b916a217c3e380031ef6007472a8031002a3e6c15e920312023e8c77685251f0e1adc02e86a31f2611fc836856f0392174c3248faa803b000c7bd80151f3600747ad80511f0e1a8c015803500b2023442f88b524063e8c8a58fab1dda192403192a708fd02360018f7b006a00747ad806f00b247c478c802b002a3e6c33e88bd216243546a58fa7011a3dac0fc844d15aa119c7a6408d80de000c7bd80151f3619f48818f4d1f56010c34d827723720bdc35c8fa30f161ccc8f58fa080b300747ad80511f0e00547cd86a300063dec1618f4d207a3e841638274806b00547cd801d1eb63e4c01a82c7295d00d67c98035005600547cd8051184a4a54a57402b802a3e6c01582b11e9900ae14b8051003a3d6c03780151f36000c02182bb00563dac7c9844d252a4a642b88f0d0b3633aa028c01d1eb601bc00a8f9b00a2016403ec2b10056010c7a64059803a3d6c857801d1eb60b0c7a680591d920b1c7b5805100de00547cd80031ef614540aa8fa323c2480c8498f1880b300547cd8d5906ed01467c98051003a3d6c1638f6b002a1df47cd4051803a42bc7ad4035802a3e6c0018f7b007e01040218ec91e323d342ae8d68803b00547cd82a5003a3e1c01a92051dd900d600a8f9b00063dec33e801d1f0e3814530401d806a0074776403580063dec00a8f9b0cfa01846af401d80e200747a68043002a3e6c0018f7b0cfa14947d188e72406019445a8f33216212f47c981531aaa00d405b402d8cd61c4200ac0151eb60c0c02c86ad1f4600b472a807d25363e1c021805109a244bc36f8eed0e8e46f44658fa080b300b472a807d25363e1c02880151eb6000c7bd8059258e11340468f1880b301647b5408d81263e9a02cc02d1caa01f494d8f870d22014400a8f5b0db23eac39f8fa30542206a028c07d005a39540018f7b092201647c984931f0e1ac40288f4d0d22396c29d86da80fb00b472a8015013e3d6a02cc07d00a23d3400a802d1caa3d6c7b5918700b101f600a8f5b060600b472a83b70286124416981f9002a3d6c3488043230e12ec36e80bb1e663e1c356806b1f463bb408f89871f4100b600a8f5b00063dec0168f6b00fa125c2508f871f2600747a68691133501f600a8f5b054600b47b580031ef600547ad807d01623c640718f4d059e023402d89a10d020292071c05b0d120a744d040b1805a3dac00a8f5b258e0c0a052d2511f41023600a8f5b05463e8c03e802d1ed600547ad805b00a23d349638f1924121f1483287ae80fb00547ad830300fa3ccc0168f6b002a3d6c02d80031ef600c496382cf1e32072c151808f0f8e1f1485890651a961ebc7d38fa3067e494476491251f4101f60168f6b002a3d6c03e80511e9a1a4416787af1f46022e3a0911480fb3e4c4638f87002a446c7ad402d802a3d6c02d80031ef600c4153808b005a20643e6886518ba023c7c981d11e66231c03e408b80063dec00a8f5b092e12847c38f93118e01661dd8f32805b00547ad805b054e022c0168f870a2a0162045c02d1f0e00547ad85250f5e3e8a016c0511e9a093400a8f5b054e016c0018f7b00620eec6a78f33063a022c43387cf005a023c0468f190392050c026815b014a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fe44f689050f5224e2326c4ff0952245425385c711ea05cc10b860f08a2114c9b585870b1206e480891311e45129e253864d0962251a326c4a90c1e13fc2d0845108ae1154309933d2476033c0b38539122a150630484eb10ee1592005c45108a6002a253c4a90c9a22044378651094e14e448944a78c1e12a427f85a10a62114422993d7121e129c36185411239194625486508c9b12a43268651928a150c47c464d8952183c32689e527ae2452326c60f0c2648ec0b384ff0b42114432844a98c1e13fc2e385a108a214ac329865b13ca249c254886b10fa19343089087128a48ec3af81670859196e329860f09fe171c2d08451096224a4254886b10ea196c4a3933d019e13b43778d388cb7114422a80d70c1a13aa329c52b0a62274c4eb84b18c12183c27f85a108a2115c22a8d39210e1bbc3af84b08c9b182c30784ff0b42114422b864d0ac51946216864d8ebe421a307c4ff000a271c29889bf0b42114422b845308aa183c4a9820b0a6e274431386c3094e21a444986090a56270a307c4ff042218a400185890afa48c432285fd8a2217fa27fc5e9000a13fc29b89d089ff1cb42f480050a6226fc36184ff0b6e271a2f4c629099113fe228845309fd142642288da899318443d4864a801314dc4fe40058a56142426480090a56251420d8005048226942c2c3d31b361102264c0090a561614264941902ce1b0c228845708a627942db84a710d221ac82c887d21ca15922e9c87108591616284904f0b0a2674a0d835b123916ae3b2842c8b0b1e942274509801214dc4f744c98a62002426444fd83a248c2002c009000a2562264c52b13a512de2d584bc8013002429884b70ba5005e218904d01d608ac07d8016896f16142f4862d0a12002426484fd0f4a12f44fe9443036a1ecc2fe894f096e14e448e45fda12e516c062826289fb18b428493ba899317a426485090bd2138c2988451283243ec7b844c98a120024271853109fa152c26484b7123e114404285f79ee249c472545e98bd216dc29880090ba714dc4f045858ba616142f4c0090a6e27da2c2c58508aa115c2f4820b0c12189c44988470a6216dc2dc8de5124650744d745e98a6217da2c2c5310bd217f42c282090c12115c22a862711261fbc88585b7121d17f629885fc8bd3152c2f445fd8b6e250a2fbc5b712ad17a600485310b6e27822e9c5090012138c298845108ae115429b89f712ca1824105862711261fbc43d85630ebe174c4a791691a5626ec4ce85cd1ee1174e228860908ae1154105889310f645242b24585896e23f22bcc37725fd12a62288453095113f627e894e8ae7189c44945098a1215c62e384be8ad311bc236800f228514fe2368d070d321e42264c4c911f1142629885d108a2114c284853d9ede1614001450989c614c4236865d0cb201f227ec92f098627da004c0090c1213f227fcf711f1646c47bf44fd8a720d9c48a40098012189c272c20b06ee23a49db44b189d221dc2b1400989620024272824106a224f2272c4b104a210ec272835106ba2602272c4b104a210ec9ce835106ce242226fc18104c512c6258836711f9134e0ba87ec89630024498939d06ba2542005c6c3094d002625b80090a7223f2004c4b70a7209041a88908800b0014313820b0a62114422b845308aa00244a189470c12210444988ef10d221cca0284e90e5e16dc25340098c1a082c22b84551082224c477887309625012002c20b00160024002845708aa251420d84d30c4e2104449883f11de1fbc3fe93bd06ce0d7410f823723f60392269c60b13c9132e3098431209a0acc11540258eca0092261c45108ae130a264c45108ae245447a84c38c1605cca5a8dac897f1dc400144bd88ae114c25dd3c90c464aca25cc5ed0b1912de2288455221618349a544b188a2115439884e8895f0f9446b44ad88ae114c2bc447f8416115c22a85e9100a08d2239c60908cf14ac4f4446582d23df2216c5690bb215b21ddc13304850ede82e90591eb10e1615f90ad29a10e0e6b1928121350dde22a8457107d0db62ec85d70ae50da620b8171103a0862199c4350c321b32196c24d00690c6e1e983d9079a2bea183c6110f310c160c0829c86070114265922c85ff18cc26c861703ae0b9e1078feb0bfd0b16213889a857f1814a4342bd886a522215dd49319650ae6218822c856f0adc15c8ab302f62c4215cc17102ea2e1215bcb6d15fa05cc65842b585864ab2058c0b126d90ace058934c856302c49ba42af81621ad200bc0b1002d0a9e0588d3e853f02c47e6429d81623d5a14cc0b109bd0a3605892ce84ef02c493742758162377a131c0b1060d097e058831a849f02c487e424d8162469a122c0b10e3907d6058853c83d702c483a41dd8162380a0ebc0b11c1104ce058813283a302c48bf4199816245da0bec0b122810516058913e823f02c4686411d81620662071c0b10ce9009e05880268177189c9f640b18cd219cc03e40a5885a25a204fc6050ff5024e07b86170c6604bc98a408d93be481c7da82ab1f9501f63b7800280bf4f0c8288f1e80b310ec9e3405784d235ea028ceef028a3b2a01ac2871d9900ae30a8798803b056402f87ac802b017c06187b4800700ac00a8f9b00063dec00e84a31caa12547c38071093e3e4c248807c805700547cd80031ef600742518e55092a) (ReplayFast.packedGroup 6 0x5a44b08d3113f2169c2534169800a002430581690fde45a44db83eb27fe26a4104845708aa189c42088ef017e501c3d38a0282d30014004820907f625843078d3113f103f62aa875c801300140b4845312c2252c00489f30b72169c49589f92832508c2758167030226dc07e8765096e1392275c169000a00244f985b713ba16e4495845312c2189c4a585a12832508c0b38181136e1d9427284b7209e13ac4cb8203083a0f143cf88e9105641e2272c45108ae0fec2b5445382d200144a5800913e616e42d3892b13f250640da81870302093a1fdc20b0ae50dde21c86310aea3a12139c63103a2090a0b4c169001216cc4a34169801205a4004827306ee12dc1fd845108a6506484b818101da12242808f6e87f7114422984e92832425c7b78181091a03b21bbc00909ca13a422884532832425ca2d818106ee510c062802700ee3dba1bbc61f07f6082c1bb88a3290d139600484350c32114422990972846120c27283fb286215546c48f6e89cb187c27245078d5e13fe23f86d889f7140423944e9886a13a468e85d3045103f60db80fc89d7027407ed09701db03b407e8026897b0a7484b447f8d1a1a2c7d8442d891a16320b4c5bf02d10fee2d9895a84e716a42d989f0844703140fe90e7007e009a0b4c5b31251002625e8223001213ac30f8168844709cc00484eb044615e41fd948312b50fee2a0860311f624a21b6c1210479088e13980090c3e13ac21a83fb02ce10b423f822312d22454827836c89d3013c96893b91f6111fe0b3861f000a114422b845308aa11fc30286371142228c449887509d21bbc7d885ad1bb6463c6eb447f84462792216c3fb02ce002430f8223138d0feea0c84ea84e713ac004861f04e64524111427389d612f400482730c3e05a44e39419212e516c1fd857912b50fee27581810012150425b80ed004e150425b862f09b212347e4863c86db0d6c4c94273801213aca0c861f02ce062411189b304e612dc827899306b61692139c3c707f5088e228845706d905a622884572832059c1b689f0801313ac25e800881ef18c42b1400b906e13fa004c00513f2002c00483d91255002630c800b000a002407b906f136d03de00283dd07be27349c7897880130014501800501ee246401189f308a2506484b945b02ce0604067800913d603b40138169085a21ec317826309b212345f8896082d300144db876513e503de00289f30c32114422b84551a8e265ca0c90972836059c06789eb096e1594378847e801700140b4896100162734139892b0c4e03dc2208f01083226dc4cb8023123203d41148167033e4bba07bc00502d2258421a86190c4e082c22b8455108e224c25b822d000a002c4e689f301ee24640119419136e059c1114273800a27cc00589cd08a25064a1181670b5626da005c005041e1144213800b12561864a0c9097284613ec7b88f6326120fbc0f9904f12f209cca5344fb88a2114c0fb8f611ebe15ec2c085072611002ea0c800502d225840b389f3000a114422b84fb0aca12dc9eb89190046002c4db44fb8c4e21ec112d05d220105a600281690af227320b4c169212d088e22885aa82d3506421f863108a2114c0b48f631efe3dc47ca8005008e0894318820f0f56000c35d859123fe164c3b784fb1f6208f446f870502420af20b4c223044a083c002853d261205a4a0d85071f6224642aa869900461daa29ec45108a614f22e9c1691f6116ae20b87650ba611022d2d41b122915e63188e850872425ca0c8575856613ca2b1c619025e08f498a945b01ce07422a0c45708aa082c310926089e3155c0dc8185246913ae002894b09d60014a26894a89d7180c4a344bba832425c073945b09bd12de00284b713e618244f544b78c0618144f24121824e048401344b1887604cc11d436d8c060db42b244ada832425ca2d80ed09bd0fee22b84550c7219c445083fb112511fe43b84f088e710d430c93090452013c2d684750d2a3ec2233c27f07850db643e9112801705d42d5400988a2115c22a8540800b12dc004862300160824305836d000a16942bc40058c460ddc44480050a62255c9b5819b09590db60048623096e002c305820906ee1ff46c5400b8a56002c0048623000a12dc298845108ae115469c86ef1a0e0db42d289d31b224b321b6c005210e1d7c69c86ef0c4612dc228845708a611542b1887b1102221c30788790aea082c274819b26d62562005c009000a12dc22884530c021824005852b128a48ec84381670ebe10b443d888706d9002e25b8609097614c42d28943282e274a004c005096e11fc0048949096211cc23f8005054e2574105933d019e114422b8455112a21e42758466801312dc305847f0a62276c002845108ae16dc843875f0ac62204437800b001112ee3d48005896e11fc002853108ae114c4df89c90b4a12ea307c45708aa188c449457988ae114c2bc44b788fe27c429884b713ad13fe47593b6896311fc311862712920a9c4ae44a98d861dfa253c45708a61154311888a88ff183c23f89ad095111fe25386510c1a13fc2e384b11252256c313819f08fd12c625886508ae7115c22a85728953129c328860d041212a427f85c70b42114422b8455122a23d4326817311fa15942b9887a8ca3129c254860f09fe171c2d0845108ae14e4489891511ea182c0b98565110a)) (q (ReplayFast.packedGroup 6 0x11e624a849d0bed018e23d913b08f2018c7ae86a71dde4cb47d2451d8a3a4b5a3d6ca2b152645a453e450b95464e9c539446b8aaa1a72047c863011d104e209846b092a3e12235cf8109463922209cf6f1ee61274723431981fe1364219870f21061854850850b08d60c643b584130ea5023e442808f0b4218d43d587ac811f023c431d26312711f2e96d83148ef7084c8dd473b808a013c0fe408fa4c622042418885045e15bc3bd94030aae3e547c4808f07e21f2a09ad4030aaa17ec2f684830b3612441189089119e1dbc5f286af103a04d4054873a8ef7120c2b781b11f2a3e2404783f11eda1dec7d5938b1f51023e24881c9052e02cc72b805d08f6219c3e7808f241200a40cb8f1a8f97080c0ff80a9032d1cee71e8029039218bc2b7873b25ee013c046888b0f9611ec431886722ea1f3c0d6808f02b238da3e5cf251f8a1f2c74c488b9e7a3cec79c911f1c7d2226a3c88890b62187c31d88a111461fc468c8beb17b2442c59c48898c3e18ec4508d19166a2f2c1c28be090b315bc23d806710b1221e56785b517e921ee2ea887a910b18d41f9831b235d220631a854c90f7064c85b87d91e21137626e80ef004d1f663ec8a2f143205c454048798a6642da43bc3f306363d8a438c63510df413c2a64869a1f64bf4113473b8b2e15342ab873a90cb06dc0d888268a7b21f429e4861869e0d9c57c485d8f72188431d88a120ba36d42d98c8490b3000c2c48f348f5b1eb47ca484589121352420c1491c89209e35d909684c70dfc33291b8845f413c13193cd0c6a1c0442085a1216e2094117818727f242dc2d0938b0906166c0cd87fa845f18643b3822f001e436c244809d104e1dba420c263209e20fe9e6944c845f10c40c486f9045d209e32c86af08ea1352412c5b30b7e286226ec4dd004d205e07588169047133416c481d83ae155c291858c877710ec1dd48198aaa166226ed13309b9205e07d81d0901b148c2cf480b81f6099c18a4809886248aa402cbe50b191fe61f6826501365082196c2e9062209a419647ed8aaa45c23bac1b70ee91f9e48684830fa908be11786bb81d61aea3f1c70b0ed51f5e382908484c7098c3eb904f24fa180c30288fb16311f76a48944c8fb745cc2c647d7a846098c82787db0fae180c3028411196d1f5e13186750fad1f6e33a904f29221f5ea0c9097030203ac01381b7091a06343eac62f0b1a17e45f888a1290d0ae621885ed0aae0ae411580fb03291f1603893aa84c71f14131904f284e1f4e2b6944c8f9318144fa47c584c60334318820f0c6a18649f88557037208f4291859f27161c0669b87011f61137e2059279226504ce318843b20c213cc0dc813284c7413c31a867509be1cb43d5854d04c617247ca83670f7316cc5ec456d8c0618145f544df89be15b4a11904f179a2f3c30289fa8f6b172486d456da09e15b46f2884d11064f5415f8bea8adb187c33a904f17b22f5c5ef86030b661d949ee86192832425c23988a30386059c0c080eb10fa15b4013846317aa172415884890e9613523d8c1b727211eb62e4854c8f234fd40ee89328f134ffc84784370cea0ba41079419212e4f1c0c081e903ee4fbc07580270eff12342cd47758362009a3aec605148e28245218dc70b6a51223a7c7650e8f4f0c1e6935c8e7f06c40c081fe837717240dd473b85621352278d133082906ee01382b1283d0336278926d049e075c0dd81d12266033226fc67504c751042049443036a04d413184df28251cd621889108e5f453c9e1471f8c3e50e238ed3c321e2457a1d9c3ad271a0eca37ec26521020c543c58de08cc334940638415005b19849978fb10cba00b237ad15f0ddb43c46e346eb8e720fd236ec01b001e065236dc71317c91b6658f8cff164907ae31992bd03d51b562db87650f11094621d82508ca7194c45945ab87ba16dc23185aa8d9b1fc44248de4882310446f243339a6e3ec439d83328ccf2c7c33345db8b7e176a35dc0fb004d15ae302927c830f50640c3856b212d14f62dc853c8d6f1eaca0b46b58eca05d46b846a3a9420afa34ec70b0df6038a34ac76502ea1b52344c4111e3d1a1e1b983cd12e500de0d78181006d19ee02282048cf3109470946758862476a339c0ed214d19be17487430e92370c189865904f119b60c380fb285919a61e8946e803b099482940178c26005a002c0050039005600280148cb700143d64653800a22ba328c0050f71193600287b08c1f16e4a4045d385a602f22d6cf7d0b4b19247b8458182664cda066c4e1019915ee38987a08aeb0fa46bf457393aa051c49b42b3a8320acc84b456b81d6137a2a0c61908b914f60ba944e89d7212478f44e5887218cc16282bd20c1130e1f28670896f45a4253c7f111464f7222bc63b08ab22b44278de488a71ea49c444518cda238207ec0fd01c50fee7d988ac840302b410040098d3211b2002c0050c3e0024303845708aa515c3764169874a414a002c009000a05a44e683fb125627cc2dc84c287f700140b489cd07f6189c311896113f22fdc83b8919069e26a21fdc00502d2273400483d328761e7a0b4c00513e60014004845108ae182c0b4892b02e60fec48c8023136e45a43f9887f08a50fee004800502d224ac0b9860b08a2115c1fd887b08a716e42b243fb800a0fec4d6896082d3002430580050412) (q (ReplayFast.packedGroup 6 0xa5c0cd863f00da02cc26781bd0aae165492186db0b3118fe294851311b621940d885c90c7e011c0cb48dba2f21a0425ad15b283111e602a80fb096a236c9ef8055084a111421c840b081218d48b2847900d6238c6df4479a34a518c23c81fb2632153246dc05501f64f7c25a862f00aa109407d8445081a102c204863522ca236c46f88e70136220426c88f58c2a1dec26e48e78c5e02dc03894550a9a466c8f448df84ce497225ac05501f64f7c02a842501f6111421c863511be518c8d28073096a238e387854c91bf015407d8425088a102c204863522ca10e420688db00da4d9405381b109ba220246dc62f0a261534281850509f2420a23cc89908f25152466c5550edd0eb61d6908088f325b416d86af08f1232e9db8ac08db7509c3ed86db21912326241859b2806466c5f248c784ca0eca44cd2231131230e244807e913311e435882da88f30b6c23c82d48b130b6c16a869124650cf60a48ede81f70cf402a83ef0c6a175429980fa896b44cc14f40fb867a168402a83ef0c6a17541f4852901f612d4438832e896b18bc22184f30613162400140fb80aa0fbc31a833d0baa14a431784cd096a133c22183e9084a3a1428980fb28f61a0444c92170b3e17ec14c830911830b64a1290c6913351ec14a919b05b242348ea40fb8a2618bc10782b901f622fc18484151182487c44c48c1841e143ca3648bf8c5e0b6445f921f04561b748ad82950b3d22fe8cd94251ce2167a45dd159062121c68d293f0867b01543d3833c90cf0b348a34681a2f251ec433433d867a21c4294947913450cf602a83ef07d221c40c984430c6a153419e8517117622f491e8681056e436449f92db0a020c52340c6811e2122f631784f30372075a45dc62f06310cf631a862f0a9a136402a83e907de22ec841831925d2511c05b872b067922ee340949e9167155c899829890e301542a0805507d20fbc4598870916b378ca0148b3a8b6506415c915b28051a062df86808b0f427c2c3831291572af42da8b9691173e2c1528f5490cf26d40de485da44a518c9cb485985d210949ca909e83b70df407141c5838a38ac72281db1c950dfe74280548477109421c823b03720dfc27847fb8bf60a62292c52529291f9e3fd8bc28f9f403c7bf474384264342340c6350d020d4c8e94721a4460a542cd46f3a8f64ad234bcef321e91a0657a85b115e117be5d093a7175516667aa8f7f240a3b8a260d1a528c606521fdc3170d2e0c4212ec62f04ba105214cc2e30829097617185950b321234862422f8c3e18ec450905d1b6a4e9c5fa41358b92500a047c6070b621c82033c37302e24ff2031c88b1f39015602a893900ce18bc031805507f6023c299890d0b9a18f47be88a10e9a0a440e187670bde0a642458bf117b22f542318bd680cf018c02a83fb011e08c42b786350a6624347ca85d50392510c0da82770a36145c79a8f1b1f4a3e240ac80670d4e462a031c3fb00c62a2c2d9822f1169018e02a8939011e04d4117824100aa0fec2b794791102521c24884831142228c7c4905d0fe2018c42f886721aa1f3c34085c9099e1334260825d117a395c7ce8f7d07ee22ac9be4681a90e228482e8f950f724df40cd87e6826b0fec09a8a6d07f62a3c1179351274d04d602a893902690e262d98cdc826b01540478381045e0bdc440849109063e2409a8f95099e130442c8e571efa217c86a83891e9e09bc0a581491d964514777413580aa2204117947907f618d49a1813510b90156931852d07f601542d087dc80ab498c047870500aa1cb41fd838105ee14cc48685cd1f1a3dc43a587430d023e2c7c786a10dca1bcc45d88c3118a1eec92c88b307123b8c4bb8f44917b2f645998ac50f362f5a232c2f71e9e0c441c48464898f1dec0ee425d87020bdc14b82651e9e0974230867f1efa131c7ce48b98a5242da45bc1ed1cad22d69a8944c91670e0417b829704ca3d141c4825d04b63dc433b802908e9173623686990b9922c62ef93dc8ee741643b9489d8d62166a1fdc89d07f622743039486915f16cc58c489da9422272455d2011ed904d62e481b5026922a659e8db516d12276117889d290e14a4a3c489f8c2a0a3244ec22f273618f2338c5b30ce115ce3038572912b181c3018b7a911712547c444f986260c5c34d84f926d122260bd818e910b33245bb916919491f8e21985ed0aaa1e543f1879688f31a4436b405985d20162047c08f0a5a023c2998895011e14cc23c45878092451223cc22f110a10cc047870528f218bc23c8889121a18f445088a320ba1fc42c3889d11162ccc7068b5c913b2f247068c76911311e41178433011e1c143178889113a161e392845b210a01248a2810506720084270945d032e149ca4f8587215e0b040fd489d8c7a228c3f88fad069e31ec8858b5a911308bc442888888f3023c31a822f110a175423c942728f249f223cc4791f29221604788850a66225611790b7112a2a2c53d8a291137278c8b44895a16e51e468888ad109e379468888ad109e3c7c513487b8c6a21ea449c3f306363db2442c08f0a662214486947c911753446de817b19a122160478d7d045e51e4a2694790b76187c31d88a30fe20d3c6468b9f29a231e2431c1930fb23c6a2fbcbe30b6a2b1a23cc1931e220adc3a58f8b08f23dfc24685171dc6527c0a38ff11d7d) (ReplayFast.packedGroup 6 0x3e943968533247a395c0a58ecb0a2e45647c4807510263d72137c297064e052472b82d3058e3e747ae87330d420dac6a94263a3aa17e4270854d0b92120c09a88550eea4834a59423b8d4e12048ce87ae83b723342cd40fb9ac21a841928dfa819710e445e408d819622ea028c51b00a1022e355848080a3020c02a80bf0116015402883ef0e822a92045c05101060154045808d01f6145439e80bf084a23dc49640fb8116486438989d904c50236028808300aa160c467808d0a2a266405f408da2c6014431a85150a9a172426a84750096144a045c05101064d3c02a4051810601542128051017e08ec1fa808d24a2479c045408d80a208ec04691f5017a14cc26785150106015405f81db008647b407d41db8106015421281da811b144c11d808300aa109405f808d061e0cfc3c9408d8476020c028921928f2023447f944c847708ec3a0805501060144137947b047618d429985151fe2230413482451d0a1a04a2a8751052108ee0418055084a02fc11d86ad059e0a2639582ed1bd908ee13785150c6a1534028947b00aa020c2f0862f04760c3c46084cf0b06233c3f1859484771454028826f28f6015404184250bc202fc3178053051223040248583119e08ec34087e30b3d0a2601f886684df015404180bf0a26109416681dba2a20c42028c0510a820152028c08300a21ab439586e727a501462c1916301061c4c02881db27a60c3c6f786eb055a098e60390f483b7160c8b1808300aa109469b86191ade102c22383990ed501462c1916300aa020c0288d3727a60c3c6f782d707d21daa028c0510b06458c8cb8d3703b609943b541db845234dc8da82d6831b044c0888650829b511c3c9408380aa020c0a6818d045e4ffc21b842504c6280426d82e923560ba438682fb0512076c0ee426380aa020c0a6818d045e4ffc17484250c2a46ac17d862f0a42131a117c93327fe0ba431784d9063218548d5877b050e13720c6c0550106014c0a68635031a077e09e8425281e18bc9ff82e9086e0a649e3878902c21e3c2ff852114020a4c13181b110190636212940f00a64ffc17484370532454c49992970d724c0c007866f026a15320b0c2e9084a161a0a6c055010618d4847824102c2031621b870f05d206346d18425082a031414c848302990636387909f01fe1094174831305e210dc1098007131207743948933113e4fd2062c4151b4603120b0c0550106014c117816109060904847843705d210949e3814d0aaa155c171928b28f2368c1d0870b062252b4126868114020a4c0c6859a829b18bc0ef813d218a167c3ac88cf029a2802029c00100a60976377897e845f020c02a837b110103162ea80c482c3109421b82e9041e1054120908f28b6186484b9419072e1d0c06281610a3a26220b0c62f086e0ba421282990bfe077c09e852103ba058450041df8c5e454c49987291af2471c2cf416186fa053686290890b3d0316317825d05321d640b0876f0916165a041c0830a0603142998529045e043c02a8d310afe109490c85c9029a0fac845942304de102c912947903be0c44a43819b07462284453808120ba1f843f3414da432518c24185c9029a04d42cd85ed0aaa4e2c3b78799090e4e4c79f422f8a0614a429980830b92015469880c5243223240cd85ef10ca08bc0ef826f9eaa0a847b1422f833614a429985c903da527c0efd4790b6608ba041c5030a66020a05ac0b51e7d020e06286db2812020a0a6c2b320b62172041c6db021e140c29480c500aa10940418445087215fc4848905120e0f9a041c5030a5218bc02a83c50886077c484808309e62414a4388a511521ef47aa82a50f0d020e28181df018a0fd402a84430db6043c29482b31bc622f413794791e7e187c31d88a70fc2020c067863f23a2000a041c14d01060d941a58af883bf03141fa805508860f1436d810f0c5e140c0ef84f30aff301c47e41df8a22146c2418491033601cc6f186e3117a09bc47f863d12022284452857f20b21fac3c7878d11f2077c0b3936292033d547bf881b1f1d22a62df89008db7031490c850300aa031445489091d0a120c464819b25421b6ca4f4909899e13344ec490780d6134405a82ac91533a142f7cc070bdd1f9e0a68365069622a406b8c98845f08bc3f349058696523a1f3c90501060f9c2df8e7c920b0d2c4fd8af4920316cca1387c315e917be93e85ee91ff16fca05463f8d164622243c4870d5e166a207c40f02ca44ca281c055018a18fc23c86350f4e15342818a7491fb24dc2f748f995b6371c56848f780860fac4cc82790ee719747c8463f80aa1e9c062863f0c5e18d42a684d911ee149c389919b14ea25c4036859b0b4218f43b988a091ef15343278a748c7f031402a85130f4e140e31786350dbe153426c80ff01de140c280877b004e1234209863f2432276231fcc2906a6303a23cd2ab1a6202f207dd19b0b35031607d80c527be0152062c4790c5e015421280fb088a10e4206840b0812459431f80c524ea1e3c3c585110bfe155434e86cf11ee133c37048f785b6238e4b68002818b4694a3180c522b206ec9f8852928f518fe02a80fb084a1114205840922ca11e424185290c7e23242e484cf099a144c16d829500364fc4a3d4295852a431c35c92168c7f11e402a80fb084a1114205840922ca120c31784910872)))) (q (q (ReplayFast.packedGroup 6 0x53438e8b06829b00640a6416182c2322c1af8c3a82c30d4c1a28c5a829b0d6c1a786a3187d052e6958a5a82370d9c103835b1889032e0a58e44809309ec026804904510316317936880a30b5c16d8043016d006602a801900a24e2205ac43705d210b42c68525252d01ce21b82e9084a0c4c97a841480a3014402a801900e64ffc17484250c5e1364387822f0c2a46ac09e877b053d0146039801900aa1e240288161275a077a028c05126a2006402a894d22a5023e000825d080d01ce00c80550c6a01cc8478051104a031441f407384820062014d2230052163200cc05500e602d488e805100aa02d421280730032112c2059095084a1504382814d1272187c08d83ef038e14cc147840b216e099c18b8639228a51ec45190c70fe21a5c3d68a7314d6023c51240b580e6015400c8425038e02fc20580b50bc21c141378316816b006402a80510a8214cc43d408d8d621652039c0550f4e0062035c0b513b10066028811b00320154046806b243201447ae8d31051201cc24185c904c63e547ce93f905520aac3ea88b71ed901ce85b944c80d7006403992190a5201cc02893cd04c6006402a808d1a62032c2e484830372517c9fc87db129a01aa0dcc42508860fac14c40cb94a6180c0dc40738032014485b8881243201448279351003201cc36f862f00aa023414a823f055a11e472d91e90e262e8a039c0cb00e6413c9a842999206276404e80a903da22cc09a4295911607e44ec42899272032a131c08d0b92120c3178019154a01ac941859480d7120c02a808d1a6201445f2810f00d506e652c8a4b14a628d438a85b306dd06c60c98f1a811b006490c808c82374d4482793cc811b00640288635104a023408d89090ba9046e7aa888b05461b7c2688e4a811b294c301808c819729645258a51015718149d3408d94b2292c73d80838e2a2e8a039ca59274e292a037d12309e101ae49b806a8053488ca35401980aa00649a78055003201442f088630052120c317806f0816202402a80190bc20ae469b94192716456c2cf406f8032071c02a40298032015402880bf269e0fa4014888080d7291c9d38a3880330064294808300320154212807300d601bc22284390e1e36fa039c08300320154212807300ea1c3c9a080cb1b7d01ce00c8055084a01cc22282d508161034132870f2106185431784f881070064294808324460064827805126a2253497c408380e6006402a84250c6a18bc26c844508160bec041808d013623d2046ce850371020e00c80730c5e22642c491e880e70064037c05500a20fbc1f48029a09e21ea00cc01911c600a400c8055052e0144212806f00d644a46df9159011a420444084910166120c9e684c125ee133c28d878b0a163c34480406f805200640418055084a0b5416d88810d9e1444266806f015601cc9c840ab8c5e36fc003869d0f1e0ff2037c4831bc6076c45a40198106006408d9223232e0b0c165924300de442444080ab131618bc90f9217099e473208dc019110202cc1444105a1ae349c189409f88fe1b5a00cc0830c6a220408d80190b92098c46486b91ce1006602a8083084a111420584091102046c8b284830922014404f82950032006c007828b0dba4fc408287d924ea3b547878eb122d60aca04fc05501061094222840b0812046c8b2840d00a200a430f862f0336483403c88db013e431c861942d24ea1ae49a8878f239a16846ce875d1481046e04188810906124414b82d505b6099c13284cd1192166408d81b1040a21940cb411b80a22092041c02900aa109408d82cd010601ac046408382360b1c041805507de00a431a81b90513120c248829700a2133c412859883734d94473411b80aa00a402884250372220408d80750582023208dc3ef07d21304241849110e248943ec8e2b1e1e3ac408d8f08837306e44408491010601541f483ef08860144212863509062324266829905820a5400c86dd05160a248cd857d117e04143ec8ed51e1e3ac4159cdf71e290a2602a84250512485a14cc8c9099a120c3178491052e230c16c80071166167c8cd91d5243e1384013938b0f320c2c1878743045a1f6476a8f0f240a3c2204fca71013e28e20dcc881092201541f483ef00520a5c028848303720b0403c8d49218e506434f87d9056638ac0178f06837301541f788810906124414b8051104a0c242cc40838c6a020c055854c810701541f7802922f2099ca31800f1102120c4648295104500a602a8439084a111402a842506fe18c421c84f3037249e4014829f04220fa414c878f0bf900a63188055087213cc0dc84df005202ac440402980a201542bc8d310c6210e427981b909be00a493c83e9052e020c91190c70d3e220424882b383261f6471591211e1d020e02a8d310c6210e427981b909be099c17682d911021b3c395848309220a5c02884cd104a2402028c05501064e2402842a59b6e0fd2028c08312720142137c70505220cfc829405180aa020c137934f00a23e9490c8f5d064a0a86a4789a284df020c02a8425089610e4028826f1f4a48647ae83250542043c9578e570546301c49b8ba085433bbc0a381491d96395c32780bd2542133c402426f80aa020c212844b08720bdc21f80bf00a23e941378eef234a0fa414b840b05422204248848327e23e24912881b06220b047ae42a1852e) (q (ReplayFast.packedGroup 6 0x2fc9ce84530f521ce41539357267a083c8438d390d2618443158efb0a6246d499a85d109824e2c2c192d9242d01460288aeb04ba2be41a2817c80a334e484386930e221b9c3d4825d00a2536c579405184ba184421487a91a72421c34987110cd61b9c37480510a7204242728ed30e2a2b741af8a0e84bb1ea49b74051a6b20a9c99e820f0c5614e42ff8efb26c237d49fd8558802f005c0288b0f15d62c7412e8abd07a62b5a12ec051161e2bac12e834315f109760288b0f04a22b3c68c884704b901460288ae10a720d7c50940518a720142146c60d201901461ae83671419005e00b8051161e2be41a7817d8a722872028c01700a22c1c1a88af280a3005c0be8051273a13c200bc539002e0a3450e8adb06c22c3a146c0170a720a34509836515a50a361b383631415005e29c808f07f62c745878a1d08660a3430883d328de2af400b8acf251e2c9c68793b70c52043c47488eb11e221d441b884f237e37941fc8b03028e0efc132827d1af62c8c19c86ef0c124e6412643fb8a7211941fd80170a72023c308817d091e2b1468793b7021e23bc25f880326fa066c315864900060cb42868590891f14e417484330a6204141468367142a1b0c00190911ee6118c50c43fb8a720fec232cb0706ce285a1fdc17d00a314c4028432d8b2e166c2aa88cf260d0b461ce839e856b10cc385868d0f310146028853909e1014629c84650c920142146c4330ac5014621982e9020a0a34028947b256a13e486c405188660ba41888665020a13e486c80bd056a0cb416882cd00a10a36047843305d2041430883fb28f64ad486c848f0c56145428685170bfe0ce42aa90af0d3a1e64178828d00ae1daa1fdc43305d20414842831107f61e2c36b856d0a2a145c28590b88adb104c28580bc8ac71c2c02b450b84ca0fcc37044f98e521afca714465960a0d9c50a417d886618443cb817d0c5614e432585a1012216b429884f90a16118c584834f143105f6298861102fa10cc3cb82e9063a10cc3948fa50e663e7436f86b30d620a5c7ae8f891a9e224c40a838104ca4354232417d88661e5c37d879502fa224a292d4a31be63a0a285c50b15e114765588b0902f62bea285ca15069e2c12281cac115e2189c36193a289f32bbc1b38a0e89e313c45778861141d13c61a883531425139627280d901ae2aaa272ca0701c22832147d37d051e259a0f5c43903d5137e0e081d489bb4bb49e440d18236034226dc6350ccd133e30f884d1106238215fc6ff057d130e52f8d2b145107ae30c945b03d6506225ac23f097d124609692f328a1121ea2d84b4847f1c7411d823f1345120620c8417189111e620c8299a78a46fa02ac71d0476187c02a8019142e2b94a1c8ab50af22b2468c829880ab1c7411d8b190c06015438e823b1ca649f456442999142187c11d82988897122c293444787b210741b98175132908ee02a82410ad608ea12ec25d15d505de3bd93f082d705dc0b58014832b0fa49244129a6c20652091c1230252009a112c621044911161aa8c1a81bf037c00a44079c024adc377870b000236ac6db8145025252b2112c22511410f9e3bd802687c74f7455b42458c5e03143a985ff054209142458be48513067c1ec92ee829716d41f1405580aa523c0a5805513ea2bca02ac14b07ce180c58c805507ce51e42bc85bf05120f9c9e6856d07fb50d470643e782960a2400c89f5142e01544578ae50e3e2ad4138831915910e8e85689ec85130a24a47814b00aa26b41448bc115e614d464685bd21e50a261d1860302962c641d1853b0dea0a221d1c53b029627d49d38b1c874316fc2d98ae68737194c364437f8b7e0dfa131c5bb0bed052e0a5839928ed052e29986050c3e18ec4508d19029608eea139476829714d400c814b0b7e08ea0a5c6050c3e18ec45187f10a6a006402a857907ce0e6c0a5826307420d7c1d143e78a6a006402a85790c0a187c31d88a30fe24e9c1f390cd068a2d645758fcf18dd0f9e5198d2b14d10ea6310845087472d247e78c408297052c51243a18742035c06c8b48874323cc512439b94f22da4a1e8c44873316fc2dd93f2847708ec1bfc5b315e908ee2d98b23068e2b9a02ec05d04750dbe1f2869486d31d94307416187b60da208dc1610286046a033c41f00cd0dae1d4839a867f0fb439a4319935a1392185c56f097d0bee21987d685db006425f42e38d0a4b92029c14300a507d618781f485b7127c606417f807205fa159c4330e0a1e62155c01914c50aa62df84c2854729ec0c989e6854310bc0be8794851318143018cf680bf105c3d040558542015402f89a30ada16fc1db8dca80ab0a24151805f24fa2b2430293a7159e0d0c02a8abe8547017c5838ac50c0a4e9c3e18b0f0a76284a14cd3dd16310a5606e828f82b200520a6c6071345017e02f814c8513181411fc6031631053600c814d13461814a14405f8c62158c11f871d00be1a8c55a41b985c206e211fc23f029a1a8c544426f81c2297a11fc6310ac608fc137827b047f08fc5838ae10c0a187c31d88a30fe234ac55880f7029a284a137c7c916f108fe137823f0f922de413dc60713e9015629d805484df1a8c583426395ba34ac556425d883246fa11fd38500a908be0b98ca884531b0c23184aa840f074427941df828a42020dcc42104120dcc3fb414d8d46) (ReplayFast.packedGroup 6 0x10a410793d728322fb40b3802d06e6105416f8bf30b721d9430485e68af713b42bcc3471789156e1eb858689db14bc47d801689d7083463f44e5868e31fa25ec0f7161a23ec5ee4491868e32221fdc34718250f3e2d786d881ef0f3c07b852f19f90f3e1ae80f70a5e319a1dbc5ff0aaa09321d3c42f24ad09260ac81790029037e06f90d281ef10fc271805103920edc932824918ea2fec3d580f7079d092621f84e300a2072493283b706ba2ee43d5824901ef34dc07b94190ee20e9c80543cf973a18340708962876f10fc27188fb00a109265ab938118d9012621a861927b2012209cc0af0271077e9a9817b1b9101460288cd5002e077c5f68249024b049409780f30142055a124ccfd0482319c20c8585192d077e0288cd519fa005c313928f19f20d746339385171e106c1a88c9703be1e8438983b683bf0f1c1e78cb903be30b2113c2e9092106ce095815681eb03d42188227030219d46ba81570a1604ac013405180a206cc124824b04820fec5ee448f85d24214188919502ad0fee31382e90866308467187ab0d8a0f5c9db93a311d61d7c3de87930f0e1c2c66d92850ab6406c8e8902084973084644834d19c5092662c8ce306b230820d9c051002e06cc124824117ba4e145bf93b711d223ac41590ab0b22337c0ef8cad275e169a124c051002e06cc05682490c1e2f72124c051002e189c6718c8903664e145bf8209015a1eaca0388eb106e0b9465683ed04ca1d342c441b3836632246e88249091e338c62c86f1276e23a443a853509d906ce62c834719c5014602881b30642092c9c281b3173a09042bd8bfa864330dc1a48ca28367092c2b183d304820c749c2814303660a541b18ba883670d8c5a241259362514c20581af0366097c0a281248497092c61b835518e90a56105829484970d8c1ae8c088493508c02fc7ab0af1014600b832100a24e1402f824116761834120938516760f4ca4c80cf0262160a02fc433270a082c3d5805f0492092a02fc627046213941e983b703be1c4c02f8b7280a30fec2758bfb20ee51440968d03035e06cc2c193c9097a033c4748051173913ae1fd85f720ee12fa1fdc3fb18ea106427543fb8286082c18e87ab0afe18942f84321802e0c841fd460fa8a604bc0d781b3028a055a1fdc3fb17f62fdc1858d0287f70d445e283ad97ee12fa190c01707f64e14307863f19460c84208828d298e33140678167075918fe105814306a218961e982948c1f2e741a88b6686530ca41df457b883613aa14ac41b11ae2124a5b829489d7189c2bd42958c4e106c30688d7293224d40c7884701ba056482e8015046d077e37c81de8497183430782948493106c124824b0f6e13aa307c41b078a52647a480cf0582438214ac131063a050c1e9862708361834a4c8ef5031e0a5449a45f786ba2ee22bdc3b707a615ea2f8c35d16ad0fee2f8835107f631d22f8c3fb188517be1eb81ab0aee42a423345a786e6336c2ccc41f22cd162616e858905a9165620f8de70eca1fd22c8c57719b51246a28843b025a06bc0d98491028a160a1c6c3c707191636056820283bf0ba40ef45898d6652120cec12b0339161e36287808b0702b40ab41bf8c9a06fa2bfc61920de15e69e9931d1a6d077e3fc81de8adb1a1c66d44ed999a13b42318cda875b09941f683ac8ac70d8c1a88c128a170bac09245038a6a1b7a27cc40b08120fb48b244e596762e6431283d3035636a41fc8934891f31640708b7e88cb15442d3802488bf0924125883a87f70fec644835d19450fee1a3834319c50e5e2318ff4863f1b0c39b4151838617ac382801d2322102c0a89060840f18c4103415da11e0ba421b93c7212e516ca0c815d072e1e4435d42e5879a0b941b9831e876f189c1e98d0f0f3e043c47588f1067220dc427827d08be0efa190c3b70fdd005e1908537002d0c86190801707f61e9c148875f1642150455d853b143602fc01183c510022c021fdc01706420dec1fd8acd06424dec00b43fb95d2005c1fd8b01004614ec50d43fba97e2bda190c321161a005c29d8a1b00462c041ee83fb1bca211c419837320a90fee00b853b1436008c5808b0d08222b32190c0170a76286c586834f15ed02c66c6879e80a31fc41464017802e01440588a1b06420fec57b808f08ca09045664465886e0ba49e3837100462c046e7827d1b650fee00b80b114360d4c5944321802e01440588a1b00462c045948ae9083a0c84566834724a50c860118b0124822bdc0bec437208902c602889ad002e014458d8b29159a05f455d82af15d20c8421b82e91b9e0fec2f880b1105e0a1c15a8d1487f74f1c001875921110c8659482af15d2189c306820b08522bdca0388e911de1fc44018967069a0c8456c82e5160217841f482a685cb107c9fb42afa3fa34aa153c6fd0ffe231a0bec017159a005c028938515d22ca41a3835915ee2b6421b928d224e2c02028c01700a239d450d4051802e01445948b0d06ba2ba49c28abb02fa1d3458082e5036105f6586853516522c543618f9d0dae1ab4359835113562bda028c7ab002f005c028845302fa0a9c58e8abd15f234e43778539143a0abc3fe8e0d28ea2b3a157c0d710ea2c8c29884ed08c62c5a153c7a90852184415382af00050a9e02884530a62421c3af87a91ff202fc21c83c529b6140a0bec0510f52))) (q (ReplayFast.packedGroup 6 0x101a0c8c051023206442f080730a7606720c8c00b0232014403981c903221e9c0cec8fb178a2ea41a68bfa83234e14219826507d21bf41d980f303160de40c8418b87d245942059056823301cc0e4800b24ca4e1408c88fb00e5060e12585630641055e29d87aa82332f7459d938117e5014602889ad00e63ab4039800b00a24e1408c83cb02ae10dc1b985851bb209f46e7415780a201cc0ab89ad1d59055e0058051270a01cc4d683cb0232055c2758bc482af107c140820d0fde4cc45f6413183920f3a028c05106ea1394656405180a20dd403983d10261014603983db06ea07241f9805082632dcc9c08cbc80a307240c980511e164b9c5b940738a76002c52684ed002e01cc05f83eb065501ce276801700e60fac005908b081213e421c93ff014249d40c5812b0ee23e843b8813102ae2fec6518d030bde3402098cba90af64d1c09841578d8a0f5c8018731154a401a095c6f9025602540a24131986215dc61a412b81d21be43ba9219033a0512050c4330f1637fc1d783b1061e060c2858027012a06ca039c00b014203cc21984ed002e04ac1748437281e04c485e92970036143c28c815707aa2084039415785d21bbc385878f295a000488c93c6825713b44d680a1019e04ac20784ed135a002c9c28156825702840059385019e04ac5ce8cc506e60f342ca8d008257002c2768017014204ac85d8c0304d20954206840b07de26b407980e9019e4e1418f82e516762f441b983cd0b2a2fca172c715015a371400584330c4e501c47488eb105620dc85587bd072217b42f5928505ca32e465e857719821dd409a88991966167c36184632122466c80c42e587061d941728b94872302b400584330f321d7c1c184bf018a1dd42fc8203026a16842548cb287070dcc1e6839127c21e0a095c9ad00164e14385830f0256103c067815782ae0c7e5b38c7f0a060dcc25e41579b8a0f9c313940711d620dc18f412b87de02b42c440a1801610cc2768017078613b400b812b001649d41f78315078a10cc18b89ad0a6a526c36f80a102ae0e0c207cbfb194633148828c3687071c542bc40a18866028404a844d03da234c3cc85ed081d055e0ab851b1f2d04ae00586ef0e161e3c095431f869a2d141728c188257002c2768017135a0c7c5fd8ca3198a189c1b983cd01a636a461b812b1a050c7e00b84ed00164e1429a831f16ce140c63f8c9106e61b0c1c18c9c863f002c29a89ad097e04ac18f83e7869a2ea218fc715280e23b41a687bf063e309a095c62f0a160fbc05681570b1204ac288826707cd0f56174940f073d0f0ea078131091d0e0e2cc8275a7961b52093c25f0bda17ac279823d0812049c090827502c90dd69c2800a84ff1e9c88e42338c162222110c6cd22d104661068b3a81ef18341c14051832634b4785400b8a76014407b8ce3099a002c08c93ff07d630dc1eb8ca304fe12fc90c8f508233014463a84cd0016508c5ce8421041203dc67193ff19460b841f581c9085227fc0a18297015a415c709840917f64edc68088e911d623bc30587f10f6e42ac3de880306ea15dc68184910a6a33cc44c92db07860ee4119810f0232045c0ab852f019e519c064862f19fa0884293846302f2466c0df8e8887873404679889925b611642db87868017014407b8ce316520f0c0058ca311f62fec48d8e530c36340c2d784dd0aa23402005c591186e2ca41ea819f0016119a1e1c4cd00a203dc6719057251a10e465183d917f64edc0cf88eb11de20dc40183c3064608ca266c051198a133461b80f719c6160c63a841d097e34c45fd862701a605f465144cd81ee0144671858318ea331420e842907de503c70984cd19462fec6e294bc8b0701446628b2918ea107407b8ce30b0e328c17085830b2326b45fd45878346340c729820d17f5160e1b9820b27ce37e22bdd3c9276e30d46988ba88af32f1463f8627268915b61b98c188a070f3463f44bd8b2a32721fdc663249d0abe105862727ed014607b8051055e26b462c42af855e26b402842af80a20904157410b9a6212fa028c05101ee316425e810b27fe310c1f587151772189ca118b57280e432447488ef03361fc44018237021e0fec1a68c0887f702b40fd815702ce14bc067821b0c1a319a085c051189a03dc62c8429097a2ee4085940f227a30241e286c50c4e4e8c3b28c6c821714bc0288c43189a12f45dc8c670c4e1c54a0390c911d2066c3f8810b01a63022085cc4d01ee31641f780ad099a07ec5ab81670c1a36f2028c10b00a212f407b8bdd27fe15e2085c051097a042c9ff857a8217014425e82af07d6042c1fd83d70d8a140c7b2410b897a014415783eb085e508c056905708123fcc297810a892310bc1d782dd05aa1da43b386b32112431c3da86d68217000c68784bf2336043c317853502ae22648ec810a855f03dc2484051897a03dc0288bdd08520d1c5e2940f0b0d014625e82af00a210a421b940f224e3282028c1c901ee0144656941b09cb15b45bf42af855e0d6496f8c1885eb0bd4186904a855f12f42bd83ef099a14bc27290b316ce0abc64b44cd815a0124a0c909705aa0b74182828b08fe01e436b84cd040515ee0e484ed8a5e014225ed3110b0615ec27684bd251a161e1ac8ba88b0713b45e88583167616163438bf28b0713b45668bd107c2107425e857b086e) (q (ReplayFast.packedGroup 6 0x9fc11d40a1846e029407884e304760fac21181310032422c05f8409081613e4050818302560c5a098c4e30476508c30280ab02620c3c69589fb18dd0c3e30294d282630c3ca2640f1814a04c413f80f082af27ec5c540f1814a04c40ab83eb01e214bca3c944d0a6a0c8219ac5b30b7633ba138c5bb18bd03c637c81892802039c078829d0eea02540fd4157826209c411b942302ae51e43e193a7153d055e1388131046e508c0ab86070c064d449208b9682af27ec19a87c3117104c61388131014a08dc0ab837729060cd600c833486ef08fc1b6c52907310cd61fe8aa3068e2992138c0a5046e042c13883350a5e09fc30f8bef1b8e23bc44193dd17d50cd600c833514822ed430f9423166e4d6ca1e43359f6e0cd45f793a72846181c59b4335803249a40bc831f274e0cae2d98bf4863f187c0418a47177650f459e4271814a08dc08581570556180c13842ab97ea1bd45654271a84e5132052c4bf066a08dc05282710c0a1f0c29d88791cfd09c61388237063e029429d82aa864316cc2dd8ce485570d3c1a182aa84e30c7c11b8335014a0c84a488271065618843e1853b06d90dd62a4890c86db2a2c25384c284e3524466885b304e214ec54443358216029429d80191df90cae29d82ec8643508c11f431f8a5a0292175cbb70b622eca13dc5b3176d05e63038603167104861f680ad04ca35fc4ba8588814b09ec0858237024202940bc82eb0b6616ec29a8cee861f16cc5cb42eb8a5e51e473f42e58c0e180c5cb4179846e14bca3c93a681bb03740bc821a84f7042c11b827b06a23c745fa427b821608dc09080a517be22543dc8082814b09ec0528d09096909ee172827b05d60d441a18c7285d7508c3108b0b19c216fc66c86ed26250b9613d8bf906a22f6a13dd423014a08fa11bc1271e3a31f2116c6070c422284451905d0fe2411c11b904904924032093c127021608b413d862128460b942d985bb0a6a323a172c5b305da2d8c5399439188109eea11819d289908b611685b317850676303819c845b520c5e141ab83563412112d2370c71070e26c862f02ed055e7db823e824f042c09341318a5e08fa093c1270c420dfc0988af52626228482c88ca82630dfc31e8225024f2f0c30189f51581048617680d08217048409881570216070c4d6812716ba181c5fb8099190d042e098812102ae08b40858c76845b042c176861f14da30eca1c942316b906763018b6282af0484098811902ae06740e1c9ad18ed067625a89ad15de16fc0528b5d0c0e18d4086861f187632141d1863882af12d409881c315da29ac2df861f033a2d6ca1e8156833b0b140ce41c3833a04c425a81c3141e187c1628aad28720bb456e41c3897e09ec211822d16c6180c4fa419d8262048438e8aee826304c44d68131033a070c090861f09762dac3038bf7281a32aa098c2ed05ca04c40e18121021629ea172c2e5021604c2172c1310386048430f82e5194e18144fd8ca885cb12b417285b319510b96623943d16d50b467db84b485530f5c9d941c3824206740e189ad0c3e1e7c477888317ee049ca2288950c6d070e0ce8121038509a638f8c54838705344c6942303862de4302824ba89a081e2d98b7a8387508c125419d833a04c6103812104d204c430f81eb055208fc55a8ab90c0a4f240e194488553187c7db8abd1b8e23bc44183e284d304c413484b51f6e16fca2686030dea2e5a134c131058a12d2098c4b50262092e51483530a5a2e02098c1310969090e1ec878280ab0154116c61724760ddc1164207833a12d429682070c0e2c7ca2642078032181c10383a12899081e30f86070842081c5d1943d0c721c544518aa30cbe2872103c71f1049067629784b4832318740c893c28243067409041c38b7e16a455c419d875a06720d9c5a90b662e4a0cec635087e14ec3d5852f047e199a0c8c8eb21564f3ca2941458b7a18f2093d06f280203c40738126824304840a28a6b06b6055e1768c38828b04840a28191141e055c25a85db083228948278a5a8323508c9a8816593f629ca0abc61f141e0aa40a8c60314e5051609082ed087e0514a1184b50a5a03420a2c43f27d20d6c1b38c450a5a535461f4121869e04841a182ed14b904c6296904f01a104b63518b6e82430d3c09082ed087e0344a11935110f25132090c11905da10fc06841198a5a12d2086c6150e1e0e9a079c7ab09b503a61ad8c6e81331bfc6ee40518806059200ecf111dfe074c715400b80162934005843300a20464108801d05d23b3c096843b00b236dc04c83351c0203cc0a286b9050e01e434e83bb05a239e200ec119135a0072039c1d91c85007600e800b02324e140288073039210cc6dd815702a21c1414881c3073a17b42f5818307ee0434098812108160c5c07481d102ca0db2090c211278e048417581d0824305940908242821b4c0408694710625060e0798da482a300740c1413183921dc42e781311ffd00760058051023200740a88051001609949c28073039249940c8819d040e335466d860d02e606ca103c4af2702211c60a8d008367063c6718cdb27ca16e447488eb0fe21fac41b87bd1ad607943c383f923dd06765bf835117390076005805104ca04643d58705003a464460182eb01e6081c25f419199122d9c9c08c9c82330144005843302320644174933f086e) (ReplayFast.packedGroup 6 0x37c29a888481bf1bc423193c101be17940b7856482d70924127405f835e017c0b581b3040204c41528c4a836705ac0d982018c0e06aa0d9c16b026214b40d9907f196e47f414641b38b660d0c116416b8a5a51e40b5830f026206cc5a5416b8a5a51e40b581ab88aa092a0b5c13116e218840b590ff0a6a2db20b5c4190661017e0d7862100be14bca3c81ab0402081c0b58c6f22d21fc445190ff0a6a318a0b5c41b0c42050c1108c651322238445088a3126e0d4482e87f102d6411a103c05f035e14bca3c81ab04020d74103831919ed081e0d59479004a080631082010c7506ae0d5845528f2092a0b5c21d02d6087a100c41b0c0e04c445088a3115a41743f8884f208e0874220819b02ce0f141008207189e0d8c5ff420786ba11120d7c051035e081c09e828f00a20aac5db8beb06330f1c56b42ab804a0a3e02881310b662f3a103c051149201440988207166106be2a281af00a20c641558025176e0a3c2948be285572ce42d882aa863304c45e785b10a522f2a155c5291669093e8b48c46849334ac0ca8cd102f6329a02fc5a10a5e014402f82130a5e51e431085a12895084e5998bb120762f5a02fc53b0a5e51e42d082130c42302c31c8d9d115a213c6f285a128f218e445187f1028604c40d5805f209240346258985189e0d4412442138b4206be02881af0426093c31e425f96662f240128bd8849f228c3f8916917ea0d745db421380a22cf4028835d165906ce31081b2840f05e40dcc4170c3e4baa0d7c13117a60d745d741ab82622dd41ae8b4a8323065c1099212830750e43038a7f14f60384a1b828c82c70f341b9872e80bf0d746958cba806f00dc21d82112832186421a81811a4a0bbc20a9305066600b2028c191035606e415e9443212e10d430c8d25019250640c0945b042204c431a86330632093c0b1818300be1d2469b40378bc600dc0d7858104bd00de21d84b109e6060401b85f300a106e62568190835712ec0c84025a2d21fc445185b3116200920c8c1ab037212fc69882410216064430f8385040e50e462a420786b60d9c632852d01d1064612084bf1a6206ac0c88a7314ca0d0c54541b9835606445178b5304820d145b141ab8372187c25b81aa837306e425f8d31040e520a0dcc241021610fc0c893e90c06289430f8351036628cc2d88533145506ce20b92ea832306e41208191135a2fdc08581b318d6326c1a18cd8836708243b081b283730904085819103722fdc5c941b9a79223c44278de503710646120810b055645a43f888490a5e06446f2810a855726b4120860317ee168c5be8b6506862d520d9c241190a06cc95841b9935a2dea0c8c9ad02620644155824117ee334c62b81b9190d0aae085907719550a663d587950f2e1a4c06241b3a16a31520d5c241021504c61c081310142042c0d582990002508c7828b3883570e04098829901420004a11856f036602642ec81aa8533181c1c0813101320282134c20503f61684a34424b8c4218ea098c00128460904125813102f209eca264131849604c41878689049604c400093ff014904c6781824b16a6180c098424b849609a414c824100020ddc23c8b32853309a4120824b02f20aac2108298855700041bb87b900020ddc30f943d0c7228f445187f11a5615145eb428f8b620d745fa42698482092c147826906ba0caa147c2410496000415582698496090409e424b851e09a423c800106ee225412542698d1209a2116c5730842181c310820b0c72228ca5b822c84d30a3c1c1800106ee0dd41348a8a86eb00041bb860706ea51321bbc42f07d608ea147c28f07220ddc1ae8b9687231a2414742a58b6608963038224851f0a3c1c882a516f50e46301828f00024ffc125428f87060a3c310800108a24ffc486852919a10a3e3038621063a0004a1e86391142228c82e87f1149e36e406d93ff138a0a3a1c1c5b31e050dfe2e4925a86ef180c2d984190c4218e4198c8ad109e46fa06fc6f101bd08963108224802b4df400a8966861f16cc5a942718b6609c2155d3ff0f71012e02593a8854b4ffc00042938b662e9a11dc7a7249105a64e58794814b16cc62a400180020e04052810d05d24dc425a410d85da0002078c4b5000210ac1c080a505d203c431a810d26e60064174870720a610ac14183a50756173c26f410d896a00041c080a50c6a0ba408690830e1e05a499f4001896a14b425a852f000104f60bc944c8003000409e882526860d6c1d0413d8c6a00043d58f950a521752000c001097d01ae31784d9098d000631a861504760e0405280f1251a000414990af00ea18bc26c85290ef62c4a000c381014a4a3411d800106da18d4294813d0baa02f436f806b1f163e3c725873322f900061c080a506624a3499f843708461ca4393889f0dde1c2400082a5049908ee1c080a5251a08ec19c90af25f108ee1c080a50c2a108c11d802b0dde1c24000862f09b20eda11dc381014a1da43b3824c83b7528c2928df31d0e3a3a0d0c0432331065621086070439060e30c81631f6104ae0ed859681e7108c0ca40f187020904052c0f1014a028411b810b01e615bc3b886350f4e173c58f903e81e74a3c56785a91cc248fa078c0a1014a08dc08581a1096a3edc78282aa814b0464050856f0c6a03ca050c4bf014a03c409580a0826327ec5a9412b89c6))))) (q (q (q (ReplayFast.packedGroup 6 0xba44d6937102d62924a2640f5a70a017c59893ff2116049c204834d03162caa04ac09501ea005204ac09502ae2ccc5c0801502de2d740558a4d16f105be00a82e926e215ac5bc4157812a00541138b5d170202ac2978b78812b02541098b3d02ae00540b78605149a2e420b7c41702de2e5a109c09502ae2fdc3b08b9a812b084c93e809528f1084e0ab8213002a0d440928b2e8427005411382e926e2084c59b422d802a29342b58b9082af08b43108157294223820abc015149a51e40ab422d802a017c59e8b31045a0d44093422d802a0ba49b8816b1345062e0c585e084531cb4278420b8b6e08a2103c417071906e60e482d081bb182406e4055884e01520d9c39926cd0656214823a80b3084402c413d846e31fa078c1c901e102861c080a0824f0e040934123839212d2073c211103902be2199094814b10ac4634095949a005202fc2270215005600a805f00a22edc310923711c218f4632852904e101ee9c5800280bf01ec00a805102622ebc3b28051002a09ec02881310e8e2eba00ac0af014a017c04a8427041e3c7400a80510262186402490970f4e3edc9c7837b0f2e34dc07c82bd0d2603243b587530c36039c7a78eef022a08dc12b8c1081cf04f45e740af814a025402f84271e3a0d140578c9f281e0d5c61940af86be029602f8f1d002a02949c7837b14a60d0453940a5812a3c7400a8aa300be109c1ac8a53281e0d1c539409580a2005478e809524fa181ca3c8529273651f204aca4302f22ce4a69943e810718bc095407f89c2475203dc62129424f72016c02d166101e617089b8805b25ec51d401580be0054041813108521e9c9a7881f0a9216cc0ca895f0459005604185a100be04c400a8095015e109c9eb820f2832516c84b84730afe0604073829d00f20fbc0f48443005a105417a8123090a135403f86b309fd01e6a0c8181212e0a742398049015e080c03c807b09aa0b5427f83fb288e3ec204ac083066a017c00a813100925064a2d90970372060414e86df012a02940f485a1068e16cc2d481b3040e16ec6474207824606ae317848d065906562dd8cb0814b039c21385a1227a080c9f5877505364bc200ac1ab040e029402f820b032a0fbc31080151866034c64f8249886e369a00ac62108a20054859852f19290056303862102860c7400a863a832b082c10380830b42092405781948493017c214913d040e082c0d58621097e020c2d08131032a02b412484510c2a0c820cac6070c4209a4101816703363ff40ca42498b42483c36f93db055a08b62dd8c228417020c29a939a840f12fc052808300be01440d585bb17c602bc20e85a1040e04e40fe83c507de059c14983732786095c47242078336058a0d5c5b3010502960418051026216cc5b88bcf0c4211442978cb68107017c0418fb70f4e02fc0d5832e8107017c25f813101064f5c024941902ce081c05281b928ee4f5c1058cf7185e08b4674420ba7ae0d643a78c2a8373425ca0c8305012a0fbc16a82dd0516027a052d47727ae520c65b4083849202940dc805f08521d3c0a18083083a188410583cd06e64f0c42188eb16c61ef4a0787870d8a2d0a0dcc0a5026206e4124c2e5289906e60a1948301062dc2052c05f00a202949eb87d2835750640fb8f94827b2e9c0698bc2814b014409e405f8372017c0d58c530c0a0294a26405f80be06e4124890d0b662a2c1af85330711017e124805f037206aca228207121909260dc81ab0fb908b63b283df0d8e09d41c941b9845a181493e81b8845b06e423c81ab026212046248c650c0605ba0dcc47900a206ac5da860504f604c40dc8bae8427133c6f24207a832425c182809528b6039c3ba818108e617243da85490376122426a91550a0e0b24461420190ea21f4a30416f8c4205ba0d9c5b30b7633aa0d7c4d9018906ae02f81310a5a10d426c8617041e18d414c84be830718bc25f40df846e45a4642405f8356181c0c180510262017c5d88c470c4218ec45187f122d2315202fc1ab0306017c06f8621287204c453d80251515037e0c180de835701440c18b33112a49f20c1c051026206cc0c1857303560d6c5da8385175d06ae0d981830ae60144098835b175e14a45db82eb1135060e0d9860700be06bc0988183035629720c1c05f040206bc31081b30c0e04c422b86210305080629681af00be04c4100841114b90806098841106ba2a120d7c1b300be06ba0d9c05103660804103835b0ad62d42103c35b1659080602f80510402287a0d9c52d0366081c1b38b58840f0d6c0d9c05f036614b451942018c424d4492241b386ba288a0d7c051026228ec0128a4282df0f7433840db8b762db2041c6210c0e18e40418015914241749be88a30fe2181c2108195149e036c0ac905d0416117c00a416b8c0e181459b405f8a76017a06fc0510262097a02fc05f00a2037c297816f0c4205ac5bd8c5508a233420b5c5b302d505be5d88bdf068e2ef20b5c52f01be017c44a80510262084c310863911461fc40b58b4d17020d1c5ae40df80be014429780df0b662f645bd8c550752334206fc52f00be225402881310426188431c88a30fe2037c5bd824918a9037e02f889500a214bc10986210c72228c3f8831d026205ac5bc805f17022d3444a86210c72228c4a0813116d621f443a87f1114241740a1896726fa) (ReplayFast.packedGroup 6 0x322406d81871a41036e0008a8315422a34a0c8181212e1aec25f8865030e18bc2468a450e02511c313812b0b424e0a057c34f082204f2056c0011a423222028c0512831008e00080228157000455040a18002336a04cc0011979024e1e6828080bf000473a4051a12e10d430c820f0cc100b61aa8a56804b4cbc42b40198f4e005613f80ae800300540a28000802b036c00c80990029006600a82ed0032017c0a2815101be2bea00cc019028a017c08685db14f5006602f802516d6017c0128a2705da0d6c5a540158c3e017c049801500322a04a1c82ed1895006602f85b5028a0bb4086943915bd0056049805f004a051400a80a100a2064c31a802d179e2ebca5d80190b9d02861128092802b051404986070c3e017c00a8b03021a50e41b38adf15f62a54050409380be00945b880930b6a0514557409380be0094a418b7080bf024c02f814501260db40e3405f815a017c1b6409381b63eb430f814b0616024c17681450c2a009400a944d0bba180c44a8ab717262d4c21b842906e6107431e88a120ba20ec90d82df02f21fec108805481270bb40a280250c0e18e445187f11ace36f48b487d9287a2b9a02ac4d922ad009601281230c2e136425f862f0ef6072407893f0804b00540128093020201540a280010156037e1ad8ade8157024c00a8025020201540a2835b07423eb202ac0550a5a024a04cc37b0029015604c8015012604040a280010156015425f40ab8092187c31a8afb15c21eac18d83f3083a4f4c6e98fb927ee141417e8ed08133024c0a2800101322b0c93e860315fd026604c814501562b2ca13874e8157051400a8101015610740be801481570e84a418ae68143090456140998c6a1ada049c131004901461208014804b036c0a28a19104a520a00ac0a1012602ac012801501be26b40b182ed00a23edc04c40df804a00540b2814305da055a050c1230a5a02aa049c01501260284055c0150c66187c055812309b2037c0918025002a042c108819d0c76228c3f88d67023218548384119804a067400a810b16c616d40ba87c10232228a06fc0150156048c16280df209e046a06fc0150156048c16280930c3e00940858a6d1e02213444187c114e502ae30f8015004a02ac06f89ad02d60bb40288add28722ab20b5c015135a058a06fc0ab01be05920abc05115ba0d6c57740df8286009406f815715f1037e012819d0c3e18ec45187f106ce037a0b2c0db02c700940ab8a0e8157009400a818b15f207ac00a818b012608a2012c0ab004a06e4012915f002a009409180ab058a136431981c90216084445088a320b21fc443e8dc71ace22ac1728b9702ea18542ff854f289d02ae01281230a5a02aa0a8c52d024502ae31a87ab004a072400a810b0702224a012c16302a20b440b180ab002a042c01293a70c0e05ba0b1c151002a26b40ab415182a20d3c055815102c600540858ab10c0e0e149d38b070a5a2c3a0b1c1510286055a0a8c1450296054429783510a5a28720a8c52f1425052e05681c6828b017c0ab40ab802a07ac0a2801501560d3c0c58b090a5a180c9d38b0e828b02ac098c143038d01566988054815700540f580150126028400a80ab02d6284c1a88a1c8157062c055411990fa513a00ac0db002902860ab8118802b071c29680148133048c11b8af3070a2ab200ac0a1028a2fd43018bc701320bb400a8887063d02660a58615014205145fa860309b2187c107904f026200545e98acf0f82228c43e809917f218bc0ef414b8142058c0a28bf9057e2fba0a2c1c701420bb400a861f028a08dc5e18bad15821f04451882b088d051600a8dc711de220c31e852904c502860a2928f014105160e3861513820bb400a814502960544301819d0386326a0a8c2ed002a08dc310863b11461fc40a8819302ca359ca1c8adc82cb08dc31a8b63155a14a42da81750baa3c420a8c2ed002a12fc30a81c2829705140e392410296180c6da905d11420b94827801522be2c8a0a5c7c3028b05140a88164828b071c310814b150a4ef4477888305da14a400a8a7d028a28420a5c1c705da00540f18a1d0c42052c55141e38c424ef447788830a5242dc31e41df8bfe153c35a41c782c612fa055c123143a02ac50b40a587da02920c5c187002903a60c580e91545062e1b3835d14c905be3018ab682d7413c00a4163847e006400a415785da0052086c10d142102be0e3934f081602ba0a6cc0118a504e690d819f03c504b61709354824f1dd4a0a8026824b107412b83730792077a090c51d045e03d60b8817516f5037e06f8b5c81b714bc0564093812602b2012cabd004a2c8a056c05f096902563448cae80bf053429d8015012a4e1402f830b173634c41168b3c80bf036c02f80f50ad602b202fc01500be036e00a8095211e10dc0938125078a373c13e93c306e64e1a056c015012a29343109385084a2d84a038373079a058c06988eb1b52066c5a087bd171a0fbc05690bb0272102c0828b8327c6226422c878680bf293402f8621270a08dc0908605280e23bc4418637025a14d406d412d8b520282090cb6f02420d345a04125802a0ba49b893ff270a04b202fc015012a4e1407a8b3d0cf2017c113861f168e034c5b440f5802a02549c280f5024e29340928b2f02d6187c38a80d302c62e8c595819b0b420fbc2c64127a70a)) (q (ReplayFast.packedGroup 6 0x51d46574163812a2f4c0b18b030616330c0b28bf71509059604a816b17a5058e0be83e5197e16e421f81c9012a2f4c1f98cbf04f621dc2e28cb502c62dd424384e92832425c9188f5f029e118c7228cbb010a506c54241638392085c9394095997e02ec0b18caf012a2dd40b293a11605058e13d81630a722a12000c0010ad9005e00080168577000415d40a38002028a198c00107290cbe0008ae8865b000448b432b800229da190c00118850c7e0008bc48637000457b431980022a9a187c00115190c360008a9c860b00042e142fd800233b217ac00119e90bb60008bf285d7000464e42e5800231c216bc00119e10b460008d02858b00045f342bf80022cea158c00117a10ab60008bdc855700045fd42a58002291214ec00116190a6e0008cd48533000466642938002338a147c00118990a360008cb885170004541428980022c02140c001195909ee0008cc484f30004594427580022aea138c001162909a60008a6684c700045dc425f8002319a12bc00118b1093e0008c748497000463642458002306211fc001182508ee0008c08846f00045d4422f80022d5a116c00116fd08ae0008b86845300045c7422780022dca112c0011729084e0008a3083f7000461841f580022d120f1c0011859077e0008c3683bb000452b41d38002286a0e3c001192d070e0008b668377000465141b9800232220dbc00119f906ae0008b9c833b0004680418b8002339a0c4c001152d05e60008c9082df0004630416382fa00046628163015e2c0a0b1c09516ea058c0b98cbe82c702545ba8163257e1fba0b1c001198a361465d87a91272313c21094c2812b000466281791606189c0b1862b012a32bc9ab8efb02ce16841444095831210fc04a416382de058a0c4c0010a7233120bcc17902fb0c2c66141798002331431485c70992058a0b7c0010f5233120b5c241069e32020b1c16302d502560008cc5012a23ec5ba8131160505ae47d8b0282c70c2c661816302cb01f404a8b7482c7000466285c7197e150c2a38cbb196a16dc231809516ea11cc7b841578e7611ba0a8c7732121052e72b81cb1e350516a3d89708263184c837807c824f1b0c6ca411f8b720a22065c0cb1d7104760a1802107da0cfc0c484bf06f2500433a80eb0d761dd404d81fa81f300047b18e451e56080c0e9801681db184c6c0400b8002002a06fc00119824a3c5e840bb800214e4005409f800214dc005407d805a425c3098435004212fc04f83070a0a18a429b8663041e516c87c85ff0aaa01f204fc02d212e184c25f820f0c520084a2d90f90bfe1554a23807c80930b4c1f8402d805a008425f820f0c32425c23f8049017634dca2392e901be027a05dc02d01763ec43a287aa817700b402494470e96027a024c02d08fe10d430c84bf0b92012469b944725d20472024c4bf0b9200b423f87ab0e8a1b2c8258fb101c615543a89170805b12fc1078619086a506401681f703d2012469b93d3288e4ba434981508093506401681f303d207dc08f90970302008402484350c3212fc3d580f9050603b4a2380bb0c62510c03b812a817702ec3d540f98f56506401681f303ee047c0108049086a186425f82bd288602ee07c8131078a052c0b482d90ebe09f408c80ba81f30f14093814481bf113c01bc0f9057a0324122402d804200b401b80b4805b0084024802d0246008408f804901bd02ee0008a4501762a8208ec11d0fda1daa08fc4bf0b92506484b81630042012425f8157016600b6078802d023e3d020abd09728b650640c081bb0192172430c820f040643740ab416383e6120c0abc4fb09a9054608e85f50189052e0008cb308222f9a0a2c00119b62f7405d8ccc826304c4016c02d026f00046e6402d800200b4533413180022a3466d8ccd1d363082093c001195a1d9466d412380024eba08fc00118b237a465640df80020b5c13e80df023232b466d8bdd199a1d9405dc5b701750466000835b222e313206fc00101bd02d605a810d8002195a085c00118b24c9c54641018002336c1cb8cd481e3000450240df9506445c54640b580022a34533834314ed00960008ccd152e0d3c6484021804a19b425f843100420ba421b940f0ff621640758775016a0094010908f03ee5062010c025097e0084057c5c70bd10086000810b01e2008406f80250cda12fc218820f0a82506484b85072716483c3b993ef1f6234dc0578279061a10542218100821703c401080df004a19b482784bf0ee611d42a09419212e141c0c080eb0d760ac442240f18042009425f83ef0f621cfc4134021804a150400084bf0b92008436f80df2832425c0fb80f1015e3ec4468921502030ab46fe8c1881e34e2c06f4021897e037c2e480250cda20f41f7934f08124e2c0808127004203ac078874924e9040606f802527160fbc25f85c900364e3c078d0971f621c2c84881f481bf12fc01290972832060435d87b50a8221ba057c00129361b7c7cc4025815e047c33a801b004a077401280af097e171c08f81b70355036e3619106804b12fc057811f036e10c4309822b209a171c107818726f210b42aa802527160c3418340af81b6000405784bf05d210c409b8e750e021c1422d8725073e202c34d80350ed61d5409340af81be036ca0c8167209e061c0008e750a6602bc5e88bed17e616ac5f340df8002) (q (ReplayFast.packedGroup 6 0x24c05a812b025a35f409e813b02f30d3c140413b886604ea096c0b501260a3c096835b050104b63d380b5044e024c1478d2b0fde20cc05f83c51aba0a3c1a2813c825704ac0bc81850482024c20f89250fde08249bd81b9025a095a0c2c093005a138c00b8179083e24943f780d7041210cc382809f26aa095416f831282f304ac9bd822c82771e9c92a412b805a138c00b8093048204ac1a781c282570f6ca374093816a00b4005828b03a6024c10980ab0b721d9409588dd048504ae41880668127002c0f5830f005a074c05a828b07b6024c0cd8373078220d4415836f0155024e00581eb061e02d41458417005a074c68b832b0126211c78040b58016008c05a843904820cac82b8a5503ba0d3400f40b58482040c095816700460c3c13d80cd016904ae01180ab061e00b40e9810327025064109412781fa51bc062c34f038d00b6698812b0b8e172483b8185005a05e41a78298810f508c03e402d830a34c483b8bf7025616842e385c9024e0314a20840b0802510c09d8087033202d4016826705061c148a28316833334c483b8bf70256171c2e494410802102c2d081271e4e02d2043c0fd24320fc40e580871c8a25dca5c41859a6241dc5fb812b0b42171c2e48127018a510420084092886061437c8277076a075c13581ce830b04ac2e38bf71a6200b4102412781fa017c1958189024e007a062d44108161004a218d3117ee04ac2e39077036a18c410885110a2e04eca23938b0b3e17b42aa80c503321a6c18980b4827704aca2084010812510c2e38bf720ee34c437c81d71fe6073a095c1b50446061413680a7050a0134a21907702761c8431885170b3604ac35782d8856b2d7c1a88b8884db09b4a2181b505690a16111818528821024a2181b503fa504c14242238a6209b20c2d44317ee41dc0da8d310c621ecc0eb818504460b920c2c27700820612172cd31288651042058401036a07f44bb831117f901962ae806485b7334406b8b7a856b18440734285814e075a136cd3117ee09b401681db04da41dc15a8285027a0ad483b8de510921fc48b482eb050a0ad66988bf704da00b407e9077044e070c20b84410126211a14ac68705d50a1620d826d1a622fdc07e844110921fc41a7828b22d202aa13dc213265602aa136c26d036a510c13b81fc84db510c37c8bf720ee075c0538d31039d0816109828b0d0e02aa0edc281045a1a1c05041cf86620c3c195834903b9072e19881dc836f0d4414a418f8c220ad200ec01d031e072c0ec8f2e831f392c0e78e38830b0fc410141398d320c1a06dc0db061633ea08fc8fb002d036e06d81b70c52047c2648cd681b7047c66b80db002e06dc2d085c519d214e4a3a801f17de02141ec8138823f036c00b811f003e06dc0a78b9111f62fbc128834f1931053e06d8017274233da08fc539036d036e06d81b7061602bc67d40db81b633ec66b81b7023e0254a0e8b910836188c1e980b081b706dc08f8095283a2e4466b85c7029e2fbc83b8c9907a633dc00183490c1630bc0c7877307da036a0a7c1b7023e0254a0e86891721047e1c0811f036e335c0578cd719f606145f781eb029e2e420c2d06b107222342bb8cf6823f02540db8539023d053e2328cf6823f06dc21f81311722379442487f122d233da06dc1671ec608142ae91351ebd007e18c811f148e007ca3a8a8e803f047c52384bf063210fc06d8a1d04da28cc1289097003e205c068401f8632184425f811f148e036c50e826d1466506484b945b07a610fc316823d05fe14c407381d708e62a640a782e7030a155c28f83f30b3e054400f40db823e291c18c86111546171c0da94430a5614c407394c90a2e2a7c54c873b02a216dc23181db202a029c06d411f91f6287418c811f046702bc25f411f823e2a3c13d8a3307ba08cc551427b91f6287408f838100f909b69d08aa2848f16e43139382823f0c64313826d151e091c5518a33097e02bc50e8173023d09b612386891465091e18c8095283a23ec50e422f8c224ec20d6c28f065e068c172417d9a0e1f2a0b5c17d02d62d641238b4c82fb06b40be8b2c835b06b4117826d04f62d64123c24706ce288a13dc1ad0f4a08ba136c7a91699091e29c822e835b23ec555822f035a07ee31485c7277506b69478b5482fb51d4117416b8a6e08ba0b2c59503f5048e1208262813f05c417c8122806f109c30c87a70f2e1bdc3ca8693013e3edc1079097006e12fa0b1c28b03d60a94213816506560dec18c816303ba0d64134802107ea423a0b1d40f02c50596145816504d20b8420e81eb055e0a920b2c28b03d60a940108163841a074a0a0c353068a093a091c37302e21c8a081c00b01fb0f4c0918023061d030613680fc8073058c01c80651e8641a43bb8f4a80cb127c060403982b200e40bf80648183214484e830480cb019416d80c102ca3de2060c6a500ca091c081880720ca1f9432d8285035a030418e823102824574774410380ca0b6c33f86a5048e443c3418d6105ee05ac448888f0c9a41943f280c1050a35040d6802702060c747578231234905ae182849902d63dd43c58f7c82d71a642ce8f830f163e220b2c165100e1a0c6b08f9f23863b1a0b2c6a500ca091c83287e50cb60a146a081ad01820c7477582310281058e0b1877323ad058e9c5949c812b09ec04a8bd302c6) (ReplayFast.packedGroup 6 0x420a01cc0d3002a00940a18fb702150096069852d004900d6103907d1bc90096091801500ce034c06583ef02860fb403e8035004a51ec92580390e0a10cc392845b05d20b0414f833880730fbc0a183ed00fa0f1406280ad069e51bc0e140258e0a0fbc0a182fb062a0b3416785130a66145c012817d082500d625f856f07de050c1f6807d052e042408680730e4a00d4762805d03f207b40f980a70166012416682c71d7e3acc7588ec11d6e00e4001405d897e15bc70885130a2e3af402e811903b5032e091801501a64f7c0654073828601ca065c14301fa008c03e812508661c140808eb901960c5c0a391291db904060a180fd004601f4092812b087a10cc6c7947b22b2492c76e81491c8a14cc053802500de44cc0828101069e049a095c1430e4a116c17d8267228a0ce476e82c31081049e0a18127038504960a1810900e63ae2091c02d097d005603380d30016074c09187a7002a002c0e9827f001609a47db830d0516058c109938f03ba049405541238016019c0e9800b010e002c04fc213061e1a2409d406791f6002c09d806711f6034c0a6812302560d841a7809f00460ac4096824502d2116a04fc7050866058412a809f057e07d40e1816984ce04cc25f41618e0a116c18a81c3019e0582095c7050866008c11682810412107c0b88373013e0954189831505be033c999409f86e60f2c20f8daf21c6027a091c023021a05a41b9812304ae08b420e820901aa05c4095412386b6048a0a6c14d0392008c0bc835b027e0ab20bcc26300aa06b20b4c28106b60a3a0a6c61905661d7c09f82ad2832008c0b382b129ae41f478041378c62121c11e410b826e042a039c0f700e6097a033c0d30f4e23ec0058067004604ee09f82a480cf034c47d813b0a820a4422e875f0c021d8c15f82b10eb6019a09dc0d311f64dec069814d06f604ea0a6cfb700160c340b1828b04260dcc1e58171083e18346de87f3105a0e3c3af829104d2111c055413b84c60d1418f40d381a609e409d88fb055504ee09d80d304f2068c02a82d0827f015425f413b829a0252069c00b003e034c011809481a7002c00f805f02760b441b98169078a0fbc0ef862323e605e4069819b247204fc0dd413b827634c4155816907de077c1f580950016007c05184430c4e4edc06988e9037620ac0c2816907de077c1f5809500165064010819d02ce5044127413b8016007c0b483c50526008c04a807d082e110409d81aa82d305a418582d082f34a3c15541698016007c0bc81bb00aa0aac011809502d210dc3b681859b4e06aa0bcc1790016007c08a802d055505e602a8d0f05550536011814c82d3017c00f414d8016007a09dc8490fe245a40ce412f8cfa0e6a095c09f07fe086207fc2dd277e0b5207cc25d0015039e308800a81c30d6c17b8143021501ce039830d01c2084a039c0d901aa08a2014c2f702562a4406a8b8280231aa4908400f80aa14ac07f8401029a0044026921f0a7248a407c85370a622f943188527087210ec2058409005a04bc42a802926ee1dcc0a880e7002e04ec0078073008e144a039c073038a0fdc14b89cf02d20764714400f801e02f47f692b500860a5c0b482b703421e2c77488df1d8630f20b4cf151e1e3b5432a8f0881cf005c23680e6825f0134184922881f33cdc40b8d24809b05a4026805501fe08e4097814d087210ec205802d0a56005c00e853703aa0fcc7b380d0809b015407f8531047205340078439087614ac020804d02d21c8402a85370b3600b400b815107b251cc07c416980aa18c410885110c8a17fc2be8002829b053402a86310a4e138427e414d8c62075c02a86110a221dea09dc01f21322a1a090c0f7029a03545bc40f5824203d45b5412b81ee2a4207fc0552652467c02a82110a2218c430885ff0b1e000a077c46d1a0e418a073c5c10f9d02d61a983671909024e30984cb1a4901ce7aa80731e1101665b4834f1701015602a81eb0126017c29980550c3210d404981eb00be05a401681b30baa01540f58103016a01649c58ffe80b302d4016805503d60fca02ac0e700b208a4108861500aa153c0168275016a089c11285b90eca0f8412193ed11aa175c29e40e780b202d4073828d0d0e0bd2073c13b025610e405a802d04221854841870f035e1a6c29483150baa03fc07781d101ce09ca09dc05901260904062852d00bd04b60bc813c818b031414d412b80b2024c05a802d042204ac06a828f065e097c30a80550496153c09691688257016405a802d042204ac147832f04be185420f817100aa086409d824a8257024c1af802d0256005c29682788257108405a8211025614b404a861502e201540ce82190277153c096c7f310fe0da2095c4210412016405a828d02e208643f78373079620ec1de82e1038d01660958059025a024c05a82410276093c1a98320827708242108d2b0fde0d7c0dd82e126aa0252096c059025606ac0b58241068e070a07bc0d701b205aa02cc12b00b204b409f80f700be024a07bc093005a138c00b86310872489c09d80f7038504ee1e583730276107ca6882590fdd04ee0d593e5229a426a096c12b012618c46f5805e80b304ac04980b5005a138c00b812d07b204ec68b813f22a601640cd871306e2453c3ce413b812a0d4c09e412d816a089c01684e3002e024c33482808257)))) (q (q (ReplayFast.packedGroup 6 0x16e40268173045e1d7c06140398b8e5292006c03300520a64295802900660a6429b80290066019c6658231053200342e38038801b00cc0148055009a01e45438ccf12de331c3138cc90c1626f48fe942b110a45a46c280dd1f9e31440b3816d160a1734687879f022604440c688eb11de203c3de88030ab64df460e825b014a09947dd800d1f8d019e019802925863322019c03328ea01e403b806f0066019c3d488fb00aa013400b8b11142a24e468d8ae280ef019c563806f0066015402687a917c605cc4f68bb312722f846c28079147d01be019806f00ee51d45e5803300ee51d44aa8067158e421c3af87a90fe61ef443f87eb0fde416402a804d17c605cc30585b90ace37c42ef855300f628fc7348ba501e62efc9f283d90f461e1438c8717025d01eea3a80f90a962efc9f28be880f314e4019407780ce047c295803280df00cc3d4838100ce01540c9803300de3c6a033c4bf015e019c0058189014601d6396800080cf1ea4019c03300ab015403380750f52505a03ac06703d60b1403a88fb04e101d603380550c2e48ec0b393d703d60aec17e87650312008c010816f083a0b141e68373071e3464414406780520154295829880ab01d40148055199e14dc033407580ce14dc03c806700aa2a6403a834504ba324a03ac05500ce318c03a8453192501d6033933d00aa318c0758079153207ac5f49357084e00a403d8297023a2c5c0cf81151c1a200c477831d0c26083c03a8ed702b607040de90df24f63b8476d8813280901d68ac809300ee01d47968f290a36204c798407b80aa01e454c834b185101e629c80678002015602a872d0016153202ac02900aa1ea403c8c8306a6019a03cc05500521ea41288bd500f2507404f407980aa1ea401482510071015629c861326ee516c0148055150e04c41a985d1190604cc01c40559a6e02fc39c807a805301e401480d901aa02645f440298196015421f8029026212fc001852b0092516c84b862d0422184415e81072462032487b40298196015406c80df021200a407087a51d950386065907281bf0154026807901964e7c54c91c9029d01e603c80d98a56015203cc0cb01320f4c06c804d08363c7c05888471092175c82c87f100f252649f2879d147e00a48608a6e81b30154308872d041e036412884bf0006466c00794330b2648c206cc0cb01320d9c51f40998196015421f88fb0d12026400b40d58a6e0152065c53900a90316295801680ab002c15d80c50ec20152062c00b057610fc0c48023018a01f41388f01108e417490d82c4818b013400582bb1bca21243f8916905f9015602a82d681870f6412193ed11aa175c23e40ada08641043bb903e813f027c29c807c813f47f444240998262013203cc143042e442c806818b00524e7c039c36701ae053a037c16726ae0ada033c0bb150d017607b8b8b01aa319200ec01d002d00a601484e6809b08ac0268b3500ba1ea45bb806708222db2033c067009a2cd4115805d0c4e1e945c487a916ee0f4c001879f0162054447583f9083220dc1df8b4f06c609f47038b3e80cf013459a88fb156501760268b350456184425f88fb26fe2aca026c22b28ea2ddc02687a500b90136115947504562ddc026939f00bb090415a404d817605ac026810900523b2a026c52b04550126107862b0c22033409b81770572148c290804c80732c1447d8bd4806f16e4545403582c60012012c0250067002c00340258016508c0104007827e00140118007057e089c2088373079a4edc687822d11d6045441b81c3077e10dc822827d083a373c0b54007800a001c01182b10d0e0bb2003cd0f000a008c08a8049000a0004396805f0852008c01288fb0512189c06f879f11d223b447787f10f7e200c9be819b000e0a3c68d8098800f10dc396810f00460ba46e791530ff61ae4389813505761b0c0a483650e6e09143778057050e0c4c12686d7000e5174133837d00de3a8a012c0050e5a092402f4005840a12fc04f8025027e084c055800107020a942b7832d0c4e23ec3cf8d0f03a623a447588ef0fe221b43de880326fa06940d48005084209a449c93ff061a0cac06e834d022e07740df864d0ca20994105885f101e062423d825b09063f12002c19b03a60fac3058209065a087c10e80330186059c2ad800503ba06fc3e880f306fe0cac0c486c304161e0407283b91085009604f813f054a084c0128001085223ec313834d277a1c5468781d3097e077447488eb21920fbc3f88837006e0a2c055860b006a10841538268806b182c0cd93bd11d61ef447487f1069a07741f78209043a087c0b380cf06fe00d40c482690d86210c1dc8780806f107c1b983cd06520aba01ac3e90df90096109813f054a0cac21b88fb1b4e074c9ff828a8033072476e8ee31dbe3b940f980651da900060698067002a000401180171f6e0a74144835b069e0cbc18d908308b61d7c12a80348003005406980250072000400c803680930a5409e4037802a050c06980250072008c00080210e0a10cc07881cf05f60ba4067839f056618040ed949906c207d2000c14302160004011803700e6012414783c9051e00dc0b583730b2a092a024c3570003008c122823b0002078c20e80d901c21e9c2148037009211240ca823700f208fa024c1f5000209141e2816480730054011803900f6) (q (ReplayFast.packedGroup 6 0x533c3988fc081173f14a67903280d3146c369803b01be01a43b9903680d3011c01d86d301be197432488cf1df2052401c40478da600ec06f80f705920b4c348868b0cba0a5c07e8fdf1f7a533c40390650f5e409c467902a80770b2416986910d16197414b803b1cba39b4748813d299d00f636985d4807700ec16482d30da6036401e80691cde07dc2ea82d30592192473b403d80760b4c34886d3100e00f472f81f70272175201ec2d30d161b4c33b8297007a1184a678261254a0bdc74e83811c2a07dc2ea80470a7214ac0944069852e0b4c045403b85920b4c348868b0d1a1b4c14b8069007604dc0998e951ce63a9c34194cd226e201c7129065112e146c75440699c6238bc7168e3300d200f434194cd100e385c83288970a3638d209bc2c905a61a4436982970ac204fc06c8137039205040458e6f1cb207c40bf81591c75050616986910da21b4c14b880710a6025c1718e5f09c602ec2a686450c925162045c6ab00d241947a388971aa6022c2b78db11c4e146c755413f85920b4c348868b0cba0a5c72e8e6d1d22025c09ec807118a04ec74988cf1d2d04ee39886e5064a1aa438d41378ac200ec16482d30d2219dc14b813708d2214c42d90650f76025c72c80690d56354c44b8e1b0a36398a09bc6d301b21b4427180bb0a9a04dc16986911cbe04e63248e66826f138c36886d30176153406c82c905a61a443458297012e201c8328f47027203f4737830100d2225c74f813682730b2416986d30c9217442b78e77011701a4045402b801600ac2a641379c3e39bc72f90671d1904d696c85d081fb03f474880d91d3904ce7e180df1cc90476324805c822f395c7be80df1f1103f607b80df2049038620d841902d5021672580e11c91015e726811d1c95013602b804d1f62021407e410d91f60cba07ecfb101a61d7c002941902ce0d7c12580c3065d021621b8067097e1db4a0c938b00a207dc0f481810efe19ca02bc04d27a600140868067027a0c8420e831f0f4e03f498781b8809b01d4a6c806700423ec43af8057027a0c7c18d83e10c4e01341754057a7a63ec421a820f05e20ba40338437010a045c3aa8057049a34bc071405f8e5a001402f81c906a6027c18f412f86be098a061c5b90185031606280d2825b10048e7412b80f6395a093cb7b002a2de2092cea501e63a2a08ec0f31c8d00d67508ea501c23a62011ce4901b2391a000c07d0ae200940a180230002034c086835f006a10dc147824b07de1db4343816a80031cb42b88000820304047238e4d01ba392208cc35f06ce095a08bc4330f160e7a03ec5710286008c03e8006822b0dac0cb411397020d4c5ae410d81a605041af8320820b0174027867a820304047b980df1f01040607380f51edd03e620b84d28197184c9bf84be80f303e45db807917b20bb49cf80ca81f302ec521834500f22f64176825d178501e605d8a4306b601e45db40cb97ea02ec52182ed0f524e241a98bc280f30bb49cf80bb0219019600a800d00f221aa00cc019008703e40fc8fe8803303e429b80f903da041400c92310202010c7054019820a019400c81f903e6032c7898f8b0196044c5ec8bf506c62e9a089c55f0aba3e6478b8f72821b290c1b38bf482172ccc06b8bd680cb134436f4019820a006407c852b24e1006600c810b020a1b7a00cc019020a07e402e8063a30a000a02ec10d1f023e2c06c8f72803304540a181c903e607e42b7810b020a1b7c07c852b24e2044c3148063078a18440a2805d021a145c00c81471d623afc0328eba80bb050c0a28f131f163dcc760855d01b201747c0848b1cb6143418a846b0bfd04560f980f9020a07e4295927102161b7c03183c50a72007c0308f131f163dcc2ae8a2f151606dc54d41139aca364c6cc80651b2d04467ca8f7d01e63e72086c10d01c203cc7b7410d9efe03747b8410b8a6e03e2082c53101f1032e06580611755018e07c813103e605548c9404383e607b407c862d09e648c4016804300261004204821107e20ed43b380630ab217f2080c153246103e6005800703e65062006c4ab001903de250800c81eb128c00640f3893e0032078c5b7001903ae2e0800c81cf127400640e589360032070c4990019037e24b800c81bb125400640d98926003206ac4a50019032e363800c80c31b0c006403380661472014cd830051004603080108193050c098407d828601f2055c0630541028e1178066813f083c0ae40998c26464c0208f688127028c002408585d2109421b841480f7021400640798c12080203bc3e5151100760fe801c80df47dc09c847080cf002c011406381ce18440114055801a018c7be40398016001201ac35f06ca08ea019c1c901e9008e0118004802b118c00640058066001430c8015006a41bc39681d3061e0f4401c80050f5634dc055875f009b16e49f640398c4e04ea01ac015000a186401981eb20de0a940e9819f07b24edc4758d810fd61ef405581670b720aa43c381e103ba1b04040928d0aea0cac1a38268806700d4187828b000a01f40e9813f054a091c0554029a14a01f2006c4bf006600a414c80390f4a333c0068bd5199201e45438055009a14ac4b7802d04822c1464192dd1f9d00e60148033053218440068bd5199201540268039160a05cc0d88033005200345ea80550532184401c8b051992) (ReplayFast.packedGroup 6 0x232063c00102a2227201ec109018e414a003c03d000d00ae0158006821b53040034103823a001a065c0cb000d03f67f4800681330264003406f80de001a024c049000d03b6a3a8006815f02bc00340d9a6fe001a064c0c9000d034e2298006816b094400340ab8b5a001a052c307000d028e843800681433fe4003409f9a72001a04bd377000d024e8b68006811718a400340898c82001a03fc5c7000d01f62e5800680ef1ea400340758c96001a035c649000d01a6323800680cf1914003405f8c86001a02dc611000d01460788cd0809b14ac00340398a62001a014d3a5000d009628a94e28043169400340018dbe000436b4007807201d40a180930f5600840034023a8b6425ca0c8619084e00843ca8143041e02fc39c80250196008a012c0750125008e315864b0a624cd409a88d90ba24e2c0af859e8043050c01280230f52019c010809e8047008c0a18619084e3704a2d802500d612fa012c7a900521e9c069814303d601443c58025009900a63d4814303d600a401140518f5207ac0a18023084e18643cc80290286008c30c8427212e14146e04029a832019c01084c08047050c3d487a703d6008c026835301a50096920812e80471ea403387a70c32050c01184bf004a00a428284270cc63494028807f086e45aa011c05b0f520bdc01187a90f4e034c47d814303d6017a02dc7a90f4e034c0f5835f021a098a023c05b0176011a02dc07900b623ec584405b814202ec54580c916f64e7c66e84330c2218ac02d89390f2e334416d86ef0df60d4c3068c851a321fbc43994d109de32a426b80ab0e52343c947810f0896336202dc0a1273e02ec5458cdd1a321fbc0648b7b00b614ac6688d8502ce02941b28c1e80b7028405d8a8b195253442958cd0808f016c0238cdc80b72a2c12080b4808f4e7c050403d88664ed43cb869d0ea2206201dc0d501ee406a005c1251d41001601d8a89000a002c5208627276e23bc40184bf015e440400b403b8016290401d8689145900ee01d8a7f000a507400b800b11f6290201dca9b0076001401e8a2d0262005c544800b048e290201ec03b1512088454d403b8016290401d820d002d00ee11980048017001400594751511002e25f800b14fe00140238a7120ee094402d8a2c801700140058017097e41dc29b803d14e1002e002803b145a03b40b38a9b04a229c40618351001500ee21f80770075016e00b83d10836094c2eb80b0808f00141a88343003e4e7c531403ba7022a6a018c005097e00c452f803b141a04c40b5802d0d1228da01ec351003d00ee01d88fb146d00ee0188a5f07ca00ec00287a5003e29949c0816b04a20d4452d403b8062297c25f803b02d6299401e93a1141900f60fd8004807700c452f80050262283401d80050a620f94a0b84351a6e34745328a63002a1ce47fb403b9a6e4f4c3498005041e184425f86290ed64ba43a984f70a6e1c42018c4bf006210a47f380048063001431480310b421322018c02f003e10e451b843714b6501c47587bd000a421c057875f04862832017c53700e900ae3d481308047005c387832e80171d7c00f87a5014500060058001017e002c01181030d161a3492640238da61b4400580010d221a3c3458ff7200a37547dc8297299e201c462802305963a0406f80f71ff6400428a850d1a664024a17873101a5008e7e8813b2012145428d802280171a2c34686d10da6002c324802a80171a2c34686d1006214e4183818f0f521014200868f0da600bc06890bf001500be36882cb01a21014200802f066d00c6345868d0da21b4c015c7ab085200aa017c51b0259008e7fd8fd11f72533477a401181d603c450c400b8016392c2d680df1efd002e01180f701ca3dba000c68b05a60004008800b0292393a005c0110002002c164868b0a2a00bc19383231fdd00be00585170592145419c802f0da600c405d801514e500c6018852b0a7229c2018c0050a5e071a008c0110016196432e881100050046000802f00160b2434886d3002203dc0a48f451eaa0c04a4585151f1d00460058001005e0b241698691052e390472194cf100e419400885151ca10006005803b0062000428b82c90d223b6476d8301291643a201dc5170d163b9a018c02f0016145c16482d30d221a2c14b8e1d1c363884a678807118a145409d8e228003002c28b82d31c321b4c01780f70016145c169949f000200f43248eee805f002c28b868f005e0cf4017800b05921a44347868b1eea3d0c7a98301291614547bb402f85a61a3c723400b80161a3c0188f6e80171a3c01882d31c8e1b4c072802f0d1e00c42d2868b0d1a1b4436980d30056002c214843302320012017c03105a61a3c74590130d161a3c018901d00621a443478fbb0cba1b4c368868b0d1e00c401d8297005e1a0c40390650f5e069c77b851b203d00ee1648fd71fba0b247e982d31cd603947ea864901a61cc47ec88cf1fb500c616486910d161b4436982970076037c018804700b63ebc7f094cf101e1f340348fe31fca192401e851b03924ce477840698e62034c3248fe480b7011c369803b01be1a44345829700d2016c32490350f5e205486a808a80b700ec02d804700620a5c04b87c7007a07241f7807d0111025e36880d3008e00ec36980df0d221a2c346829721aa03648188fbf007a025c0fb8f2081b3))) (q (ReplayFast.packedGroup 6 0x24606b8004811302ec08440878176041a03fc02f19b901d60178bde80db00bc04a4067805e2eea032c02f1701013e0178b3c80830d9c0024037805e036a018c039005b21a400c4025800a02ec02080132219007e05d8005002e3b2c01c86f302550046010806b1f19001600280ed0061001605d8011009a007c00b8037151600140128433086a10bc52f8109054628a2012c0bb002201340028a8b0072013c03f401f897e00bc05d8011003e00e40168a3d00c24edc47587bd00ce00941e280650f0d019e05d8011005a28f49db88ef1006361a018c04d0086005c03b8067007201e4044803080cf00e431380770002066c9be880311de1e7a032c0f1151500fe01c80ea806302ec02680050033005407580aa802300bc05d803101d202ec01884bf009a006400b83e500ca01e401f8a2f095e212c3de8039002101960268019023d00c60338019824602ec0178183003e01341ae80310866016c0328019000601d401c80212109019601780bb00da007c344806480db00bc05d843f010e01b400f40198176013406780050032026401780bb087e021c00f8a1f097e0d4483b8a24803302ec04d804d087e021c0848091005e02ec21f808707a6007c31393b7016223ac1fc883707820efc1b1819b04fa288400c8d1e813702ec02680cf01320012048c0bb009a033c002809101330f4ca6e4091817610fc04380910822289a048c0bb019e10fc043804d000a0f4ca6e8123143d019e05d804d002e019c2dc800508e600e403fc0150155019e05d8067009a005c9d088fb143d019e033804d002e090401780bb003e4e84036c3511449019e05d8067006201a601f84be80cf00bc05d835d003d004601780bb003e0184008878680bb0274034405582060152028c06725b1013e02d80ee809300640fe4045805e2d1a00dc0430035002e02e800a804b000c012404180860322015c0bb0056032a01fc187009100f61ed80f8806b02ec090809b0009009600c8202803b047c00dc4bf005a2f5c313802f007212fc0168bd701b6000c03093b711de200c11a819b018e01447c5400b8176174a000c035003602ec00580011e6a072405e8025003a0b1c0e480bd052e015428a80711fe23e747ae8f4f1f4a03ec76540258392006c05d800b0002009402087c500a900960128f34803702ec0008f35003600d40e480bd05a6009201ac0010032022a00dc0010036022c00080bb003602f416983d91ed900967b681cd1e35007602e82cd0179002e0008045007900060058003003a00bc01280011f3900960058067000616843608035004a348c09a403581ea02aa00ec04f0116052c79a400b807e002c01a903900da3a84073801d205900d601f807f012200d406a80e5205d024600e800a80ff00fc005806d80da02b203ec02f018d00fe01780c7097d004e009803f0131018e0ba817b1551017e8d691de80bb07b400c401b83ce0062001c07d000600bc02e804d21de02440358116800701f404880a100be029c03f806700c6006c00140a79a16366407a8d9280bf01f403f805e814301ac048807d0142395a048c1ef0121006e689801b0ead02867ce80e71f11022602d853e803300e40448477003212fa044c02f01120544048859b097d02260448091009a055c081409180d6022625f807f0032036423b84b88087010c03b80be800300043588116808703f4044806b00ce00bc03e83ef0dbe010c1f580a3013e028497494470d26024420680e30ea61434012409d81220402034c0691c9a3e2c0728f80807700ec76f409b84de28a2047cebb1d7a0374760404f9a8a013a042c06b1cad013e033808921f6013c28084f525c617fc32e808502be01fc2ac408b809a005a042c04f02be3da494e406d809a002200ec04d0fbe43ec00e4063830614342ff405f809a15a202ec6b10001015e356800080773b8406e8ee48017002c01d903901ea405a012cf89004a03740738e8a804b3a9406f901a804301ac017806d004a005c68380eb0042015c7c580f51c95015e02b850d00be341c02e810d00e2344c001405d9b26365c0798d9880af341c02e40259a0e01740128d0700ad00966838477004a018a041cda1221901b634590910005015e041806d00ad020e035805701aa03d4010406d9f1603dc7b94069810a03540738f7e80cb0d9c1a88a388033009400c80b3014e00f6026846e804f0184032402580da0064059809b00fe02ec0418027007a000c689859303fe0134017850d058e009404580d1011e027201ec07f07de02fc1c381ff00d2437a013c0af005a029c04580a90bf217b403f80bb010e064403a858b0aae17ec03f80bb010e029c04d802703ce07cc0598515009a122c28b80b9004a0bbc19d82c30d7a00f205cd109087a0eac06082f3022902a604d80a701161434054802700b61dea054c0b300fe022c2868215013b0434088408380da0064059807f00b901b601780190166054400140198032043c03f806d00e20274041805c803301fc00c80b9008207fc0548593000504763588105805e0002054c0a9020a046601786de820b0064054807f020902e605d80390171043e08c80bb021e00647b04119860602ec0878f810efa0c0c03f80bb021e011481184c520d21de4814410f808a01c425980b88107166c3578082807b5174390803d1a510236045800102a2) (q (ReplayFast.packedGroup 5 0xda002c00f009a00140328b7b0b7200e403d812700c20f6400685090f0d003e007800504820162007c001000a01040274007800200140e4800700f216e400781931662018c0478f1a801f003c008804100d90046000800f000e01e42dc803d007201ea007c001000e01e45e48175009a2f5c03a85b9212e033c01c807b004d001e02681c9000e10d4014909728b646840348086800f003c01c8006801f003c1f281c92389003e0e4800516f62dac01987650185001e07581c900d621da002c4bf000a00e407580190072001c08e8057001d001e0008005007201ec075804d042e072403c8173002e0004060805f1d6201040624005802201fc00387e90fe200140044007802201fc0b983d90072001a008c3e5015200260268036800f03ac00a40018072001c015808b0002001e01c80130012001c075807b0022006403b800b1cad00660308018802303ac03080110033006c7ce4011809a43bc008801900822de200dc06100d63e2a009c009000e022c0218039000603c4008c04116f5000e0308003009a3e2c7ca805700221cc47c74009800e23ec05e84bf0056010c032800307a6189c20880390f3e02c403688eb07f2038441b83c1077e02b40cd827d008a01f4703400180f600fc0e480170026009404d80b7000201c4026843500de0154360805717ca01ac0044017810a392a00ac07b03c9002607584bf005e3e2a003c007007201340048043023d002610b80890012005401a8eca802b002410b808900e63b2a004c217002a00d404a8003003618349db88e911de1fc4401821b26fa059c00440159a320232004c19b0091001e0268039002a028c0048039002a010c00b807b00ee085c11880071cae010c11880830001001e04f80530e16034c0518077003e00740288006803f010c08c8105288e0fa4132838b00be02ca00ec04300ba0304050803a802b1a2401c801501e2011a00ac4330072016c00e8003012e008405286890036024475f804b01560054023401d8d1200e410b801d0122007c04ac01700f603ac0358ebf0182392a047c06b1e2102363f780a7008200da02cc0590171002e00580be8077023c04a803a800f122c02d90df000d01660208058800b1e6c002405f8176017a041c0bb010500be017808c80af00bc02b40c582160012003c183000d008e0118004818302ec37940bd805e031205cc02f0226001202cc02f00b20012039c02f00e6001205bc0bb25a901ee03d8004816700bc07f40af805e046c00240ad86c20012029c053000902a6a378004814f442c00240a1817648f204ec9250009024e0c18092813702ec05b4099817602f204ac1470009) (ReplayFast.packedGroup 3 0x302460002001c005011500060048039000a001c0008075158a01e4078800280130014045802b00820004027841b1e3e21243f8809d0011001e00280430115001601c80050b42001c03d8016800b03f40024007800a001c02d80770125001e00280230002001c03c81c9013203ac040800500be01dc006800b22c21a1c381806d08420fa41c5826500cd002e075800b00090036000804f0017002c00c400781da0016002800d000e003c06684be801f001400680b5015d003601c8001001a0134003800500f22f5c217802c801b000403c804d000a001c21780410062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38667 : (runProg 6 (evenMask 217) (s38667,get4 s38667 0) p38667).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [12] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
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
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h27 h60 h63 h64 h80 h88 h91 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u63 (R u29 (R u27 Z1566 27) 29) 63)
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u63 (R u60 (R u27 Z3006 27) 60) 63)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s38667 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3464,(R Z7717 u64 64),(R u1 Z3 1)⟩,⟨Z615,Z4694,Z615,Z615⟩,⟨(R u93 Z1484 93),Z5316,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2329,Z6662,Z2329,Z2329⟩⟩,⟨⟨Z141,Z3712,Z141,Z141⟩,⟨(R u27 Z953 27),(R Z4831 u106 106),(R u27 Z953 27),(R u27 Z953 27)⟩,⟨(R Z1791 u39 39),Z5517,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2528 49),(R Z6838 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z293,Z3988,Z293,Z293⟩,⟨(R u24 Z1108 24),Z4986,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u104 Z1963 104),(R Z5843 u106 106),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2773,Z7175,Z2773,Z2773⟩⟩,⟨⟨Z486,Z4315,Z486,Z486⟩,⟨Z1307,Z5144,Z1307,Z1307⟩,⟨Z2220,Z6258,Z2220,Z2220⟩,⟨(R (R u60 (R Z3074 u59 59) 60) u64 64),(R (R Z7455 u16 16) u80 80),(R (R u60 (R Z3074 u59 59) 60) u64 64),(R (R u60 (R Z3074 u59 59) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3545,(R (R Z7768 u59 59) u64 64),(R u65 Z28 65)⟩,⟨Z696,Z4752,Z696,Z696⟩,⟨(R u29 Z1508 29),Z5368,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2386 45),Z6743,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z178,Z3758,Z178,Z178⟩,⟨(R u24 Z994 24),(R Z4884 u106 106),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1833,Z5572,Z1833,Z1833⟩,⟨(R u49 Z2576 49),(R Z6868 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z328,Z4060,Z328,Z328⟩,⟨(R u24 Z1151 24),(R Z5037 u106 106),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u103 Z2019 103),(R Z6022 u59 59),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2819 103),Z7260,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z519,Z4384,Z519,Z519⟩,⟨Z1344,Z5194,Z1344,Z1344⟩,⟨Z2242,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2242,Z2242⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R (R Z7481 u16 16) u59 59) u80 80),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3595,(R (R Z7842 u59 59) u64 64),(R u65 Z63 65)⟩,⟨(R Z774 u80 80),Z4775,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),(R Z5424 u106 106),(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨(R u104 Z2466 104),(R (R Z6779 u16 16) u80 80),(R u104 Z2466 104),(R u104 Z2466 104)⟩⟩,⟨⟨Z194,Z3816,Z194,Z194⟩,⟨Z1017,Z4923,Z1017,Z1017⟩,⟨(R u104 Z1855 104),Z5638,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2628,(R (R Z6940 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z347,Z4145,Z347,Z347⟩,⟨(R u24 Z1202 24),Z5079,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u104 Z2070 104),Z6090,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u104 Z2872 104),(R (R Z7400 u16 16) u80 80),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R Z561 u91 91),Z4516,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R (R (R u27 Z1383 27) u31 31) u59 59),Z5226,(R (R (R u27 Z1383 27) u31 31) u59 59),(R (R (R u27 Z1383 27) u31 31) u59 59)⟩,⟨(R u60 Z2262 60),Z6426,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3337,Z7535,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3645,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z907,Z4803,Z907,Z907⟩,⟨Z1712,Z5468,Z1712,Z1712⟩,⟨(R u113 Z2510 113),Z6800,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z267,Z3868,Z267,Z267⟩,⟨(R u29 Z1044 29),Z4955,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5739,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2680 u124 124),(R (R Z7073 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4235,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u24 Z1218 24),Z5106,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2156,(R Z6162 u59 59),Z2156,Z2156⟩,⟨(R u60 Z2950 60),(R (R Z7435 u16 16) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z589,Z4575,Z589,Z589⟩,⟨(R u60 Z1429 60),Z5268,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2303 45),Z6550,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3395,Z7600,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3489,(R Z7729 u64 64),(R u1 Z11 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4734,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1489 93),Z5322,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2334 45),Z6690,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z162,Z3718,Z162,Z162⟩,⟨Z969,Z4850,Z969,Z969⟩,⟨Z1800,Z5537,Z1800,Z1800⟩,⟨(R u49 Z2532 49),(R Z6846 u59 59),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z297,Z3995,Z297,Z297⟩,⟨Z1127,(R Z5005 u106 106),Z1127,Z1127⟩,⟨Z1969,Z5962,Z1969,Z1969⟩,⟨(R u126 Z2777 126),(R (R Z7189 u16 16) u80 80),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z497,Z4332,Z497,Z497⟩,⟨Z1327,Z5153,Z1327,Z1327⟩,⟨Z2225,Z6282,Z2225,Z2225⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3563,Z7779,Z35⟩,⟨(R Z719 u80 80),Z4757,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5378,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u109 Z2409 109),Z6748,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z182,Z3762,Z182,Z182⟩,⟨Z998,Z4904,Z998,Z998⟩,⟨(R Z1840 u40 40),(R Z5601 u106 106),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2588 49),Z6878,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z332,(R Z4095 u106 106),Z332,Z332⟩,⟨Z1160,Z5047,Z1160,Z1160⟩,⟨(R u104 (R u103 Z2057 103) 104),Z6038,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R u103 Z2832 103),(R (R Z7294 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u27 Z529 27),Z4403,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨Z1350,Z5203,Z1350,Z1350⟩,⟨(R u60 Z2248 60),Z6366,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u126 Z3306 126),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3615,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4784,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1655 u80 80),Z5434,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u104 Z2478 104),(R (R Z6784 u16 16) u80 80),(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨(R u65 Z227 65),Z3823,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1024,Z4928,Z1024,Z1024⟩,⟨Z1859,(R Z5710 u106 106),Z1859,Z1859⟩,⟨Z2651,(R (R (R Z6944 u16 16) u59 59) u80 80),Z2651,Z2651⟩⟩,⟨⟨(R u24 Z359 24),Z4167,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 Z1206 24),Z5088,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u104 Z2075 104),Z6106,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u104 Z2880 104),(R (R Z7406 u16 16) u80 80),(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨Z565,Z4531,Z565,Z565⟩,⟨(R u27 Z1415 27),Z5236,(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨Z2277,(R Z6446 u64 64),Z2277,Z2277⟩,⟨Z3353,(R Z7555 u59 59),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3652,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z922,Z4809,Z922,Z922⟩,⟨Z1737,Z5477,Z1737,Z1737⟩,⟨(R u113 Z2514 113),Z6807,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z276,Z3882,Z276,Z276⟩,⟨(R u93 Z1070 93),Z4961,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1945 u40 40),Z5757,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2713 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z460,Z4256,Z460,Z460⟩,⟨(R u24 Z1222 24),Z5111,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z2160,Z6182,Z2160,Z2160⟩,⟨(R u126 Z2990 126),(R (R Z7441 u16 16) u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z594,Z4599,Z594,Z594⟩,⟨Z1450,Z5273,Z1450,Z1450⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6566 u64 64),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3433,(R Z7617 u64 64),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3496,(R Z7739 u59 59),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4738,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1494 93),(R Z5333 u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z6716 u16 16) u80 80),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z166,Z3726,Z166,Z166⟩,⟨Z985,Z4859,Z985,Z985⟩,⟨Z1818,Z5546,Z1818,Z1818⟩,⟨(R u113 Z2552 113),Z6851,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z302,Z4012,Z302,Z302⟩,⟨(R Z1142 u88 88),(R Z5014 u106 106),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u104 (R u103 Z2007 103) 104),Z5986,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨Z2783,(R (R Z7195 u16 16) u80 80),Z2783,Z2783⟩⟩,⟨⟨(R Z507 u106 106),(R Z4341 u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1331,Z5161,Z1331,Z1331⟩,⟨Z2232,(R (R Z6309 u16 16) u80 80),Z2232,Z2232⟩,⟨(R u126 (R Z3205 u125 125) 126),(R (R Z7471 u16 16) u80 80),(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3570,Z7788,(R u1 Z39 1)⟩,⟨Z724,Z4763,Z724,Z724⟩,⟨(R u93 Z1534 93),(R Z5398 u106 106),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2421 109),Z6755,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z186,Z3773,Z186,Z186⟩,⟨(R u24 Z1002 24),Z4910,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1847,(R Z5610 u106 106),Z1847,Z1847⟩,⟨(R u113 Z2604 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u103 Z336 103),Z4123,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1190,Z5060,Z1190,Z1190⟩,⟨(R u104 (R u103 Z2061 103) 104),Z6050,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R u24 Z2844 24),(R (R Z7303 u16 16) u80 80),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z542,Z4432,Z542,Z542⟩,⟨Z1356,Z5211,Z1356,Z1356⟩,⟨Z2253,Z6386,Z2253,Z2253⟩,⟨Z3319,Z7495,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4790,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5454,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2495 49),(R (R Z6789 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z256,Z3830,Z256,Z256⟩,⟨Z1031,Z4938,Z1031,Z1031⟩,⟨(R u104 Z1863 104),(R Z5718 u106 106),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2667,(R Z6991 u64 64),Z2667,Z2667⟩⟩,⟨⟨(R u104 Z383 104),Z4195,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u24 Z1210 24),Z5093,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u45 Z2084 45),Z6126,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2921 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z573,Z4539,Z573,Z573⟩,⟨(R u27 Z1419 27),Z5242,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6518,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3372,(R Z7587 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3658,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z927,Z4817,Z927,Z927⟩,⟨Z1761,Z5494,Z1761,Z1761⟩,⟨(R u113 Z2518 113),Z6812,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z284,Z3886,Z284,Z284⟩,⟨(R u93 Z1083 93),Z4969,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1949,Z5774,Z1949,Z1949⟩,⟨Z2750,Z7098,Z2750,Z2750⟩⟩,⟨⟨Z471,Z4278,Z471,Z471⟩,⟨Z1254,(R Z5120 u106 106),Z1254,Z1254⟩,⟨Z2198,Z6206,Z2198,Z2198⟩,⟨(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R Z7446 u16 16) u80 80),(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R Z3048 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z601,(R Z4651 u106 106),Z601,Z601⟩,⟨(R (R Z1461 u91 91) u124 124),(R Z5292 u106 106),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u109 Z2317 109),Z6586,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3452,Z7688,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3505,Z7755,(R u65 Z24 65)⟩,⟨(R Z692 u16 16),(R Z4744 u106 106),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1502 29),Z5347,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R (R Z6733 u16 16) u80 80),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z174,Z3738,Z174,Z174⟩,⟨(R u24 Z990 24),Z4864,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1826,Z5555,Z1826,Z1826⟩,⟨(R u113 Z2556 113),(R Z6855 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z317,Z4031,Z317,Z317⟩,⟨Z1146,(R Z5022 u106 106),Z1146,Z1146⟩,⟨(R u104 (R u103 Z2011 103) 104),Z6006,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨(R u63 Z2805 63),(R (R (R Z7200 u16 16) u59 59) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R Z511 u106 106),Z4352,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1337,Z5178,Z1337,Z1337⟩,⟨Z2238,(R (R Z6326 u16 16) u80 80),Z2238,Z2238⟩,⟨(R u126 (R Z3209 u125 125) 126),(R (R Z7476 u16 16) u80 80),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3578,(R Z7822 u64 64),(R u1 Z43 1)⟩,⟨Z767,Z4770,Z767,Z767⟩,⟨(R u93 Z1582 93),Z5418,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6764 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z190,Z3800,Z190,Z190⟩,⟨(R u24 Z1006 24),Z4915,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u104 Z1851 104),Z5620,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2614 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z343,Z4132,Z343,Z343⟩,⟨(R Z1197 u88 88),(R Z5066 u106 106),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u104 (R u103 Z2065 103) 104),Z6074,(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨Z2867,(R Z7331 u64 64),Z2867,Z2867⟩⟩,⟨⟨Z551,Z4452,Z551,Z551⟩,⟨(R u27 Z1363 27),Z5217,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u60 Z2258 60),Z6406,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3325,(R Z7521 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3639,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z900,Z4795,Z900,Z900⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5459,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2506 113),Z6793,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z263,Z3861,Z263,Z263⟩,⟨(R Z1038 u88 88),Z4947,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5732 u106 106),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2676 u124 124),(R (R Z7068 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4219,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u24 Z1214 24),Z5098,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R Z2133 u106 106),Z6146,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2934 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z580,(R Z4564 u106 106),Z580,Z580⟩,⟨(R u60 (R u27 Z1423 27) 60),(R Z5261 u106 106),(R u60 (R u27 Z1423 27) 60),(R u60 (R u27 Z1423 27) 60)⟩,⟨(R u45 Z2298 45),Z6534,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3382,Z7593,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3675,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z933,Z4822,Z933,Z933⟩,⟨(R Z1786 u39 39),Z5511,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2523 49),Z6829,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z289,Z3979,Z289,Z289⟩,⟨(R u24 Z1096 24),Z4975,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u104 Z1954 104),Z5802,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2764,(R Z7143 u59 59),Z2764,Z2764⟩⟩,⟨⟨Z477,Z4295,Z477,Z477⟩,⟨(R u93 Z1286 93),Z5139,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2215 u59 59),(R (R Z6234 u16 16) u80 80),(R Z2215 u59 59),(R Z2215 u59 59)⟩,⟨(R u60 Z3067 60),(R (R Z7450 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z611,Z4675,Z611,Z611⟩,⟨(R u29 Z1469 29),Z5299,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2322 109),Z6630,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3458,Z7699,Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3465,(R Z7721 u59 59),(R u1 Z4 1)⟩,⟨(R Z616 u80 80),Z4695,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1485 93),Z5317,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2330 45),(R Z6666 u59 59),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z158,Z3713,Z158,Z158⟩,⟨(R u27 Z954 27),Z4833,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u103 Z1796 103),Z5532,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2529 49),Z6839,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z294,Z3990,Z294,Z294⟩,⟨(R u24 Z1111 24),Z4987,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u104 Z1965 104),Z5853,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u126 Z2774 126),Z7181,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z488,Z4316,Z488,Z488⟩,⟨Z1321,Z5148,Z1321,Z1321⟩,⟨Z2222,Z6266,Z2222,Z2222⟩,⟨(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R Z7456 u16 16) u80 80),(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3546,Z7776,(R u65 Z30 65)⟩,⟨Z714,Z4753,Z714,Z714⟩,⟨(R u93 Z1527 93),(R Z5375 u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6744,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z179,Z3759,Z179,Z179⟩,⟨(R u24 Z995 24),(R Z4885 u106 106),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1834,Z5577,Z1834,Z1834⟩,⟨(R u49 Z2578 49),(R Z6872 u59 59),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z329,Z4083,Z329,Z329⟩,⟨(R u24 Z1154 24),(R Z5038 u106 106),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u103 Z2021 103),(R Z6026 u64 64),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2820,(R Z7263 u59 59),Z2820,Z2820⟩⟩,⟨⟨(R u27 Z522 27),Z4386,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1347,Z5197,Z1347,Z1347⟩,⟨Z2243,Z6350,Z2243,Z2243⟩,⟨(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63),(R (R (R Z7484 u16 16) u59 59) u80 80),(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63),(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3596,(R (R Z7852 u59 59) u64 64),(R u65 Z64 65)⟩,⟨Z776,(R Z4777 u106 106),Z776,Z776⟩,⟨Z1639,Z5426,Z1639,Z1639⟩,⟨(R u104 Z2469 104),(R (R Z6780 u16 16) u80 80),(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨(R u1 Z195 1),Z3817,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1018,Z4924,Z1018,Z1018⟩,⟨(R u104 Z1856 104),Z5639,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u60 Z2645 60),(R (R Z6941 u16 16) u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z353,Z4151,Z353,Z353⟩,⟨(R u24 Z1203 24),(R Z5081 u106 106),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u104 Z2071 104),(R Z6094 u59 59),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u104 Z2874 104),(R (R Z7401 u16 16) u80 80),(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨(R Z562 u91 91),Z4519,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R (R (R u27 Z1385 27) u31 31) u59 59),(R Z5228 u106 106),(R (R (R u27 Z1385 27) u31 31) u59 59),(R (R (R u27 Z1385 27) u31 31) u59 59)⟩,⟨Z2264,Z6430,Z2264,Z2264⟩,⟨Z3339,Z7536,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3647,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z908,Z4804,Z908,Z908⟩,⟨Z1723,Z5469,Z1723,Z1723⟩,⟨(R u113 Z2511 113),Z6802,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z268,Z3875,Z268,Z268⟩,⟨(R u29 Z1056 29),Z4956,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1924,Z5743,Z1924,Z1924⟩,⟨Z2681,(R (R Z7075 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z447 65),Z4236,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u24 Z1219 24),(R Z5108 u106 106),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2157,Z6170,Z2157,Z2157⟩,⟨(R u60 Z2961 60),(R (R Z7437 u16 16) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R Z590 u16 16),Z4576,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u60 Z1431 60),(R Z5270 u106 106),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2305 45),Z6554,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3417,Z7601,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3491,(R (R Z7732 u59 59) u64 64),(R u1 Z14 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4735,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1490 93),Z5323,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2336 45),(R Z6694 u59 59),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z163,Z3719,Z163,Z163⟩,⟨Z972,(R Z4852 u106 106),Z972,Z972⟩,⟨(R u103 Z1808 103),Z5538,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2549 113),(R Z6847 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z298,Z3996,Z298,Z298⟩,⟨Z1128,Z5006,Z1128,Z1128⟩,⟨Z1975,(R (R Z5970 u16 16) u80 80),Z1975,Z1975⟩,⟨(R u126 Z2778 126),(R (R Z7191 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z499,Z4333,Z499,Z499⟩,⟨Z1328,(R Z5158 u106 106),Z1328,Z1328⟩,⟨Z2229,(R (R Z6294 u16 16) u80 80),Z2229,Z2229⟩,⟨(R u126 Z3195 126),(R (R Z7468 u16 16) u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3564,(R Z7780 u59 59),(R u1 Z36 1)⟩,⟨(R Z720 u80 80),Z4758,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1531 93),(R Z5383 u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6749 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z183,Z3763,Z183,Z183⟩,⟨Z999,Z4906,Z999,Z999⟩,⟨(R Z1844 u40 40),Z5602,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u49 Z2591 49),(R Z6879 u59 59),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u103 Z333 103),Z4103,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1161,Z5057,Z1161,Z1161⟩,⟨(R u104 (R u103 Z2058 103) 104),(R (R Z6042 u16 16) u80 80),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R Z2835 u127 127),(R (R Z7296 u16 16) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u27 Z531 27),Z4404,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1353,Z5204,Z1353,Z1353⟩,⟨(R u60 Z2250 60),Z6374,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R (R (R Z7488 u16 16) u59 59) u64 64) u80 80),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3616,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4785,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5436 u106 106),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R Z2484 u80 80),(R (R Z6786 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u65 Z232 65),Z3824,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1025,(R Z4930 u106 106),Z1025,Z1025⟩,⟨Z1860,Z5711,Z1860,Z1860⟩,⟨Z2660,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2660,Z2660⟩⟩,⟨⟨(R u24 Z365 24),Z4171,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1207 24),Z5089,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u104 Z2076 104),(R (R Z6110 u16 16) u80 80),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u104 Z2883 104),(R (R Z7408 u16 16) u80 80),(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨Z567,Z4534,Z567,Z567⟩,⟨(R u27 Z1416 27),Z5237,(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨Z2286,Z6494,Z2286,Z2286⟩,⟨Z3355,(R Z7556 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3653,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z923,Z4813,Z923,Z923⟩,⟨Z1757,(R Z5488 u106 106),Z1757,Z1757⟩,⟨(R u113 Z2515 113),Z6808,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z281,Z3883,Z281,Z281⟩,⟨(R u93 Z1076 93),Z4962,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1946 u40 40),(R Z5768 u106 106),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2714 113),(R (R Z7079 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z465,Z4258,Z465,Z465⟩,⟨(R u24 Z1223 24),Z5116,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2161,Z6190,Z2161,Z2161⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R (R Z7442 u16 16) u59 59) u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z595,Z4603,Z595,Z595⟩,⟨Z1451,(R Z5278 u106 106),Z1451,Z1451⟩,⟨(R u109 Z2313 109),Z6574,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3434,(R Z7621 u59 59),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3498,(R Z7740 u64 64),(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4740,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1496 93),Z5335,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2359 109),Z6720,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z167,Z3733,Z167,Z167⟩,⟨(R Z986 u91 91),(R Z4861 u106 106),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1820,Z5547,Z1820,Z1820⟩,⟨(R u113 Z2553 113),Z6852,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z305,Z4015,Z305,Z305⟩,⟨(R Z1143 u88 88),Z5015,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u104 (R u103 Z2008 103) 104),Z5990,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨Z2787,(R (R Z7196 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z508 u106 106),(R Z4343 u106 106),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1333,(R Z5172 u106 106),Z1333,Z1333⟩,⟨Z2235,(R (R Z6310 u16 16) u80 80),Z2235,Z2235⟩,⟨(R u126 (R Z3206 u125 125) 126),(R (R (R Z7472 u16 16) u59 59) u80 80),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3572,(R Z7790 u64 64),(R u1 Z40 1)⟩,⟨(R Z746 u16 16),Z4764,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5399 u106 106),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6759,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z187,Z3793,Z187,Z187⟩,⟨Z1003,Z4911,Z1003,Z1003⟩,⟨Z1848,Z5612,Z1848,Z1848⟩,⟨(R u113 Z2605 113),(R (R Z6917 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z340,Z4126,Z340,Z340⟩,⟨Z1193,Z5062,Z1193,Z1193⟩,⟨(R u104 (R u103 Z2062 103) 104),Z6058,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨(R u24 Z2847 24),(R (R (R Z7305 u16 16) u59 59) u80 80),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z543,(R Z4443 u106 106),Z543,Z543⟩,⟨Z1357,Z5212,Z1357,Z1357⟩,⟨(R u60 Z2254 60),Z6390,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3320,(R Z7499 u59 59),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z87,Z3632,Z87,Z87⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4792 u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5455,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2497 49),(R (R Z6790 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z258,Z3854,Z258,Z258⟩,⟨Z1035,Z4941,Z1035,Z1035⟩,⟨Z1864,Z5719,Z1864,Z1864⟩,⟨Z2670,(R Z7033 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R u104 Z386 104),Z4211,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u24 Z1211 24),(R Z5095 u106 106),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R u45 Z2089 45),Z6130,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u113 Z2927 113),(R (R Z7413 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z574,Z4555,Z574,Z574⟩,⟨(R u60 (R u27 Z1420 27) 60),Z5243,(R u60 (R u27 Z1420 27) 60),(R u60 (R u27 Z1420 27) 60)⟩,⟨(R Z2293 u124 124),(R Z6529 u64 64),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3373,Z7588,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3671,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z930,(R Z4819 u106 106),Z930,Z930⟩,⟨(R Z1762 u106 106),Z5495,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2519 113),Z6815,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z285,Z3922,Z285,Z285⟩,⟨(R u93 Z1088 93),Z4970,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1950 u40 40),Z5779,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2756 u62 62),(R Z7106 u64 64),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z472,Z4280,Z472,Z472⟩,⟨(R u29 (R u27 Z1255 27) 29),Z5122,(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨(R Z2210 u59 59),Z6210,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨(R (R Z3049 u91 91) u124 124),(R (R Z7447 u16 16) u80 80),(R (R Z3049 u91 91) u124 124),(R (R Z3049 u91 91) u124 124)⟩⟩,⟨⟨Z605,(R Z4655 u106 106),Z605,Z605⟩,⟨(R (R Z1462 u91 91) u124 124),(R Z5293 u106 106),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u109 Z2318 109),Z6590,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3454,Z7691,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3506,(R Z7758 u64 64),(R u65 Z25 65)⟩,⟨(R Z693 u16 16),Z4746,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1503 29),Z5348,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2382,Z6734,Z2382,Z2382⟩⟩,⟨⟨Z175,Z3739,Z175,Z175⟩,⟨Z991,(R Z4869 u106 106),Z991,Z991⟩,⟨Z1827,(R Z5566 u106 106),Z1827,Z1827⟩,⟨(R u113 Z2557 113),Z6863,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z321,Z4032,Z321,Z321⟩,⟨(R Z1147 u88 88),Z5024,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u104 (R u103 Z2013 103) 104),Z6010,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R Z2810 u39 39),(R (R (R Z7201 u16 16) u64 64) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z512,Z4354,Z512,Z512⟩,⟨Z1341,Z5179,Z1341,Z1341⟩,⟨Z2239,(R (R Z6330 u16 16) u80 80),Z2239,Z2239⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R (R Z7477 u16 16) u59 59) u80 80),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3589,(R Z7826 u64 64),(R u1 Z44 1)⟩,⟨(R Z771 u80 80),Z4771,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1593 93),Z5420,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6766,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z191,Z3810,Z191,Z191⟩,⟨(R u24 Z1007 24),Z4916,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1852,Z5621,Z1852,Z1852⟩,⟨(R u113 Z2615 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u103 Z344 103),Z4134,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1198 u88 88),Z5068,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u104 (R u103 Z2066 103) 104),Z6078,(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨Z2868,(R Z7369 u64 64),Z2868,Z2868⟩⟩,⟨⟨Z556,Z4455,Z556,Z556⟩,⟨(R u27 Z1368 27),Z5218,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u60 Z2259 60),Z6410,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3328,(R Z7530 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3641,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z904,Z4799,Z904,Z904⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5460,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2507 113),Z6795,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z264,Z3863,Z264,Z264⟩,⟨(R Z1040 u88 88),Z4948,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u109 Z1905 109),(R Z5733 u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2677,(R (R Z7069 u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z434 65),(R Z4227 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u24 Z1215 24),Z5102,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2150,Z6150,Z2150,Z2150⟩,⟨(R u113 Z2939 113),(R (R (R Z7421 u16 16) u59 59) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z581,Z4567,Z581,Z581⟩,⟨Z1425,Z5262,Z1425,Z1425⟩,⟨(R u45 Z2299 45),Z6541,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3384,(R Z7595 u59 59),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3707,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z934,Z4827,Z934,Z934⟩,⟨(R Z1787 u39 39),Z5512,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2524 49),Z6830,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z290,Z3980,Z290,Z290⟩,⟨(R u24 Z1099 24),Z4980,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1957,Z5803,Z1957,Z1957⟩,⟨(R u126 Z2769 126),(R Z7157 u64 64),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z478,Z4296,Z478,Z478⟩,⟨(R u93 Z1287 93),(R Z5141 u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2217,Z6238,Z2217,Z2217⟩,⟨(R u60 Z3068 60),(R (R (R Z7451 u16 16) u59 59) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z612 u80 80),Z4676,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1471 29),Z5303,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2324 109),Z6638,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3460,(R Z7704 u64 64),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3467,(R Z7726 u64 64),(R u1 Z7 1)⟩,⟨(R Z617 u80 80),Z4696,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1486 93),Z5318,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2331 45),Z6674,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z159,Z3715,Z159,Z159⟩,⟨Z959,Z4834,Z959,Z959⟩,⟨(R u103 Z1798 103),(R Z5535 u106 106),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2530 49),Z6841,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z295,Z3991,Z295,Z295⟩,⟨Z1114,Z5002,Z1114,Z1114⟩,⟨(R u104 Z1966 104),Z5954,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u126 Z2775 126),Z7182,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z491,Z4317,Z491,Z491⟩,⟨Z1322,(R Z5150 u106 106),Z1322,Z1322⟩,⟨Z2223,Z6270,Z2223,Z2223⟩,⟨(R u60 (R Z3076 u59 59) 60),(R (R Z7458 u16 16) u80 80),(R u60 (R Z3076 u59 59) 60),(R u60 (R Z3076 u59 59) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3547,Z7777,(R u65 Z32 65)⟩,⟨Z715,Z4754,Z715,Z715⟩,⟨(R u93 Z1528 93),Z5376,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2395 45),Z6745,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z180,Z3760,Z180,Z180⟩,⟨(R u24 Z996 24),Z4889,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1838,Z5598,Z1838,Z1838⟩,⟨(R u49 Z2579 49),(R Z6873 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u103 Z330 103),Z4084,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u24 Z1155 24),Z5042,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u103 Z2022 103),Z6030,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2823 103),(R Z7264 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u27 Z524 27),Z4387,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1348,Z5198,Z1348,Z1348⟩,⟨Z2244,Z6358,Z2244,Z2244⟩,⟨(R u126 Z3304 126),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3613,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4779,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5427,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u104 Z2472 104),(R (R Z6782 u16 16) u80 80),(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨(R u65 Z221 65),Z3818,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1019,Z4926,Z1019,Z1019⟩,⟨(R u104 Z1857 104),Z5643,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u60 Z2646 60),(R (R Z6942 u16 16) u80 80),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z354,Z4155,Z354,Z354⟩,⟨(R u24 Z1204 24),Z5083,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u104 Z2072 104),(R Z6098 u64 64),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z2877,(R (R Z7404 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨(R Z563 u91 91),(R Z4525 u106 106),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨Z1413,Z5230,Z1413,Z1413⟩,⟨Z2273,Z6434,Z2273,Z2273⟩,⟨Z3351,(R Z7538 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3649,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z920,(R Z4806 u106 106),Z920,Z920⟩,⟨Z1735,(R Z5474 u106 106),Z1735,Z1735⟩,⟨(R u113 Z2512 113),Z6803,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z270,Z3880,Z270,Z270⟩,⟨(R u29 Z1057 29),Z4957,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1943,(R Z5754 u106 106),Z1943,Z1943⟩,⟨(R u49 Z2682 49),(R (R Z7076 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z455,Z4239,Z455,Z455⟩,⟨(R u24 Z1220 24),Z5109,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2158,(R (R Z6174 u16 16) u80 80),Z2158,Z2158⟩,⟨(R u60 Z2962 60),(R (R Z7438 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4595 u106 106),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u60 Z1432 60),Z5271,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2306 45),Z6558,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3422,(R Z7604 u64 64),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3493,Z7734,(R u1 Z18 1)⟩,⟨(R u45 (R u29 Z638 29) 45),Z4736,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1491 93),Z5329,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2338 45),(R Z6698 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z164,Z3722,Z164,Z164⟩,⟨(R Z983 u91 91),Z4854,(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R u103 Z1809 103),Z5542,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2550 113),Z6849,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z299,Z4010,Z299,Z299⟩,⟨Z1131,Z5007,Z1131,Z1131⟩,⟨(R u104 (R u103 Z2004 103) 104),Z5974,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2779,(R (R Z7192 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z502,Z4334,Z502,Z502⟩,⟨Z1329,Z5159,Z1329,Z1329⟩,⟨Z2230,(R (R Z6298 u16 16) u80 80),Z2230,Z2230⟩,⟨(R u126 Z3196 126),(R (R Z7469 u16 16) u80 80),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3566,(R Z7781 u64 64),(R u1 Z37 1)⟩,⟨(R Z721 u80 80),Z4759,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1532 93),Z5385,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2412 109),Z6750,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z184,Z3764,Z184,Z184⟩,⟨(R u24 Z1000 24),Z4907,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u104 Z1845 104),Z5603,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2602 113),(R (R Z6883 u59 59) u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z334,Z4104,Z334,Z334⟩,⟨Z1167,Z5058,Z1167,Z1167⟩,⟨(R u104 (R u103 Z2059 103) 104),Z6045,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨Z2840,(R (R Z7298 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z534,Z4408,Z534,Z534⟩,⟨Z1354,Z5208,Z1354,Z1354⟩,⟨Z2251,Z6378,Z2251,Z2251⟩,⟨Z3317,Z7490,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3618,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4788,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5438,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2490 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z244,Z3825,Z244,Z244⟩,⟨Z1029,Z4932,Z1029,Z1029⟩,⟨(R u104 Z1861 104),Z5712,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2661,Z6948,Z2661,Z2661⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4172,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u24 Z1208 24),Z5091,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u104 Z2082 104),Z6114,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R Z2888 u88 88),(R (R (R Z7409 u16 16) u59 59) u80 80),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z568,Z4535,Z568,Z568⟩,⟨(R u60 (R u27 Z1417 27) 60),Z5238,(R u60 (R u27 Z1417 27) 60),(R u60 (R u27 Z1417 27) 60)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6498,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3357,Z7582,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3654,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z924,Z4815,Z924,Z924⟩,⟨(R Z1759 u106 106),(R Z5489 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2516 113),Z6809,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z282,Z3884,Z282,Z282⟩,⟨(R u93 Z1077 93),Z4966,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1947 u40 40),(R Z5769 u106 106),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R Z2731 u125 125),(R (R (R Z7080 u16 16) u59 59) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z466,Z4272,Z466,Z466⟩,⟨(R u24 Z1224 24),Z5117,(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z2162,Z6194,Z2162,Z2162⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R (R Z7443 u16 16) u64 64) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z599,Z4604,Z599,Z599⟩,⟨Z1453,Z5280,Z1453,Z1453⟩,⟨(R u109 Z2314 109),Z6578,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3437,(R Z7622 u64 64),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3500,Z7748,(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4741,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5336,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6726,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z172,Z3735,Z172,Z172⟩,⟨(R Z988 u91 91),Z4862,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1821,(R Z5552 u106 106),Z1821,Z1821⟩,⟨(R u113 Z2554 113),Z6853,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z308,(R Z4023 u106 106),Z308,Z308⟩,⟨(R Z1144 u88 88),Z5016,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u104 (R u103 Z2009 103) 104),Z5994,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u63 Z2796 63),(R (R Z7198 u16 16) u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R Z509 u106 106),Z4349,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1335,(R Z5173 u106 106),Z1335,Z1335⟩,⟨Z2236,(R (R Z6314 u16 16) u80 80),Z2236,Z2236⟩,⟨(R u126 (R Z3207 u125 125) 126),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3574,(R Z7793 u64 64),(R u1 Z41 1)⟩,⟨(R (R Z747 u16 16) u31 31),Z4768,(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5403,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2435,Z6760,Z2435,Z2435⟩⟩,⟨⟨Z188,Z3794,Z188,Z188⟩,⟨Z1004,Z4912,Z1004,Z1004⟩,⟨(R u104 Z1849 104),Z5613,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2612 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u103 Z341 103),Z4128,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1195 u88 88),Z5063,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u104 (R u103 Z2063 103) 104),Z6062,(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨(R u24 Z2853 24),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z545,Z4450,Z545,Z545⟩,⟨Z1358,Z5213,Z1358,Z1358⟩,⟨Z2255,(R Z6394 u59 59),Z2255,Z2255⟩,⟨Z3321,(R Z7500 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z88,Z3633,Z88,Z88⟩,⟨Z883,Z4793,Z883,Z883⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5457 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2498 49),(R (R (R Z6791 u16 16) u59 59) u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z261,Z3859,Z261,Z261⟩,⟨(R Z1036 u88 88),Z4942,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1868,Z5720,Z1868,Z1868⟩,⟨Z2673,(R (R Z7038 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨(R u104 Z392 104),Z4213,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u24 Z1212 24),Z5096,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u109 Z2121 109),Z6134,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2928 113),(R (R Z7416 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z575,(R Z4562 u106 106),Z575,Z575⟩,⟨(R u27 Z1421 27),Z5258,(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6530 u64 64),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3375,Z7590,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3672,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z931,Z4820,Z931,Z931⟩,⟨(R Z1763 u106 106),Z5499,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2521 113),(R Z6816 u59 59),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z287,Z3975,Z287,Z287⟩,⟨Z1091,(R Z4972 u106 106),Z1091,Z1091⟩,⟨(R u104 Z1951 104),(R Z5797 u106 106),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2757,(R Z7127 u64 64),Z2757,Z2757⟩⟩,⟨⟨Z475,(R Z4288 u106 106),Z475,Z475⟩,⟨(R u29 (R u27 Z1266 27) 29),Z5123,(R u29 (R u27 Z1266 27) 29),(R u29 (R u27 Z1266 27) 29)⟩,⟨Z2211,Z6214,Z2211,Z2211⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R Z7448 u16 16) u80 80),(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z606,(R Z4656 u106 106),Z606,Z606⟩,⟨(R (R Z1463 u91 91) u124 124),(R Z5294 u106 106),(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u109 Z2319 109),(R Z6594 u59 59),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3455,(R Z7695 u59 59),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3517,(R Z7762 u64 64),(R u65 Z26 65)⟩,⟨(R Z694 u16 16),Z4747,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1505 29),Z5363,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2383 45),Z6735,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z176,Z3741,Z176,Z176⟩,⟨Z992,Z4871,Z992,Z992⟩,⟨Z1828,(R Z5567 u106 106),Z1828,Z1828⟩,⟨(R u113 Z2558 113),Z6864,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z323 u39 39),Z4035,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1148,Z5025,Z1148,Z1148⟩,⟨(R u103 Z2015 103),Z6014,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2816 103),Z7224,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u27 Z515 27),Z4355,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1342,Z5183,Z1342,Z1342⟩,⟨Z2240,(R (R Z6334 u16 16) u80 80),Z2240,Z2240⟩,⟨(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64),(R (R (R Z7478 u16 16) u64 64) u80 80),(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3591,(R Z7829 u64 64),(R u1 Z45 1)⟩,⟨(R Z772 u80 80),Z4773,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1604 u91 91) u127 127),Z5421,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6770,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z192,Z3811,Z192,Z192⟩,⟨(R u24 Z1008 24),Z4917,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1853,(R Z5633 u106 106),Z1853,Z1853⟩,⟨(R u113 Z2616 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4135,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1199 u88 88),Z5069,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u104 Z2068 104),Z6082,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u104 Z2869 104),(R Z7382 u64 64),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R Z559 u91 91),Z4513,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R (R u27 Z1381 27) u31 31),Z5224,(R (R u27 Z1381 27) u31 31),(R (R u27 Z1381 27) u31 31)⟩,⟨Z2260,Z6414,Z2260,Z2260⟩,⟨Z3333,Z7532,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3642,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z905,Z4800,Z905,Z905⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5464,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2508 113),Z6797,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z265,Z3864,Z265,Z265⟩,⟨(R Z1041 u88 88),Z4952,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u109 Z1906 109),(R Z5734 u106 106),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2678 u124 124),(R (R Z7071 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4231,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u24 Z1216 24),Z5104,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2151,Z6154,Z2151,Z2151⟩,⟨(R Z2942 u125 125),(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z585,Z4571,Z585,Z585⟩,⟨(R u60 Z1426 60),Z5263,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2301 45),Z6542,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3385,(R Z7596 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3708,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z936,Z4828,Z936,Z936⟩,⟨(R Z1788 u39 39),(R Z5514 u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2525 49),Z6832,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z291,Z3983,Z291,Z291⟩,⟨Z1101,Z4981,Z1101,Z1101⟩,⟨(R u104 Z1961 104),Z5807,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2770,(R (R Z7172 u59 59) u64 64),Z2770,Z2770⟩⟩,⟨⟨Z480,Z4300,Z480,Z480⟩,⟨(R u93 Z1299 93),Z5142,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2218,Z6242,Z2218,Z2218⟩,⟨(R u60 Z3072 60),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z613 u80 80),Z4679,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1477 29),Z5313,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2326 109),Z6654,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3462,Z7712,Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3488,(R Z7728 u59 59),(R u1 Z8 1)⟩,⟨Z618,Z4733,Z618,Z618⟩,⟨(R u93 Z1487 93),(R Z5320 u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2333 45),Z6678,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z160,Z3716,Z160,Z160⟩,⟨Z968,Z4849,Z968,Z968⟩,⟨Z1799,Z5536,Z1799,Z1799⟩,⟨(R u49 Z2531 49),Z6842,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z296,Z3992,Z296,Z296⟩,⟨Z1120,Z5003,Z1120,Z1120⟩,⟨Z1968,Z5958,Z1968,Z1968⟩,⟨Z2776,(R (R Z7188 u16 16) u80 80),Z2776,Z2776⟩⟩,⟨⟨Z496,Z4319,Z496,Z496⟩,⟨Z1323,Z5152,Z1323,Z1323⟩,⟨Z2224,Z6278,Z2224,Z2224⟩,⟨(R (R u60 (R Z3077 u59 59) 60) u64 64),(R (R (R Z7459 u16 16) u59 59) u80 80),(R (R u60 (R Z3077 u59 59) 60) u64 64),(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3550,Z7778,(R u65 Z34 65)⟩,⟨(R Z718 u80 80),Z4755,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1529 93),Z5377,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6746 u59 59),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨Z181,Z3761,Z181,Z181⟩,⟨Z997,Z4894,Z997,Z997⟩,⟨(R Z1839 u40 40),Z5599,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u49 Z2587 49),Z6875,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z331,Z4087,Z331,Z331⟩,⟨(R u24 Z1158 24),Z5043,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u103 Z2029 103),Z6034,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2829 103),(R Z7276 u59 59),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z525,Z4388,Z525,Z525⟩,⟨Z1349,(R Z5201 u106 106),Z1349,Z1349⟩,⟨(R u60 Z2245 60),Z6362,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u126 Z3305 126),(R (R (R Z7486 u16 16) u59 59) u80 80),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3614,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4780,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1654 u88 88),Z5432,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u104 Z2475 104),(R (R Z6783 u16 16) u80 80),(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨(R u65 Z226 65),Z3821,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1023,Z4927,Z1023,Z1023⟩,⟨Z1858,Z5708,Z1858,Z1858⟩,⟨(R u60 Z2648 60),(R (R Z6943 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4163 u106 106),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 Z1205 24),Z5084,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u104 Z2074 104),Z6102,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u104 Z2878 104),(R (R Z7405 u16 16) u80 80),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R Z564 u91 91),(R Z4527 u106 106),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u27 Z1414 27),Z5231,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨Z2275,Z6438,Z2275,Z2275⟩,⟨Z3352,(R Z7551 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3651,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z921,Z4808,Z921,Z921⟩,⟨Z1736,Z5476,Z1736,Z1736⟩,⟨(R u113 Z2513 113),(R Z6805 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z275,Z3881,Z275,Z275⟩,⟨Z1065,(R Z4959 u106 106),Z1065,Z1065⟩,⟨Z1944,Z5756,Z1944,Z1944⟩,⟨(R u113 Z2708 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z459,Z4254,Z459,Z459⟩,⟨(R u24 Z1221 24),Z5110,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2159,Z6178,Z2159,Z2159⟩,⟨(R u126 Z2979 126),(R (R Z7440 u16 16) u80 80),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z593,(R Z4596 u106 106),Z593,Z593⟩,⟨(R u60 Z1433 60),Z5272,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2308 45),(R Z6562 u59 59),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3427,Z7612,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3495,Z7735,(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4737,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1493 93),Z5330,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2357 109),(R (R Z6710 u59 59) u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z165,Z3725,Z165,Z165⟩,⟨(R Z984 u91 91),Z4855,(R Z984 u91 91),(R Z984 u91 91)⟩,⟨Z1815,(R Z5544 u106 106),Z1815,Z1815⟩,⟨(R u113 Z2551 113),Z6850,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z300,Z4011,Z300,Z300⟩,⟨Z1140,Z5008,Z1140,Z1140⟩,⟨(R u104 (R u103 Z2006 103) 104),Z5978,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R u126 Z2780 126),(R (R Z7193 u16 16) u80 80),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z506,Z4336,Z506,Z506⟩,⟨Z1330,Z5160,Z1330,Z1330⟩,⟨Z2231,(R (R Z6306 u16 16) u80 80),Z2231,Z2231⟩,⟨(R u126 Z3198 126),(R (R Z7470 u16 16) u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3569,(R Z7786 u64 64),(R u1 Z38 1)⟩,⟨Z722,(R Z4761 u106 106),Z722,Z722⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5386,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6751,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z185,Z3765,Z185,Z185⟩,⟨(R u24 Z1001 24),Z4908,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1846,Z5604,Z1846,Z1846⟩,⟨(R u113 Z2603 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u103 Z335 103),Z4107,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1186,Z5059,Z1186,Z1186⟩,⟨(R u104 (R u103 Z2060 103) 104),Z6046,(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨Z2841,(R (R Z7300 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z539,Z4431,Z539,Z539⟩,⟨Z1355,Z5209,Z1355,Z1355⟩,⟨(R u60 Z2252 60),Z6382,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3318,Z7492,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3619,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4789,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5439,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2491 49),(R (R Z6788 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z247,Z3829,Z247,Z247⟩,⟨Z1030,Z4933,Z1030,Z1030⟩,⟨(R u104 Z1862 104),Z5713,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2664,Z6987,Z2664,Z2664⟩⟩,⟨⟨Z380,Z4175,Z380,Z380⟩,⟨(R u24 Z1209 24),Z5092,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2083,Z6118,Z2083,Z2083⟩,⟨Z2893,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z569,Z4536,Z569,Z569⟩,⟨(R u27 Z1418 27),(R Z5240 u106 106),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6510,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3359,(R Z7586 u59 59),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3656,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z926,Z4816,Z926,Z926⟩,⟨(R Z1760 u106 106),(R Z5490 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2517 113),Z6811,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z283,Z3885,Z283,Z283⟩,⟨(R u93 Z1082 93),Z4968,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1948 u40 40),(R Z5770 u106 106),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2734,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z469,Z4276,Z469,Z469⟩,⟨(R u24 Z1226 24),Z5118,(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨Z2189,Z6198,Z2189,Z2189⟩,⟨(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R Z7444 u16 16) u80 80),(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z3047 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z600,Z4607,Z600,Z600⟩,⟨Z1456,Z5281,Z1456,Z1456⟩,⟨(R u109 Z2315 109),Z6582,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3451,Z7623,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3501,(R Z7753 u64 64),(R u65 Z23 65)⟩,⟨Z671,Z4742,Z671,Z671⟩,⟨(R u29 Z1501 29),Z5342,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2364 109),Z6731,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z173,Z3737,Z173,Z173⟩,⟨Z989,Z4863,Z989,Z989⟩,⟨Z1822,Z5554,Z1822,Z1822⟩,⟨(R u113 Z2555 113),(R Z6854 u59 59),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z314,Z4029,Z314,Z314⟩,⟨(R Z1145 u88 88),Z5017,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u104 (R u103 Z2010 103) 104),Z6002,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R u63 Z2802 63),(R (R Z7199 u16 16) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R Z510 u106 106),Z4351,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1336,(R Z5174 u106 106),Z1336,Z1336⟩,⟨Z2237,(R (R Z6322 u16 16) u80 80),Z2237,Z2237⟩,⟨(R u126 (R Z3208 u125 125) 126),(R (R Z7475 u16 16) u80 80),(R u126 (R Z3208 u125 125) 126),(R u126 (R Z3208 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3575,(R (R Z7796 u59 59) u64 64),(R u1 Z42 1)⟩,⟨(R (R Z748 u16 16) u31 31),Z4769,(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R u93 Z1581 93),Z5408,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z6763 u64 64),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨Z189,Z3799,Z189,Z189⟩,⟨Z1005,(R Z4914 u106 106),Z1005,Z1005⟩,⟨(R u104 Z1850 104),(R Z5618 u106 106),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2613 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u103 Z342 103),Z4130,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1196 u88 88),Z5064,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u104 (R u103 Z2064 103) 104),Z6066,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨(R (R Z2861 u40 40) u64 64),Z7323,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z547,Z4451,Z547,Z547⟩,⟨Z1359,(R Z5215 u106 106),Z1359,Z1359⟩,⟨(R u60 Z2256 60),(R Z6398 u64 64),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3323,Z7516,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3635,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z894,Z4794,Z894,Z894⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5458,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2505 49),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z262,Z3860,Z262,Z262⟩,⟨(R Z1037 u88 88),(R Z4945 u106 106),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1871,Z5721,Z1871,Z1871⟩,⟨(R Z2675 u124 124),(R (R Z7053 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4215,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u24 Z1213 24),Z5097,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u109 Z2122 109),Z6142,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2933 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z579,(R Z4563 u106 106),Z579,Z579⟩,⟨(R u60 (R u27 Z1422 27) 60),Z5259,(R u60 (R u27 Z1422 27) 60),(R u60 (R u27 Z1422 27) 60)⟩,⟨(R u45 Z2297 45),Z6533,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3378,Z7592,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3674,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z932,Z4821,Z932,Z932⟩,⟨Z1765,Z5510,Z1765,Z1765⟩,⟨Z2522,(R Z6817 u64 64),Z2522,Z2522⟩⟩,⟨⟨Z288,Z3976,Z288,Z288⟩,⟨Z1095,Z4974,Z1095,Z1095⟩,⟨(R u104 Z1953 104),(R Z5798 u106 106),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u126 Z2762 126),(R Z7136 u64 64),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z476,Z4294,Z476,Z476⟩,⟨(R u29 (R u27 Z1267 27) 29),Z5138,(R u29 (R u27 Z1267 27) 29),(R u29 (R u27 Z1267 27) 29)⟩,⟨(R Z2212 u59 59),Z6218,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R u60 Z3066 60),(R (R Z7449 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z607,(R Z4659 u106 106),Z607,Z607⟩,⟨(R (R Z1464 u91 91) u124 124),Z5298,(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u109 Z2321 109),(R Z6598 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3456,(R Z7696 u64 64),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3528,(R Z7765 u64 64),(R u65 Z27 65)⟩,⟨(R Z695 u16 16),Z4751,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1506 29),(R Z5366 u106 106),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6741,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨Z177,Z3756,Z177,Z177⟩,⟨Z993,Z4872,Z993,Z993⟩,⟨Z1832,(R Z5568 u106 106),Z1832,Z1832⟩,⟨Z2575,Z6865,Z2575,Z2575⟩⟩,⟨⟨(R Z325 u39 39),Z4051,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u24 Z1149 24),(R Z5036 u106 106),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u103 Z2016 103),Z6018,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2817,Z7244,Z2817,Z2817⟩⟩,⟨⟨(R u27 Z518 27),Z4356,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1343,Z5193,Z1343,Z1343⟩,⟨Z2241,(R (R (R Z6342 u16 16) u59 59) u80 80),Z2241,Z2241⟩,⟨(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64),(R (R Z7480 u16 16) u80 80),(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3593,(R (R Z7832 u59 59) u64 64),(R u65 Z62 65)⟩,⟨(R Z773 u80 80),Z4774,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1606,Z5422,Z1606,Z1606⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R Z6778 u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z193,Z3813,Z193,Z193⟩,⟨Z1009,Z4922,Z1009,Z1009⟩,⟨Z1854,(R Z5634 u106 106),Z1854,Z1854⟩,⟨(R u113 Z2617 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u103 Z346 103),Z4136,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1200,Z5078,Z1200,Z1200⟩,⟨(R u104 Z2069 104),Z6086,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z2871,(R (R Z7398 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨Z560,Z4515,Z560,Z560⟩,⟨(R (R (R u27 Z1382 27) u31 31) u59 59),Z5225,(R (R (R u27 Z1382 27) u31 31) u59 59),(R (R (R u27 Z1382 27) u31 31) u59 59)⟩,⟨(R u60 Z2261 60),Z6422,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3335,Z7534,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3644,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z906,Z4802,Z906,Z906⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5466 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2509 113),Z6799,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z266,Z3866,Z266,Z266⟩,⟨Z1042,Z4953,Z1042,Z1042⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5738,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2679 u124 124),(R (R Z7072 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4233,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u24 Z1217 24),Z5105,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2152,Z6158,Z2152,Z2152⟩,⟨Z2946,(R (R Z7434 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R Z588 u16 16),Z4572,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u60 Z1428 60),Z5264,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2302 45),Z6546,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3390,Z7598,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z139,Z3710,Z139,Z139⟩,⟨(R u27 Z941 27),Z4829,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1789,Z5516,Z1789,Z1789⟩,⟨(R u49 Z2526 49),Z6833,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z292,Z3986,Z292,Z292⟩,⟨(R u24 Z1107 24),(R Z4984 u106 106),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u104 Z1962 104),(R Z5838 u106 106),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u126 Z2771 126),(R (R Z7173 u16 16) u80 80),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z483,Z4314,Z483,Z483⟩,⟨(R Z1304 u91 91),Z5143,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2219,Z6254,Z2219,Z2219⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R Z7454 u16 16) u80 80),(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨(R Z614 u80 80),Z4693,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R (R u29 Z1483 29) u31 31) u61 61),Z5314,(R (R (R u29 Z1483 29) u31 31) u61 61),(R (R (R u29 Z1483 29) u31 31) u61 61)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6658,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3463,(R Z7716 u59 59),Z3463,Z3463⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38667 ok38667)
