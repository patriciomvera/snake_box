import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s20864 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 891797947900542990) (lf 90117) (lf 90117)) (node (lf 65424633159703) (lf 9002902910864219226148) (lf 65424633159703) (lf 65424633159703)) (lf 7986815079) (lf 112161730093100)) (node (node (lf 9597722763) (lf 138003206160422) (lf 9597722763) (lf 9597722763)) (lf 17114325175) (lf 7449976913) (lf 123156845396008)) (node (node (lf 963870386419851410) (lf 138004280311912) (lf 963870386419851410) (lf 963870386419851410)) (lf 128107132035269) (lf 136905641238745) (lf 1008916279371300910)) (node (node (lf 11745452171) (lf 1044953870201847820) (lf 11745452171) (lf 11745452171)) (lf 1117015867454570696) (lf 3162407) (lf 17047715966))) (node (node (node (lf 1409359877) (lf 891797948303196180) (lf 1409359877) (lf 1409359877)) (node (lf 7010591510958326464662) (lf 972885282792177702) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16577781927) (lf 109956397858851)) (node (node (lf 9961448981879698046982) (lf 138004280049768) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 1613893) (lf 136905641320629) (lf 123157516566568)) (node (node (lf 1843359) (lf 1099008061853302892) (lf 1843359) (lf 1843359)) (lf 13758980235) (lf 210015244697662) (lf 139650057355316)) (node (node (lf 3154436111) (lf 972891878251429902) (lf 3154436111) (lf 3154436111)) (lf 17114587295) (lf 3293509) (lf 1130511267736879112))) (node (node (node (lf 13221666949) (lf 1130517865746268182) (lf 13221666949) (lf 13221666949)) (node (lf 2056381) (lf 1071984267011932264) (lf 2056381) (lf 2056381)) (lf 15906726059) (lf 1835203)) (node (node (lf 1712269) (lf 1062957274601717828) (lf 1712269) (lf 1712269)) (lf 98531217821732469624815622) (lf 65428660084791) (lf 17046683688)) (node (node (lf 125905692565637) (lf 8707610875103090622472) (lf 125905692565637) (lf 125905692565637)) (lf 61028197523471) (lf 1144052860462039232) (lf 13691781184)) (node (node (lf 532527) (lf 972867689532129302) (lf 532527) (lf 532527)) (lf 1990885) (lf 3309941) (lf 1130538755527983112))) (node (node (node (lf 11208302727) (lf 118758262923300) (lf 11208302727) (lf 11208302727)) (node (lf 16980123837) (lf 1062968273274765392) (lf 16980123837) (lf 16980123837)) (lf 1135037413527748780) (lf 1008905283181117470)) (node (node (lf 12080816260) (lf 1130537660177088582) (lf 12080816260) (lf 12080816260)) (lf 57729259986953) (lf 9372063017957968232630) (lf 963882481986748460)) (node (node (lf 1035927981061849222) (lf 1044953869933412360) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 135804250415255) (lf 3326217) (lf 1117015866312949832)) (node (node (lf 101716973740197) (lf 882806693040783396) (lf 101716973740197) (lf 101716973740197)) (lf 7315693605) (lf 94568939094056) (lf 118757658820620)))) (node (node (node (node (lf 1138821) (lf 118757658837006) (lf 1138821) (lf 1138821)) (node (lf 11437512784544503480342) (lf 8781587017975575740452) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 7449927719) (lf 900815593925050414)) (node (node (lf 1206988890263601156) (lf 1071947981182058534) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 1581121) (lf 909393) (lf 900815587817930792)) (node (node (lf 18790662164) (lf 138005085618292) (lf 18790662164) (lf 18790662164)) (lf 128106595131529) (lf 16712016057) (lf 123156979892270)) (node (node (lf 3020201997) (lf 828752500919402510) (lf 3020201997) (lf 3020201997)) (lf 2056415) (lf 3326247) (lf 698136016694919176))) (node (node (node (lf 2483134469) (lf 138003206012948) (lf 2483134469) (lf 2483134469)) (node (lf 136901614297269) (lf 1044953871946678310) (lf 136901614297269) (lf 136901614297269)) (lf 108807751456828358694338600) (lf 138551888470088)) (node (node (lf 11745222795) (lf 138004682702958) (lf 11745222795) (lf 11745222795)) (lf 1459221259480481796) (lf 139104664461493) (lf 109956397858856)) (node (node (lf 319523) (lf 1108016360619688046) (lf 319523) (lf 319523)) (lf 130306155323589) (lf 9408965512754617893054) (lf 7896071254737473241142)) (node (node (lf 131403384971431) (lf 7305649324896429572116) (lf 131403384971431) (lf 131403384971431)) (lf 15101272273) (lf 3227975) (lf 1130517864806744072))) (node (node (node (lf 1006706695) (lf 1071941933532561430) (lf 1006706695) (lf 1006706695)) (node (lf 2056383) (lf 8560181070686570725444) (lf 2056383) (lf 2056383)) (lf 1941613) (lf 16913268899)) (node (node (lf 10134659219) (lf 1098986071620747332) (lf 10134659219) (lf 10134659219)) (lf 127008023044231) (lf 136905775538391) (lf 6641611587432091074604)) (node (node (lf 1026919682161262724) (lf 1044936277747367944) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 123709085556937) (lf 3162371) (lf 117660629778496)) (node (node (lf 532521) (lf 972891878788300822) (lf 532521) (lf 532521)) (lf 1990887) (lf 3187075) (lf 1130484879725854732))) (node (node (node (lf 13355835527) (lf 1071946881670430756) (lf 13355835527) (lf 13355835527)) (node (lf 1135012671898681516) (lf 8781695128555888640080) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 7449731119) (lf 9150449838557864919070)) (node (node (lf 3691241495) (lf 138003206504528) (lf 3691241495) (lf 3691241495)) (lf 57729796874249) (lf 2039929) (lf 15033794604)) (node (node (lf 57727112241189) (lf 6051207673089068548108) (lf 57727112241189) (lf 57727112241189)) (lf 122609976533143) (lf 3211535) (lf 2064588)) (node (node (lf 134702859493557) (lf 1044936279626416164) (lf 134702859493557) (lf 134702859493557)) (lf 15906709733) (lf 95668450738216) (lf 1130533258238197772)))) (node (node (node (node (lf 1138823) (lf 1071941932995690510) (lf 1138823) (lf 1138823)) (node (lf 105015777091735) (lf 1062968270321975332) (lf 105015777091735) (lf 105015777091735)) (lf 16040927463) (lf 13087653934)) (node (node (lf 13758472325) (lf 138001864130628) (lf 13758472325) (lf 13758472325)) (lf 1581245) (lf 860241) (lf 963865983540641832)) (node (node (lf 1269899) (lf 1130533264412213352) (lf 1269899) (lf 1269899)) (lf 128107668906121) (lf 2072827) (lf 1117015864568119342)) (node (node (lf 130303739125925) (lf 972867688995258382) (lf 130303739125925) (lf 130303739125925)) (lf 1728667) (lf 3350935) (lf 1130485978969063432))) (node (node (node (lf 9463472261) (lf 1071941933398343700) (lf 9463472261) (lf 9463472261)) (node (lf 136352328261814) (lf 1044943977549987910) (lf 136352328261814) (lf 136352328261814)) (lf 136355080093924) (lf 15034056899)) (node (node (lf 9597722761) (lf 891820488761327684) (lf 9597722761) (lf 9597722761)) (lf 918844288368394372) (lf 1117027414004498612) (lf 138551887462440)) (node (node (lf 1466531) (lf 7674584199774221926408) (lf 1466531) (lf 1466531)) (lf 1062963875027697860) (lf 17114800353) (lf 12214452278)) (node (node (lf 1071961176664260774) (lf 118759605043220) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 827459) (lf 3318163) (lf 1130531058946473992))) (node (node (node (lf 1543626759) (lf 1130494776941264932) (lf 1543626759) (lf 1543626759)) (node (lf 1400987) (lf 1062968272469459012) (lf 1400987) (lf 1400987)) (lf 139104127590605) (lf 900806791724859422)) (node (node (lf 7748434236364146507923) (lf 118760544624710) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8486466154191170060422) (lf 140204310421687) (lf 918833291573231660)) (node (node (lf 88859811084653856798556166) (lf 7674728314962298044424) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 123159329734856) (lf 3293443) (lf 9150548936441364922432)) (node (node (lf 12282405043) (lf 8781695096670051434518) (lf 12282405043) (lf 12282405043)) (lf 1925315) (lf 3383707) (lf 1130494775330652172))) (node (node (node (lf 7305658333200028598407) (lf 138001058676774) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8523358271) (lf 8781713156148537688168) (lf 8523358271) (lf 8523358271)) (lf 140203773485231) (lf 15033679902)) (node (node (lf 47830836371475) (lf 1130533262801600592) (lf 47830836371475) (lf 47830836371475)) (lf 110514274869385) (lf 16712130777) (lf 819750794927980590)) (node (node (lf 2751766537) (lf 7674584201973245181964) (lf 2751766537) (lf 2751766537)) (lf 9076770979996205891734) (lf 3391773) (lf 2064462)) (node (node (lf 134702322458773) (lf 972885282657959972) (lf 134702322458773) (lf 134702322458773)) (lf 16443613413) (lf 13691805736) (lf 1107970729880502284)))) (node (node (node (node (lf 1204363) (lf 747682760227078164) (lf 1204363) (lf 1204363)) (node (lf 135802102669463) (lf 9076843009546522525732) (lf 135802102669463) (lf 135802102669463)) (lf 16577847527) (lf 1116998271643877440)) (node (node (lf 1171471) (lf 138002669437008) (lf 1171471) (lf 1171471)) (lf 1614019) (lf 16577880275) (lf 112162266054696)) (node (node (lf 157234323775510) (lf 1108013062084804712) (lf 157234323775510) (lf 157234323775510)) (lf 8560262138234951729288) (lf 16980549869) (lf 1008916279773954100)) (node (node (lf 1062944631225090188) (lf 9002749776382260445198) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 15101321431) (lf 3522881) (lf 1130494775062216712))) (node (node (node (lf 10000375941) (lf 882790749182656534) (lf 10000375941) (lf 10000375941)) (node (lf 1564861) (lf 127557845844072) (lf 1564861) (lf 1564861)) (lf 136355080077512) (lf 139651668533374)) (node (node (lf 14026924169) (lf 118760410406980) (lf 14026924169) (lf 14026924169)) (lf 1630279) (lf 69827109511255) (lf 639016)) (node (node (lf 88255274414891845003001860) (lf 828753600028393480) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 1062963875027648652) (lf 16980385985) (lf 1144037462869262390)) (node (node (lf 8781505959233624260750) (lf 6125057705276382412822) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 942115) (lf 3342691) (lf 1130534357481406472))) (node (node (node (lf 4764917767) (lf 891802896575283236) (lf 4764917767) (lf 4764917767)) (node (lf 4362575925) (lf 1044953874094161990) (lf 4362575925) (lf 4362575925)) (lf 1135037413930598604) (lf 6641602572536254922782)) (node (node (lf 98966046916740) (lf 1062958374113345606) (lf 98966046916740) (lf 98966046916740)) (lf 57729259987013) (lf 140204310192311) (lf 918844286689673260)) (node (node (lf 127005875364007) (lf 972886380290555912) (lf 127005875364007) (lf 127005875364007)) (lf 1761367) (lf 3178761) (lf 112163608445000)) (node (node (lf 16308953267) (lf 7674593222366639472676) (lf 16308953267) (lf 16308953267)) (lf 7852597349) (lf 864780749256523806) (lf 891797947766325260))) (node (node (node (lf 13490004103) (lf 1130512369261789222) (lf 13490004103) (lf 13490004103)) (lf 8523341871) (lf 131407344877742) (lf 900814488306286632)) (node (node (lf 118208171532423) (lf 1130537660848177232) (lf 118208171532423) (lf 118208171532423)) (lf 128107668906183) (lf 136905775325369) (lf 105564793733166)) (node (node (lf 10920940888539839889416) (lf 972886380558991372) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 1117015867454570696) (lf 3178789) (lf 136353804124246)) (node (node (lf 9002839869819446395028) (lf 972886382169604132) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 16443547813) (lf 783720904101576748) (lf 1130494775464869902))))) (node (node (node (node (node (lf 90119) (lf 1130512367651176462) (lf 90119) (lf 90119)) (node (lf 11437260579116744491030) (lf 972891879727824932) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 7047274567) (lf 112163273670700)) (node (node (lf 13624500363) (lf 1044926383417786406) (lf 13624500363) (lf 13624500363)) (lf 12819226783) (lf 909421) (lf 138550008184872)) (node (node (lf 963870385950048390) (lf 129756868862060) (lf 963870385950048390) (lf 963870385950048390)) (lf 114912455598217) (lf 136905641238713) (lf 123158993944622)) (node (node (lf 15772016811) (lf 1062968268711362572) (lf 15772016811) (lf 15772016811)) (lf 136354476007624) (lf 3211559) (lf 1144037465016746070))) (node (node (node (lf 2483101701) (lf 1130512368053829652) (lf 2483101701) (lf 2483101701)) (node (lf 9076653869361651925158) (lf 972886382303821862) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15503777959) (lf 109956397858883)) (node (node (lf 9961593097067773902854) (lf 129754721378412) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 1459205866317692932) (lf 139104664576181) (lf 12885426216)) (node (node (lf 1843393) (lf 1108015261108060268) (lf 1843393) (lf 1843393)) (lf 1053954476615417994) (lf 210015244632126) (lf 1117015864970772532)) (node (node (lf 7449468967) (lf 1044953870336065550) (lf 7449468967) (lf 7449468967)) (lf 15101321425) (lf 3342661) (lf 891797947497889800))) (node (node (node (lf 13221798021) (lf 1044920335768289302) (lf 13221798021) (lf 13221798021)) (node (lf 1564851) (lf 1071986466035187820) (lf 1564851) (lf 1564851)) (lf 16040943819) (lf 2064547)) (node (node (lf 1712265) (lf 1130533261996294212) (lf 1712265) (lf 1712265)) (lf 98531217821735768159698950) (lf 69826975031351) (lf 136354475212840)) (node (node (lf 810742502000967812) (lf 891813890416492552) (lf 810742502000967812) (lf 810742502000967812)) (lf 1712209) (lf 139654889996480) (lf 123158994092096)) (node (node (lf 4362444841) (lf 8560027923010472411158) (lf 4362444841) (lf 4362444841)) (lf 1876163) (lf 3252619) (lf 698136016963354636))) (node (node (node (lf 13355786375) (lf 1044925283906158628) (lf 13355786375) (lf 13355786375)) (node (lf 12685058221) (lf 1071975472529522768) (lf 12685058221) (lf 12685058221)) (lf 1957999) (lf 1008906382692761630)) (node (node (lf 1237015) (lf 1107994370387132486) (lf 1237015) (lf 1237015)) (lf 57729796874309) (lf 9150697582724241866934) (lf 123158993928236)) (node (node (lf 8486322024707295297670) (lf 1062968268442927112) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 135804116164807) (lf 3195149) (lf 138553499123784)) (node (node (lf 99517816152213) (lf 891813892295540772) (lf 99517816152213) (lf 99517816152213)) (lf 7852564549) (lf 94562496643112) (lf 1044920335097200652)))) (node (node (node (node (lf 1204357) (lf 1044920335231418382) (lf 1204357) (lf 1204357)) (node (lf 101717107957927) (lf 9002947946860493013028) (lf 101717107957927) (lf 101717107957927)) (lf 7986798663) (lf 900815587818102830)) (node (node (lf 11610988683) (lf 1130534359494672422) (lf 11610988683) (lf 11610988683)) (lf 175926223028284) (lf 7315726417) (lf 112161863352360)) (node (node (lf 18790645768) (lf 135254427000950) (lf 18790645768) (lf 18790645768)) (lf 128107668971721) (lf 16711884985) (lf 117659421818926)) (node (node (lf 7315234853) (lf 7231862345302922264590) (lf 7315234853) (lf 7315234853)) (lf 1826971) (lf 3506473) (lf 1130481580922486792))) (node (node (node (lf 4630618117) (lf 1044920335634071572) (lf 4630618117) (lf 4630618117)) (node (lf 136902151184567) (lf 118760410644548) (lf 136902151184567) (lf 136902151184567)) (lf 136904835915977) (lf 1144024269602144328)) (node (node (lf 11745222791) (lf 138005085356148) (lf 11745222791) (lf 11745222791)) (lf 125907840344261) (lf 1135043461982863588) (lf 963880277192015912)) (node (node (lf 1351843) (lf 1130538762373087342) (lf 1351843) (lf 1351843)) (lf 114912724033677) (lf 17114833145) (lf 109963377180726)) (node (node (lf 131404458746023) (lf 7674584206371291693076) (lf 131404458746023) (lf 131404458746023)) (lf 1843417) (lf 3293511) (lf 118757658787848))) (node (node (node (lf 1543577607) (lf 1130534358420930582) (lf 1543577607) (lf 1543577607)) (node (lf 1466539) (lf 972891881875308612) (lf 1466539) (lf 1466539)) (lf 139104127639757) (lf 139653010710654)) (node (node (lf 14161191059) (lf 1107993270875504708) (lf 14161191059) (lf 14161191059)) (lf 1035945575462789314) (lf 136905775538359) (lf 918829993038299180)) (node (node (lf 8412526040113556504708) (lf 1062950676256882696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14027432137) (lf 3187075) (lf 136352327729216)) (node (node (lf 1369129474180087848) (lf 8560226081394077073430) (lf 1369129474180087848) (lf 1369129474180087848)) (lf 1892547) (lf 3219847) (lf 738675560435449868))) (node (node (node (lf 11208417415) (lf 1098968479434702884) (lf 11208417415) (lf 11208417415)) (node (lf 4362592311) (lf 8781713142954398154832) (lf 4362592311) (lf 4362592311)) (lf 69826438324303) (lf 109961766567966)) (node (node (lf 5838725143) (lf 1044949473161969744) (lf 5838725143) (lf 5838725143)) (lf 114912455614661) (lf 66528440393833) (lf 139649520484396)) (node (node (lf 2751782921) (lf 6125057699778824273932) (lf 2751782921) (lf 2751782921)) (lf 9076798002144061571270) (lf 3244303) (lf 136354475901048)) (node (node (lf 101716973625493) (lf 1071957877390688292) (lf 101716973625493) (lf 101716973625493)) (lf 16443580645) (lf 100059182333987) (lf 1071941932861472780)))) (node (node (node (node (lf 1204359) (lf 1130534357884059662) (lf 1204359) (lf 1204359)) (node (lf 135802505339063) (lf 1108004266595762212) (lf 135802505339063) (lf 135802505339063)) (lf 16577798375) (lf 864791194952532022)) (node (node (lf 13758734477) (lf 108864000450630) (lf 13758734477) (lf 13758734477)) (lf 1581241) (lf 1990771) (lf 123156979630120)) (node (node (lf 172045) (lf 1071984265065775208) (lf 172045) (lf 172045)) (lf 8560262142083443769540) (lf 2089211) (lf 1144037462332391470)) (node (node (lf 130303739076749) (lf 8560027918612425900046) (lf 130303739076749) (lf 130303739076749)) (lf 2056395) (lf 3375425) (lf 738675560167014408))) (node (node (node (lf 10000343173) (lf 738675561106538518) (lf 10000343173) (lf 10000343173)) (node (lf 136352328261812) (lf 118761215950928) (lf 136352328261812) (lf 136352328261812)) (lf 128108541542600) (lf 16913105059)) (node (node (lf 1171597) (lf 1130512371275055172) (lf 1171597) (lf 1171597)) (lf 8412634141899923931268) (lf 1135043461982748852) (lf 1144024264971190312)) (node (node (lf 1351717) (lf 972867688592605192) (lf 1351717) (lf 1351717)) (lf 936861435992506508) (lf 17114800321) (lf 16912924726)) (node (node (lf 1071952929991475342) (lf 1062950677062189076) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 827427) (lf 3514795) (lf 1062934733338279944))) (node (node (node (lf 2617368583) (lf 101166076878884) (lf 2617368583) (lf 2617368583)) (node (lf 2056363) (lf 1071975471724216388) (lf 2056363) (lf 2056363)) (lf 139104127590573) (lf 10603528222)) (node (node (lf 1220629) (lf 138003206422598) (lf 1220629) (lf 1220629)) (lf 1035945575395639430) (lf 135805995245751) (lf 810742496161595436)) (node (node (lf 88859811120682653817520134) (lf 972885280778911752) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 16309215443) (lf 3318163) (lf 9371909865326282195008)) (node (node (lf 12148170899) (lf 828753601907441700) (lf 12148170899) (lf 12148170899)) (lf 1925283) (lf 3441023) (lf 101165472776204))) (node (node (node (lf 1122313) (lf 882796796832153638) (lf 1122313) (lf 1122313)) (lf 4228309023) (lf 140203773452463) (lf 1008923974879068190)) (node (node (lf 47832447049751) (lf 1071971070926241872) (lf 47832447049751) (lf 47832447049751)) (lf 119311039013063) (lf 16712130745) (lf 7896026214343152943150)) (node (node (lf 7046766629) (lf 972867688861040652) (lf 7046766629) (lf 7046766629)) (lf 9076798002144061472918) (lf 3359007) (lf 17046683726)) (node (node (lf 6936804533563976614036) (lf 8560172045895129923620) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 15906676933) (lf 13086867496) (lf 698140415144149006)))) (node (node (node (node (lf 7158066364012550996100) (lf 101165472841748) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100617327796375) (lf 936849888703545382) (lf 100617327796375) (lf 100617327796375)) (lf 16040911047) (lf 138551351337024)) (node (node (lf 25840603750411) (lf 14497022107) (lf 25840603750411) (lf 25840603750411)) (lf 1630403) (lf 9224480056519836713138) (lf 12080021544)) (node (node (lf 157234323775502) (lf 1130538761970434152) (lf 157234323775502) (lf 157234323775502)) (lf 8560262142083443769480) (lf 16980484285) (lf 123157382545460)) (node (node (lf 1062952877763674252) (lf 9076536752677232869390) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 17114603743) (lf 3178821) (lf 101165472743432))) (node (node (node (lf 11074117765) (lf 891797948437413910) (lf 11074117765) (lf 11074117765)) (node (lf 1548467) (lf 129756869099628) (lf 1548467) (lf 1548467)) (lf 1925227) (lf 1597518)) (node (node (lf 1712271) (lf 138003206406212) (lf 1712271) (lf 1712271)) (lf 47834058006599) (lf 69827109511223) (lf 1835048)) (node (node (lf 88255274414894044026257412) (lf 7674593206973476683784) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 61028331806791) (lf 16711950529) (lf 900825483825446976)) (node (node (lf 3154485289) (lf 7231862349700968775702) (lf 3154485289) (lf 3154485289)) (lf 106994141370981130044981282) (lf 3178857) (lf 1098963530357309448))) (node (node (node (lf 4765048839) (lf 1130512369127571492) (lf 4765048839) (lf 4765048839)) (node (lf 532541) (lf 1062968272603676742) (lf 532541) (lf 532541)) (lf 1135037413930598572) (lf 918828892587130910)) (node (node (lf 10000416900) (lf 1130533262130511942) (lf 10000416900) (lf 10000416900)) (lf 40136939708425) (lf 135805189939383) (lf 900814488709169196)) (node (node (lf 819750800901554310) (lf 8560181037701221892104) (lf 819750800901554310) (lf 819750800901554310)) (lf 65426780905495) (lf 3211529) (lf 138551887511624)) (node (node (lf 16308920467) (lf 972868789983297572) (lf 16308920467) (lf 16308920467)) (lf 7047258181) (lf 900827138461597726) (lf 1130512367516958732))) (node (node (node (lf 13490004101) (lf 936839992360697894) (lf 13490004101) (lf 13490004101)) (lf 8523341855) (lf 139654017663150) (lf 112161729118248)) (node (node (lf 118209782145159) (lf 1107999867945271376) (lf 118209782145159) (lf 118209782145159)) (lf 119310502125705) (lf 16712114409) (lf 1008911881324724270)) (node (node (lf 11745468587) (lf 8707754992490189996044) (lf 11745468587) (lf 11745468587)) (lf 123159866687688) (lf 3195173) (lf 16913186902)) (node (node (lf 9002857884217955877012) (lf 8560181053094384680996) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 15369543845) (lf 878297596391964716) (lf 101165472792590))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 936833944174329870) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11437512784544503578646) (lf 8560226089090658467876) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 7047274535) (lf 963877534184423468)) (node (node (lf 7453250302387237781643) (lf 1130531060959739942) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 17114325167) (lf 7449944145) (lf 819750793317302312)) (node (node (lf 963870386419851398) (lf 130856380489838) (lf 963870386419851398) (lf 963870386419851398)) (lf 128107668906181) (lf 136905641107641) (lf 11677581358)) (node (node (lf 8633859947400709554314) (lf 6051207674188580175886) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1827027) (lf 3227943) (lf 139654889996414))) (node (node (node (lf 4630585349) (lf 936833944576983060) (lf 4630585349) (lf 4630585349)) (node (lf 9076653869361651925142) (lf 972891879862042662) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1908841) (lf 109964249645128)) (node (node (lf 9961593105863866925062) (lf 138004548485228) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 11953940559313576148996) (lf 139104933028021) (lf 963875879145439272)) (node (node (lf 15033958558) (lf 1099009161364930670) (lf 15033958558) (lf 15033958558)) (lf 130305886871749) (lf 17114783983) (lf 1144037462735044660)) (node (node (lf 7449468943) (lf 6125057704176870785044) (lf 7449468943) (lf 7449468943)) (lf 1843423) (lf 3162439) (lf 1130512367248523272))) (node (node (node (lf 7231862348606289805445) (lf 1130531059885998102) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1564843) (lf 7674737355146901635140) (lf 1564843) (lf 1564843)) (lf 15772246187) (lf 2064579)) (node (node (lf 114358739894408) (lf 1071964473856475204) (lf 114358739894408) (lf 114358739894408)) (lf 127008023060679) (lf 113039213249465437307715638) (lf 16913268776)) (node (node (lf 1026919682631049378) (lf 936849886690279432) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 5436465225) (lf 139654621561024) (lf 12885540928)) (node (node (lf 368681) (lf 118759605059606) (lf 368681) (lf 368681)) (lf 1876131) (lf 3309943) (lf 1130481581190922252))) (node (node (node (lf 10134610055) (lf 1062939682415673380) (lf 10134610055) (lf 10134610055)) (node (lf 16980091061) (lf 1108004269548552272) (lf 16980091061) (lf 16980091061)) (lf 8523735119) (lf 105563719991326)) (node (node (lf 2080563219) (lf 1130538759688732742) (lf 2080563219) (lf 2080563219)) (lf 44535120437257) (lf 9372063017957162926262) (lf 963864884029276204)) (node (node (lf 2751782949) (lf 1071975467697684488) (lf 2751782949) (lf 2751782949)) (lf 118211661586583) (lf 3244301) (lf 1144037464077221960)) (node (node (lf 134702322573477) (lf 936849888569327652) (lf 134702322573477) (lf 134702322573477)) (lf 7852564517) (lf 107213926793256) (lf 1130531059214909452)))) (node (node (node (node (lf 1335429) (lf 1130531059349127182) (lf 1335429) (lf 1335429)) (node (lf 135802102669491) (lf 9076734923155465437220) (lf 135802102669491) (lf 135802102669491)) (lf 7986798631) (lf 112161864310830)) (node (node (lf 13758472331) (lf 1107976778201088038) (lf 13758472331) (lf 13758472331)) (lf 1581247) (lf 893033) (lf 95662746484776)) (node (node (lf 1302683) (lf 138005219836022) (lf 1302683) (lf 1302683)) (lf 119311039013001) (lf 136904835801273) (lf 16912859182)) (node (node (lf 7315234829) (lf 7305649321597894688782) (lf 7315234829) (lf 7315234829)) (lf 1728715) (lf 3244337) (lf 698139315229851656))) (node (node (node (lf 4630683653) (lf 1130531059751780372) (lf 4630683653) (lf 4630683653)) (node (lf 136902151184565) (lf 1044942878038360132) (lf 136902151184565) (lf 136902151184565)) (lf 136904835899593) (lf 13691543630)) (node (node (lf 11745353871) (lf 135252279517302) (lf 11745353871) (lf 11745353871)) (lf 112713432342661) (lf 9298276040563618513076) (lf 123158724673576)) (node (node (lf 1368227) (lf 828743704423596040) (lf 1368227) (lf 1368227)) (lf 130306155323533) (lf 17114833121) (lf 1008916279908171830)) (node (node (lf 131403384938639) (lf 828753600833699860) (lf 131403384938639) (lf 131403384938639)) (lf 1843409) (lf 3342663) (lf 138003205914632))) (node (node (node (lf 2617319431) (lf 1107970730551590934) (lf 2617319431) (lf 2617319431)) (node (lf 1466523) (lf 8560226106682844512324) (lf 1466523) (lf 1466523)) (lf 139104127639725) (lf 774706000279437342)) (node (node (lf 12013723795) (lf 936857584546742342) (lf 12013723795) (lf 12013723795)) (lf 963880284776317062) (lf 136905775308983) (lf 783720898397323308)) (node (node (lf 1368103) (lf 1071957875511640072) (lf 1368103) (lf 1368103)) (lf 15101206733) (lf 3195139) (lf 16913006656)) (node (node (lf 1466419) (lf 8781587010278994346006) (lf 1466419) (lf 1466419)) (lf 1892515) (lf 3416479) (lf 1130493675819008012))) (node (node (node (lf 13355901063) (lf 1107975678689460260) (lf 13355901063) (lf 13355901063)) (node (lf 4362592303) (lf 1071984269159415912) (lf 4362592303) (lf 4362592303)) (lf 61030076637231) (lf 1008916278297559070)) (node (node (lf 5838921751) (lf 1130531063778312272) (lf 5838921751) (lf 5838921751)) (lf 119310502125765) (lf 136905775554745) (lf 1008905284254859310)) (node (node (lf 7046766631) (lf 828752500785184780) (lf 7046766631) (lf 7046766631)) (lf 8191327264458147414166) (lf 3424537) (lf 139653010784382)) (node (node (lf 134702591025317) (lf 7305793448880598712356) (lf 134702591025317) (lf 134702591025317)) (lf 15638241477) (lf 105564055535656) (lf 1130534357749841932)))) (node (node (node (node (lf 1335431) (lf 1107970730014720014) (lf 1335431) (lf 1335431)) (node (lf 101717107859607) (lf 8781695104366632828964) (lf 101717107859607) (lf 101717107859607)) (lf 15638257863) (lf 900827140743299136)) (node (node (lf 112711552835717) (lf 138001998348358) (lf 112711552835717) (lf 112711552835717)) (lf 565315) (lf 7986913395) (lf 138550142418984)) (node (node (lf 156134677839884) (lf 1130534363923857512) (lf 156134677839884) (lf 156134677839884)) (lf 7969930299079227113608) (lf 2056435) (lf 1008906384169156660)) (node (node (lf 846771849111306380) (lf 8707601871202370748430) (lf 846771849111306380) (lf 846771849111306380)) (lf 1663131) (lf 3408193) (lf 1130493675550572552))) (node (node (node (lf 11074084997) (lf 747682760361295894) (lf 11074084997) (lf 11074084997)) (node (lf 499763) (lf 1044949475108126800) (lf 499763) (lf 499763)) (lf 1117020816129425608) (lf 16913105091)) (node (node (lf 14026924173) (lf 936856485035114564) (lf 14026924173) (lf 14026924173)) (lf 1026930679425286276) (lf 2023543) (lf 1671208)) (node (node (lf 88253503491431971867082756) (lf 8560027915313891016712) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1062963875027697804) (lf 16980582625) (lf 139650191573046)) (node (node (lf 1071961176664260750) (lf 1071957876316946452) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 843843) (lf 3162467) (lf 1130533257969762312))) (node (node (node (lf 4764852231) (lf 138001058660388) (lf 4764852231) (lf 4764852231)) (node (lf 2056347) (lf 972891882009526342) (lf 2056347) (lf 2056347)) (lf 130307497500845) (lf 963857187447570462)) (node (node (lf 172051) (lf 1044943975603830854) (lf 172051) (lf 172051)) (lf 1646665) (lf 140204310323415) (lf 98967589650476)) (node (node (lf 88859811120685952352403462) (lf 8560172030501967134728) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 14430134419) (lf 3326211) (lf 138553499058240)) (node (node (lf 16308936883) (lf 7231871364596804927524) (lf 16308936883) (lf 16308936883)) (lf 8929278100447367282850) (lf 3506559) (lf 138001058463756))) (node (node (node (lf 4899282953) (lf 1130511269750145062) (lf 4899282953) (lf 4899282953)) (lf 8523341879) (lf 139654017663206) (lf 783720896249823272)) (node (node (lf 118208171532435) (lf 1130534362313244752) (lf 118208171532435) (lf 118208171532435)) (lf 128107132035271) (lf 136905775456473) (lf 1008906383766503470)) (node (node (lf 57727112224777) (lf 8560027917512914272268) (lf 57727112224777) (lf 57727112224777)) (lf 9076798001593970114710) (lf 3440927) (lf 123159664312398)) (node (node (lf 9002857885867424759972) (lf 9076680879959936892964) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 15906676901) (lf 1335336) (lf 738675560569667598)))) (node (node (node (node (lf 1089541) (lf 138001058529300) (lf 1089541) (lf 1089541)) (node (lf 105015642742935) (lf 1044936279760633894) (lf 105015642742935) (lf 105015642742935)) (lf 16040911015) (lf 1144019869408149568)) (node (node (lf 25840603750407) (lf 16846094520) (lf 25840603750407) (lf 25840603750407)) (lf 1663171) (lf 13724918087124272316468) (lf 138550545121320)) (node (node (lf 8191210140077751713934) (lf 1071986464089030764) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 8560262142083443753096) (lf 1139548161054703804) (lf 15033860148)) (node (node (lf 1062952877763625100) (lf 972885281181564942) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 17114587351) (lf 3195205) (lf 138001058430984))) (node (node (node (lf 13221601413) (lf 1130512368188047382) (lf 13221601413) (lf 13221601413)) (node (lf 1548459) (lf 130856380727406) (lf 1548459) (lf 1548459)) (lf 7449976939) (lf 15033983054)) (node (node (lf 1155209) (lf 1044942876092203076) (lf 1155209) (lf 1155209)) (lf 98530627489893313900199942) (lf 66528440148023) (lf 16643981352)) (node (node (lf 99517413499013) (lf 972868788104249352) (lf 99517413499013) (lf 99517413499013)) (lf 44535523106831) (lf 139654890193120) (lf 109964048269376)) (node (node (lf 385069) (lf 7305649325995941199894) (lf 385069) (lf 385069)) (lf 1892581) (lf 3211625) (lf 1130537656016338952))) (node (node (node (lf 9597689991) (lf 936838892849070116) (lf 9597689991) (lf 9597689991)) (node (lf 12953559221) (lf 1071975471858434118) (lf 12953559221) (lf 12953559221)) (lf 1067481769849749676) (lf 783713201815928862)) (node (node (lf 12080816274) (lf 1071965573368102982) (lf 12080816274) (lf 12080816274)) (lf 57729796874311) (lf 9372063017957968363734) (lf 112161729396780)) (node (node (lf 1035927981531652258) (lf 972891877848776712) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 135804250415303) (lf 3227913) (lf 117661166649416)) (node (node (lf 1482805) (lf 8560036937906308562980) (lf 1482805) (lf 1482805)) (lf 7047258149) (lf 112161126072350) (lf 936833944040112140))) (node (node (node (lf 109960357789828) (lf 1130517866820010022) (lf 109960357789828) (lf 109960357789828)) (lf 12953575599) (lf 139654017630382) (lf 94563234840616)) (node (node (lf 819742003734659206) (lf 1130538760359821392) (lf 819742003734659206) (lf 819742003734659206)) (lf 128106595147913) (lf 16712114393) (lf 918844286823890990)) (node (node (lf 11611234443) (lf 972891878117212172) (lf 11611234443) (lf 11611234443)) (lf 136354476007638) (lf 3227941) (lf 2064608)) (node (node (lf 9002857885867424645268) (lf 8707755005684329529380) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 9003074085041038983332) (lf 864785697394393132) (lf 138001058480142))))) (node (node (node (node (node (lf 1106053) (lf 1130517865209397262) (lf 1106053) (lf 1106053)) (node (lf 11437512780695877238806) (lf 8707800041680603316260) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 7449927751) (lf 900815587817930787)) (node (node (lf 1155085) (lf 1062940781927301158) (lf 1155085) (lf 1155085)) (lf 17114325151) (lf 909417) (lf 864786790262095912)) (node (node (lf 1543675913) (lf 138004682965102) (lf 1543675913) (lf 1543675913)) (lf 119310502109321) (lf 16712016089) (lf 963865983540903982)) (node (node (lf 1417261) (lf 6125057700878335901710) (lf 1417261) (lf 1417261)) (lf 1827019) (lf 3309863) (lf 698134917183275016))) (node (node (node (lf 1409392645) (lf 1130517865612050452) (lf 1409392645) (lf 1409392645)) (node (lf 9076653868811560468630) (lf 8560226090190170095654) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 66527500509225) (lf 963880277192015907)) (node (node (lf 9961593105864873598982) (lf 130854233006190) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 11953940559313576148996) (lf 136905641205941) (lf 123158187737128)) (node (node (lf 303139) (lf 1130537662861443182) (lf 303139) (lf 303139)) (lf 112713566560397) (lf 17114718399) (lf 105565330604086)) (node (node (lf 61026049777679) (lf 828752501322055700) (lf 61026049777679) (lf 61026049777679)) (lf 15101272273) (lf 3211591) (lf 936833943771676680))) (node (node (node (lf 1105927) (lf 1062934734277804054) (lf 1105927) (lf 1105927)) (node (lf 1564827) (lf 972886384317087812) (lf 1564827) (lf 1564827)) (lf 9224444023324234301610) (lf 123159665205334)) (node (node (lf 1543675923) (lf 1130534361507938372) (lf 1543675923) (lf 1543675923)) (lf 118210990497927) (lf 140204444672243) (lf 139653010145320)) (node (node (lf 1026915284114751620) (lf 118759604944904) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 184723389923400) (lf 138555109933248) (lf 1116998268757852224)) (node (node (lf 532525) (lf 1062950677196406806) (lf 532525) (lf 532525)) (lf 1925351) (lf 3449251) (lf 698139315498287116))) (node (node (node (lf 11208351879) (lf 1130533259848810532) (lf 11208351879) (lf 11208351879)) (node (lf 16980091053) (lf 8707908152260916215888) (lf 16980091053) (lf 16980091053)) (lf 8523735087) (lf 7896071241543333707806)) (node (node (lf 5838659603) (lf 118761215713360) (lf 5838659603) (lf 5838659603)) (lf 57729259970569) (lf 9372058511608756486326) (lf 117659287601196)) (node (node (lf 22542605918217) (lf 6051171644292049518604) (lf 22542605918217) (lf 22542605918217)) (lf 135804653068487) (lf 3162383) (lf 15034056782)) (node (node (lf 103916265447589) (lf 118759605174308) (lf 103916265447589) (lf 103916265447589)) (lf 6778560549) (lf 95660598951971) (lf 1062934733606715404)))) (node (node (node (node (lf 1597573) (lf 1062934733740933134) (lf 1597573) (lf 1597573)) (node (lf 105015777091751) (lf 1044953871812460580) (lf 105015777091751) (lf 105015777091751)) (lf 6912794663) (lf 112163273687086)) (node (node (lf 11610988677) (lf 107764488822852) (lf 11610988677) (lf 11610988677)) (lf 12953559225) (lf 893009) (lf 11677319208)) (node (node (lf 1269907) (lf 1062977065811017832) (lf 1269907) (lf 1269907)) (lf 128107132035209) (lf 9187586568371679461560) (lf 139649654702126)) (node (node (lf 59926403915789) (lf 7674584203072756809742) (lf 59926403915789) (lf 59926403915789)) (lf 2056403) (lf 3424567) (lf 698140414741495816))) (node (node (node (lf 4630814725) (lf 1062934734143586324) (lf 4630814725) (lf 4630814725)) (node (lf 105565532897460) (lf 118760544862278) (lf 105565532897460) (lf 105565532897460)) (lf 1117020816129425608) (lf 13691805774)) (node (node (lf 783713206178758790) (lf 138005219573878) (lf 783713206178758790) (lf 783713206178758790)) (lf 1026932878649893058) (lf 1135043461982863540) (lf 1117002666804314152)) (node (node (lf 1400995) (lf 828752500516749320) (lf 1400995) (lf 1400995)) (lf 130305886822541) (lf 17114833089) (lf 123158994010166)) (node (node (lf 855780147877691534) (lf 936849887495585812) (lf 855780147877691534) (lf 855780147877691534)) (lf 843877) (lf 3244369) (lf 1044920334828765192))) (node (node (node (lf 4764803079) (lf 747687708499165220) (lf 4764803079) (lf 4764803079)) (node (lf 2056371) (lf 1044953873959944260) (lf 2056371) (lf 2056371)) (lf 130307900154029) (lf 783713199668396062)) (node (node (lf 14161207443) (lf 1130517868967493702) (lf 14161207443) (lf 14161207443)) (lf 1035937878814244998) (lf 140204310421719) (lf 95669054717996)) (node (node (lf 88858040197222780681601030) (lf 7305793433487435923464) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 15101206729) (lf 3219847) (lf 139650862661696)) (node (node (lf 3691421747) (lf 1044953870872936470) (lf 3691421747) (lf 3691421747)) (lf 1990891) (lf 3359103) (lf 747682759690207244))) (node (node (node (lf 13356032135) (lf 101166211096614) (lf 13356032135) (lf 13356032135)) (node (lf 4362592287) (lf 1108013066178445416) (lf 4362592287) (lf 4362592287)) (lf 69826438094895) (lf 123158993813534)) (node (node (lf 30238650327059) (lf 1062963871671484496) (lf 30238650327059) (lf 30238650327059)) (lf 128106595147973) (lf 16712130793) (lf 7379517380278345973806)) (node (node (lf 57727112241161) (lf 7305649320498383061004) (lf 57727112241161) (lf 57727112241161)) (lf 9076798002144061571222) (lf 3490073) (lf 1144050658485190776)) (node (node (lf 134702591025301) (lf 7674728330355460833316) (lf 134702591025301) (lf 134702591025301)) (lf 15638241445) (lf 109955994943523) (lf 1098963530625744908)))) (node (node (node (node (lf 1597575) (lf 738675560972320788) (lf 1597575) (lf 1597575)) (node (lf 135802102669479) (lf 9003056033251550101540) (lf 135802102669479) (lf 135802102669479)) (lf 15638257831) (lf 112163072270400)) (node (node (lf 918828891447050372) (lf 114361558589520) (lf 918828891447050372) (lf 918828891447050372)) (lf 581699) (lf 16577896691) (lf 1144009971319816232)) (node (node (lf 1302559) (lf 1099005862830047336) (lf 1302559) (lf 1302559)) (lf 8560226109437932765320) (lf 2056427) (lf 918844287226544180)) (node (node (lf 1062952877763674276) (lf 8781388847497343172622) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 1126021966727823514) (lf 3440961) (lf 747682759421771784))) (node (node (node (lf 13221568645) (lf 101165472858134) (lf 13221568645) (lf 13221568645)) (node (lf 516147) (lf 1071971072872398928) (lf 516147) (lf 516147)) (lf 136355080093896) (lf 139651668271230)) (node (node (lf 1171593) (lf 1130517868833275972) (lf 1171593) (lf 1171593)) (lf 1026932878448541828) (lf 66528440377431) (lf 15034056744)) (node (node (lf 88255274378863047984037892) (lf 8707601867903835865096) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1062962225558880396) (lf 16980582593) (lf 1008923976489680950)) (node (node (lf 1071961176664227982) (lf 972891878654083092) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 843811) (lf 3195235) (lf 1071941932593037320))) (node (node (node (lf 2617434119) (lf 882795697320525860) (lf 2617434119) (lf 2617434119)) (node (lf 9224227824150015983770) (lf 8560226107782356140102) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 139104127393965) (lf 123155905839134)) (node (node (lf 434197) (lf 1130531063107223622) (lf 434197) (lf 434197)) (lf 44535120453701) (lf 140204310323383) (lf 918839888643096620)) (node (node (lf 100617059360903) (lf 7674737322161552801800) (lf 100617059360903) (lf 100617059360903)) (lf 16309182611) (lf 3547567) (lf 9372062987713613070400)) (node (node (lf 12282388627) (lf 7305658340891777351716) (lf 12282388627) (lf 12282388627)) (lf 1876069) (lf 3539327) (lf 882790748511567884))) (node (node (node (lf 9740205152082650513412) (lf 891803996086911014) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 4228243487) (lf 1144045712696983726) (lf 864785690750451752)) (node (node (lf 118209782145171) (lf 1098992668690514000) (lf 118209782145171) (lf 118209782145171)) (lf 114912455614601) (lf 136905775456441) (lf 9371765740242601426990)) (node (node (lf 7046766601) (lf 972885281047347212) (lf 7046766601) (lf 7046766601)) (lf 123709622509769) (lf 3490079) (lf 139653010145358)) (node (node (lf 9002857885867424759956) (lf 7674737337554715590692) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 16443547845) (lf 16912769064) (lf 747682759824424974)))) (node (node (node (node (lf 872488965) (lf 882790749048438804) (lf 872488965) (lf 872488965)) (node (lf 135801968320663) (lf 1071957877524906022) (lf 135801968320663) (lf 135801968320663)) (lf 16577781959) (lf 112163609403464)) (node (node (lf 43433863667727) (lf 127555698122856) (lf 43433863667727) (lf 43433863667727)) (lf 1728707) (lf 139104933028083) (lf 963870381587218472)) (node (node (lf 1581215) (lf 1130534364192292972) (lf 1581215) (lf 1581215)) (lf 15772262603) (lf 2089087) (lf 16912908340)) (node (node (lf 1433647) (lf 972886380693209102) (lf 1433647) (lf 1433647)) (lf 14967038111) (lf 3227973) (lf 882790748243132424))) (node (node (node (lf 11074183301) (lf 936833944711200790) (lf 11074183301) (lf 11074183301)) (node (lf 1548443) (lf 135254427238518) (lf 1548443) (lf 1548443)) (lf 16040960235) (lf 16913031246)) (node (node (lf 14026907785) (lf 1130531062973005892) (lf 14026907785) (lf 14026907785)) (lf 98531217785703672605851654) (lf 69826975260759) (lf 2064424)) (node (node (lf 125906229502117) (lf 8560036922513145774088) (lf 125906229502117) (lf 125906229502117)) (lf 61028331806735) (lf 139654890193088) (lf 1008916280579260480)) (node (node (lf 385065) (lf 7674584207470803320854) (lf 385065) (lf 385065)) (lf 1925349) (lf 3309929) (lf 1107970729612066824))) (node (node (node (lf 10134560903) (lf 1130517866685792292) (lf 10134560903) (lf 10134560903)) (node (lf 12953559213) (lf 1044953874765250640) (lf 12953559213) (lf 12953559213)) (lf 1135037413930401964) (lf 1008901984646184990)) (node (node (lf 98966046916740) (lf 1130534361642156102) (lf 98966046916740) (lf 98966046916740)) (lf 44535120453641) (lf 9372063017957968363702) (lf 13691617324)) (node (node (lf 1035923583015338118) (lf 8560226073697495678984) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 119311441649815) (lf 3293449) (lf 16913072200)) (node (node (lf 64324987297813) (lf 8707610890496253411364) (lf 64324987297813) (lf 64324987297813)) (lf 7315693637) (lf 138549405138974) (lf 1130517865075179532))) (node (node (node (lf 1006739467) (lf 118758397141030) (lf 1006739467) (lf 1006739467)) (lf 12819292335) (lf 1144045712696983726) (lf 963864884028997672)) (node (node (lf 963857191810515078) (lf 127557845606504) (lf 963857191810515078) (lf 963857191810515078)) (lf 119311039013061) (lf 16712114361) (lf 900815588220796974)) (node (node (lf 15772000427) (lf 8707800028486463782924) (lf 15772000427) (lf 15772000427)) (lf 136354006221000) (lf 3309861) (lf 17047486590)) (node (node (lf 1499191) (lf 8781541981979301953572) (lf 1499191) (lf 1499191)) (lf 1892455) (lf 900827139401121836) (lf 882790748645785614))))))
set_option maxRecDepth 524288 in
private def p20864 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15842c885ad167a2db44df4b618756151a24bc9f7092e280a2dbc3b3075e157c2d8858702a2067c5bf4497809e0f5c5b280770ac2157c2c885b10b5a161c2db89d916c2125c50583e3160227ba5baca0707be27bc14c8b81082a2dd25c0c9f7140e0f7c4f783b1075e280c0278b65060a01dc2b08b638b2216b4160835906fd10ee5028b63087517161778432898b102c14b8b3d06b616ac26285b10b89168609681608aa7154c2d04b6394062dcc4fb89e516c62dde0b589d896c7013c14b812d082e2b840b089bf042e283459e85a70b961674501829716ca041c4d582a513de0fb45b1443b940a2ddc21d4b7f834613045044b6b887e11722dbc12d13ca138e10b81608877281427189d916fa10ea260c43f08f110ee4fb843b09272d94501446d823e08c221dc40f0252013c14b80771612156c2b0855f0b9616442d885b70b5a161c1608b7102a2067c2498a0d09820eec21d846d16d5124e207812902a2067c14b849289c728142718b7d93ca2dee2868a0289c7281420b84e316f30fa42184b6385322d8a249c41316c20f3c24983bb08da11e45044ad786c22b5a271ca0509c62dde5b98a0296eb0bbc1674b0b961616725b9c41505360be416744e3940e28144fb84e314052d8e0208b6296e304a4207815296df105c5704b5d8a4a2822271c04f16ca01dc2b085910b5a0a5c5ae89d909c6283459e89bf082e2db657089e489c7013c5b280770ac216445ae89d90b5a13d4271821713c9138e20b84e316da101c504852515292db614b82c106b21384292848314112d760278b6500ee2d74506840f02520a5c2ad85610abe172c2c885b10b6e16b42c382c102a60544260819f077610ec21e8b6b94122da6208847896bb103c094804f09ea2d9c2af8b5d0b6207fc2c3815296cf01dc5b2c01d004a27bc14c83ed16c70c1415a4b5d88262d72592c1a102a1138e14b84e3164a0d64504840705812d8614b8129081e054c16081ff06b2138a5afc19f015d2d762078129052e156c2b0855f0b9616442d885b70b5a161c160815106b2067c27183cf092611e41dd843d14112d6e003801301b52d661d5837c96af13a41b08b5587560e02153c2a716a72a7c2d34b5183de037a5a7c5b10b0d2d2e20c852516962c925a6c02505492d2e1e7847e870b068c0a8437388b60f3c255437186e20e141b94b4980de2aca5a3c49707ee0f525a2c3f7160516d614c85b49687080402b4b4185aa0bb421483db13dd2cfe011801f12e12cf6205835b05812cee2d8855e9673017c03e4b3787d6140421a4b3587d6140c21a4b3380a201fc00240578252015a598c19f08f52cbe09481a102a20284596c5850ad7170c2b54b2b86be0b42594c00b000e03f202bc40500ae054a165c29b059507f603482ce83f307f411d81f8953b29ec08c44b380de2a72257c35d0595041618083ed085d040608280130201118625983c1095d117e23083bf08bd2c9e1a483388a83100c214418f819203fa09bc1270052063c09b44e58a2614442a044e189c20f2427241638842058a2e9c27d1551171e10285d30b1f171c2c74b258832149426f4b2389be137410f836c964308641b64b1f825e05f400d4b09809e2c2258ec01507a92c6e20782bf852e0afa58cc29700b60b0258bc1d104ad2c5611f825103292c4e096841d07a92c4623e8558961f1074030815e961b01dc2bdc57b1617172c2ad458d8b861632584c297057e01dc2d285c90ab12c1e17482dd0f492c160bd81ae96070a641838037056912661ea851509320e5a25ec297025216042d28153097a0b02580c305085d2bfe208843095fb096c1454afb852a0a9257cc5c90b492bde1ca833295eb049c09b4af3835e11e2578c29507b60b8c1524aef8aca15f2576c27301d2046213bc277013e046a06ec0dd00160382575c12b006a0fe40f6814895d30104158454f800a153c2a6456d8b8e15b2573c2850a512b961f682ae95c70fbc2194ae1825a08540b04adf87ba04da562c29b15892b761f5843095b7076412b4ad98082037a56bc0c9020514a6289852895970a6c5654ad5853204ac021801a8b830bbc56345538aa61702569c81310220e5a568c3fb00860aca567c5b10b412b362e5857a95970d7c17982cc95930bd4563c41515812b161af82f305a10216088808495870a6c1664ac185360b3a55fc41b157b108c0d84abb825a2aea559c29b15652aee0b0841708460c6255cc46303692ade21f8474956b144c0b1841d084214a2559c423059d2ac62108160955f04b40b14aad819a03f2555c0c901f92aa60bd81b485a70a6c1694aa78536108c1694aa5825a108c0b14aa386920cca550c59f0acb170c2b24a9f8b96167254ec42302c12a6e2d085b10afd2a6621f845a952f106423a443982f606c221bc437077a10e254ac3c9079e11d2549c3bd077e11d2548c12f0262095a547c27108ca17362e6828a951b05ec0cd45cd94ee148a2cac51104ce115c28e45718b2a17342b84a8b853a0a7c1cb4a8983c22a12543c1d1150b05ec13182568b6b0fdc15a45998af211f62e4858088f711ec1e3847c8aaf155c2cc454b8a9616d41dd4a83850a09f429f45d18b2615ce2e885729503119453fc27b14fb148c08d8a7b8baa15de2d985768b9f17442e74a7984c6065a53bc5cf0ba2164a53ac31f066129ce2238251072d) (ReplayFast.packedGroup 6 0x17242cd82a483df015c10589e515ae26ac06f801309d6282c5a289ef005a0f5c4fb8297054e24c20b0c9e500ae082c274801306c20864270848716b9015e10584e9002627dc201829701be26fc0f789ab018e2794501816105b2109c4f78b45141613ac5068b5513b204a405b80bd131e25c40138b330aa216c42c38056892f2d4c15f4161937e280c4f2849702c107be10584e903de0b541d88a0283df26fc0f789d9092f27dc009816d16c62d4450641ef8416279427480df16aa07bc506420b8416280a15ac3f3092d082e00980df13ee082c16c89ef006e0a6416a82b507e62dea105c0df07ae082c094801313ee100c0b685410b7617242c0815103422dfa147c27f150d082e4f28a0302c3276428580df00c204b4009885f10ba12342438a0714122c3c20e81a9035605841058257051e146c5b0493181be2d545068061025a004c4fb8403052e0b0459e8359137e08540b0815b083a24c450440578026015c0ff8b4096ab01842714b51890e282420c8b968b1316442c44b4d8a4a138256bc0df0066004c02f80c916a2282c2758a0d04322b5a5a5c32106691536105825687af037c00983d707b615325a0c12902a2067c0d18b4b14112ac605b80de896710642594931833e040408b80ad131e2e3c1a085a90ad6029a10fc12d043e2ac2357c4fd06f916ae10b84f904611696096821708420572271c12d09c5157e2858b54895f107c25741538252054a259c52509b9058e035812d043e058a206c12d0965037e50180df0a1627921c2c1290709037e06f829b140624c4009840d05aa0b9c4f7855f06be26fc08389ab00820ad41de859d96b62b022afca03081a0b545aa440d81be280c498855f135616741af840c8b3b24c450180df0abe26ac4f285a50042004c0bb8b550b3a01da2d2c04d0b4a04b44ec459d8ab6172c2ce8b4c8abf037c5018931002605dc4f2855f06ba0d7c50689bf0802012c0f786af0b562d020f7c01309d6282c0f782930465157e50189e501be24c400981770abe26fc03680c9020607fc10a89d90252101402681530b06172c2ce837f169b004c17689ef052a0f6c5a6455f8026012c57489d90abe106c1b3455f802605dc5ac855f00ed16ae5be82ed13dd157e00984050abe16c42c380e10b552d6601289ef16b60bb456045a5809a012c4ec89bf096708542594505880a2c92070c06905a5037e5018931002605dc4fb82e101c2279427c8505141a282c5cc85bf0b62157c5c4804f052e13e4506801305c205dc2828a0b173216ec2e485a5167a26fc20182c106b216fc2d8855f0b0203245be89ef0082037c1148b930206276403285ab964a263a070c93113ee013c00982e108060a5c0bb80e113b227945ac8359058216ac2d8858716ca2dc25ccc3d909d61502070c013025a279407089bf00d608540b0841d06cf121c50440e1802627dc201829712620b840278b5906b20b042d585b10b7e27940968177084a041c4d58367062e01045ad80e103de282c1ec854109d62834271c42109c52e5e009848d090e281c5048b95887e149423a4b938026100414b82e1009e0b0459e8359137e01ac08180c9171326ac027801305c205dc010807696af2d5c5064b7d804a004c0bb85bf167f16c42af807695d301bc553436780262d541b38025167e27bc14c8ae9065e2dee2468a0686cf004c4fb8403052e0b841ac82c10b4a17242ac817700ed0d8e1b3836296cf16241dd85910b712cae0368b2a940b1054167c29b05aa0b3a009ca0516fa004a24ec3e30939004e0098a028acf17242b3401380260b541d8440d820e26fa1d8c3ab0705004e50283b1002601a44c78063126201bc4ec8047002e280c17c841502d62d9c2af85b10b0e2c9420684af1419004e1d88a0513ee27940098b7b140601844ec805d131e0684023840f02520c445c4815516cb07fc14982308a9b2c0c4f74493818e009c2a64013940a0ec44fb801313b2103c4988b6500ca263c023816b164a16042e48559092601da592c12902d62c925b2c931137e280c5b2801313ee2764023816b00ee103c14b85610abe16442d885ad0b0e0b040768b70802724c403589bf000e004c08380db13552e461f48b6a971f101c1a082be88770f3c23c43b1876224c4502843b171b0a6c20a82fd059d155609684b2887728145be843a88db13341b8443b93ee0ec44988a0513ca2e342aa89bf14062dbc4ec807d081e016c094846d016e07fc4c781a1087605522aac555171b0c44501455580b20a5c03e800d003a00dc019803113de26ac4b880c7016e263c2a689d9082e058421a821707ae28341538b3c88db11b4594454d881e016c094829700fe068459985550aa215342c885b10b9616b42c385690582055407980a097170a6415a4b89881e016c21d4b87857e2e160528b838ad616a25c0c24b035d2dfe05b898e96ef08f40d74497853200f424b4b7586c208640804b2b882a0a6c17c8b2a96db0f2c1e6801a96c70a5c1008b3d16e22d3e5a785aa8b6f0a6c1f4803d05de125e19782b286c70d8c1cb443b852e2d8c2c443b1940a10ec5be83b116ee0f5c1d9c41708610ec65be8b75076210545bc43b187660ebc4fb804f0762105c20889d91412280c5b280770abe16c42c38384876327dc24b8a03009e2dd45b28077076216dc4ec43b1941a013c1d88b6500ee)) (q (ReplayFast.packedGroup 6 0xcf402a807f0217269c05240a3804e01844df81130016004c051805100fa007401b80310066042c19e81790abe1244507417993d225b424b89e0821701444fd89ed12de26a414a80e700fe031c2cd859f0ace00142b286270bde022407581bb0141039e0158af0814701844df807d006e00c44fb402786fe009c4c483451321009e1bf84250226002c03980130c460a5c19e8055141626e435480bd12d601fc0bc858b0ade2ad405185690ad616a415f82bd076e039c2a7802702152ad603f8055067a03ac15e85a90ad606fc0524a0b8026002c0898623067a2ad4597885f0b5a1624207805501d2282a56fc3e315f52ad642f85a90ad6015419e81a1014a01fc50cc0bd12d1188e1bf862313c624c6284843686ff004c1bf8b0e8d5703b4160437f8226002c009885b06fe02f450c833d13f6275c4b78b2d080a01fc35580eb126128661bf86a9165a270c0288b4110be2cbc2d680e90b12282e0d08154938712444ee49c180fe27d21bfc9bd067a270a168c6ab01d61942161c1a102a1044e08989c100260b0c16883458a1a10da168c11313110b0e56f899300c60b44242899682272704562811300c226fc0098ab5006e01f2089c113158a2702089c85b1382002c009811300a22cf45a08ae5068a02f45058b2d00fe06840b6833d014a15ac2d482c306b6286427c837e868b2d04009800b0226014405e8a0b00fe0d144fa4b41880a103c4fd4b3d93ae0b744ee4a0b92ea0b744b749f58342282a4e0c01313ea27044c849f593ea00dc504c06100f9270600989f50016279c42d8a0913820fb402880bd12e601fc59289f9067a276c509840f03420d6c0528b8305852c9620984f708692ac62838436938726e402989bd138605b45584b238e0e03cc3784acb93d205b44e94a0d875e2bea4ffc02b08062bc45a982c0892f00ac5788403092d27de4b489c3137a26ec201833d00aa00ac24b8af093eb27dc03189ab13e20b8c5074987867e0cf44ff485b80c62b0a311c063135518861d0811c82a7216442d83968227270c16e89bc8017004c02f8b390016007401b80310226188407f8103022e07fc31189f513162c940ce89871596103c506841102a6262459a899907c62bec2cd847d1645054e0a9858316672a7c1514b2586c22622565c19d130e2b2c28e840f0b5a1624591c1bf02a927d619e8055165e2c8c10f841702be067c05385690ad62a7c2d482bf075e102c57d89f49647015419e896b13aa01fc05189a78ad215ac54f85a915f60ebc15f46239672002c02f80ff022626ac0908622934b0fa4219462386f627e2310c05f022626ac59c803700262b144fb41139672002c02f8013164a040c0ff8621022608544c4833d13c5044e0198031006e00740098113132626344c5898715e2166c23e816d0b01044e19e896f022626a2310c013161e017c59c800b020603fc08b8b25002600dc0188b230066007431086230d52269410a89e312da27844d389e900aa2cca4d2cb2d00aa2cbc4b589d5134a2774599c07f15e20354002859a965f015442f85a90ad606840534b2d93f605b44eb4b2380be2c8a592c05f15852c8e5618ab5956a27ec17189ec9637164c1454b0f8922264a580c053034210140a842d188360b42572c9e905ba278a56fc99305ba263256bc49109122852568c12307012b2e28e8b4f0b012b161d5850707012ad616e82d713e52ac620781a1140f281c28e4aa587e60aca543c85f081e068450344b3952a12ca539c411156d283619e833b132d282e0528b2d02a128264fc82dd141d281e2d6858902a1280e20e815e93ef27e416b89f093df12444fd49e58a0e16424ecc1ff020126fe21182d093571054168498f88422c8a4b8c05d158124c60298b2e898b016426245cb825a2ad22e4c51714e5015e14c80568a0b012428245c3809a2c922dcc299168d16ce02d8b628b630a5c59e45af824e2b7a2c8c3ed160104ee093813a826b049c09a4139824e04e2151c29505450aa614a82a882ab04a40aa414f8252053a160c297058105460948150857b0a5c15e42c3852e0b0a2b7c5b30add15862c885608aa316c42a845638b8616ba2a4c5cb0ac500162e48004877716e41dd40058a9200122a8c55100090dce28c83f106e5217e207805b067a0afa42ec055171d160602d8b7083fb0a6c0fe413787c204da28ec05b1635146e0368aca897b0a64572449b80da2b12223c41715c5034608780d0884f145424d4185825e06120afc12d02bd0576096815c86470a74191414b8256052a0a4c12b029105160958144828f04ac0a3415b825a056a158c29905610ade14c82b687af145c22342d185360b420a1c12b02850476086811c86cf144428e42b385320aca157c299055d087e035821e86c301ac5b742cd80de2a92153c29915a1067602a805b130d015e19582b28027004c4fb805700aa0672152c5670b35004e06f801305f6280a009c29b01be004c02f82cd06be280a0cecab1131d06660cc823d0339004e06f89bf002601445bf421985e22b02009c0131405082e01b82f100f907be0318ac08027037c02b801306ce0bec031816188362b0202bc0df002627dc105805702c20b5416c8a0313de2d1450584eb16ad058650180570416279456b89ab07ae004c4fb8403052e037c0b08a0d09d6282c5a289ef005a07bc4ec816d097a) (q (ReplayFast.packedGroup 6 0x2d4e05d81b4878b08fc128819b078a18042fdcb8916a61f9a1e2c3c5047e09440cd8395021e091c08883370532006c09681b117062e142fd8b8916c61f9a5c4c189031a21925c2cb85034a06844444b85872a0e2c1c887f703462b4a5c1c111021a02ba5bfc87303421ffa5b1c7cf0f861f2c0d0818b0bf52d66087811116b10f165b1823f04a2066c0878111078a062c0c68b590f952df624787dc95e709441238af296f7044408680af033e264a5acc14702560f0c00d43c5847e09440cd83c5072a0cdc300460384de0a2a300c10f0222180c300801a878b08fc128819b16b2043c088829915aa006c1e285e116e32d941848b6f96de05940b8879696df213c0b5879296cb2d940b9816d109d2d96431816511050f1611f825103360444087829900360f145ac839505660cd4088810f0532006c1e983cd04a2091c23c80bb035d2d8e11f825103362d6408781110fce221c5b1801b025621940c481650bc12d8e11f825103362d6444387e70222043414c829b11822364015840f00b62d94432818907ce059457a8b630af12d961e1814696c711f4161815116be203a5acc395021e0444096801b05320f0c19b8b590fce2d8c0a3886496c706243014b59872a0a6419b8b590316180a5b0c48d0fc52d661e18b59031a180a5aec48d11792d660a387ca96af121c3f545fb821e04442fd85f900352d4e0c587ca96a3108c03785ee969f07b40a2459784d6080c145858f0b2d2d3614c829d066112a625184a907a912c61e483bd0961295e18e8315082a0b4a526c2c506250e1e1c6838706dd06de526895f05b6295a0d9c1b7048a06ca0a5c3ef02952d1e1aa80d0968b119c291c27b0a452ae604c8ab88117023c0454b4184f62c3a045c08b00352cfe1f98b8a967b0e3419a4b2f8b1e15d2596c06703692c3e2328522897312e4290446f80ce006a222c093033505e620c8178864711bc29140838336020c222832295e3130c2904ae584ea12ec2904ae1815a06d256bc323072d08ae1158436958b0fbc0a24ab587ce25aa550c3ef150f00d40a345c587da1712505c3eb141528662078150942f2c344b540a580ce029250ac0ed0b01284e0118b0d13c5282e20884fb0861281e0348160940707ac06e469981ae1a62500cb3f0b0d015e1fd82ff00ad009e033802693ff01fc0a789fb814203bc2a749f78ab211f4282443b879210ea4f9c0411715270e1fd89c2937700fc4dd45ef87f6010c2f749ef80d62b820f8c03f07f207c40a449ed89d20e9c1be49e787ee0ada4f1c3dd12d527861fd8043056d275e00f804900ed27561af82ed137d270e0218b8a93830bac02b40d983d60362204c3db15f5015e01e8056870b10241c249bd87520e0a4ddc3ef137307ac0a449a987d613ec21749a780da2b1a4c4c4151311266e1f38afa931b101c00f898c87af0c7c1eb499983a208924cbcafb0b46158403b499587da2e2a4c9c077162205424c8c407131b0cec584498b8a1a0c2c21b498985ea07f24c3c4150a1a0be421a49858a1a10c24bac42302bd25b602989c092d700a40c48af492d30fe40a44967877a2b023aec03500f91cee1318a8c8d5f024c19c4627882210ca311c3ef028d17be2d0815f02920a3c0a3458b87f605222b7c24503350dfe1fd8146854b018c5c64117880a05bc0a8410b8a4a12ca053c40f00b6068c19d8a06814b06b420e8aae804f06b4501400b814e009c0528061017a105c0af819f00160c2418882d50026045c19e805513e225cc03f802b0215045e052800b084a045a052c01300160b54013806106fe15bc183849113e6015419e8ad7083a0eac05e815f12ea067c03f802b014a0a9457d83e30d5e285a2b7c55f141d15a602a885d034a2e122afc49100250dfe009837f13dd125e0c183d487030f1c22c437f804e01845534117822e27ec18889f8822f0bec17e8a0e804f009c053c0130922123c2448993132a265c0dd85091311009e00582d50026009c19e8055014e276c188830713ba100c15f85a70b5215242b580bd13aa25ac03f802b011206f405240a7804e015400582d50026217c2d68589081e06840aa833d0b5215ac05380e9004e015400582d50026217c2d68589081e068419e85a90ad6029403f811714310d16072854e822f045c05340278016004c01389d705fa270a0e1c3df00fe00ac0c6808915422bea013c0130016070c013898713de278c24789fd057b14240dd41c38026002c01389ef061227b416a81c3017a25ba0e1c1a100a6070a013c2d505fa0bc405e806309220684029802713e625d40e1c07f005602942b48a9f0a922bec04483af038a27d208bc11713b205520ddc41116f105e654a84e682270fcc15b40a388360b4a02cc053150d01462798b4c804f0cfc169841b1429002e009800b0226009c03089bf00a226144c6805900fa007401b80311316259c0518993082e0af459b898913322d541f1899b05522d4c2d840a380b227fc1ad899b09c62622028c02700c226fc00980a300a20cf456289f880a3004c0058113004e01844df80a300fa007401b8031082e057c0cf81790d5206ec15e80510a1a10d41c083e90246066436d81c30e750146028819f13c225b403f80a5054a0a8a15ec9e716aa284c1ad875c837701444f6896f13c601fc59a80a5140215a41f18a9f055105e64de89bb12d2) (ReplayFast.packedGroup 6 0x2db21e2c34b08650df60d880ae86a3146422f43378a0e04d61f4830b085d0356283842e8137043c08680fe80070f1411f825103360e54001809b066e230409a87b3006a17ec06a807b11b20d4440780b911de0b5c36c43518186236447782d7067a1b6a06ac003078a04d43d980d500f6058206ac003123a2d8c00183c5026a1ecc01a8865013623043f38351003a03521a8c251048e05940b98887121e105c0af82fd12e206d2115cab5028b15fc567899a826b000c11f825103360f1404d88c10fce007409a8865007e0514487817705ce08ac1a8848712390d465c181ad06a2221a115c003047e09440cd83c50136230400e87e7026a219401f8145121e0b9c0bb83db101e01244eb855b0ab22cec4818a9f08fa2be42df80e7160223bc4438487123a08ac21484e9074e0f9446c82c106b20df21f2c2f302c108ae2008403124623641ae82f3137d0516460813510ca051411582d505b62b1c46c414587de05ac0a288871146105c36885a08457230409a886507de20bc115855b153e2b7c4908b4f114508ae08380771206211c0278b2b11b104d60b88ab50afe2cec115890f026a236402782db00ed08ae0b88ab50afe2cec17389d700ee121c407804d123a2e0c0d68886826b05c406acab50afe2b3c502899a81371f9c00e8043006e01042fd88650f6620bc0b8809b01aa240c0838847026a243c2d7857908fa043c0868b2901fe228c0ff835f042a23642c08886826b00740838847021a2cac46c804f00ee0b7c4778b2911460ea4115812481ab1f9c0b8855b159a2bd409a89e307ca077448788a31242140c48184b10b21026e01b87b3008621940b8801d0136156c56689e3121e0c14481409b85aa01dc027890305da2362001c3c5047e09440cd809b00061b5400180d50f550f8603f808881ab08fc128819b078a026c00186d501aa04ee24787a681ab000c11f825103360f1404d86cb031a0e5406a82a1066e0ea437140d5847e09440cd83c50136000c36a86cb003a205c3cf812700820bfc3c6813b05fe05843d1829707c202ec3c4807f01a90f8602a855082770f84099818d026e04ec5b7817303be1e6c20e87af166a1eea06ac0d50f191b563658395006e0cdc0c686de8d971e1c01a80330bf612343f184110d961f841888b368d971f1c3e5823f049a1fbc0fd86d48007000c5b080030d961f645648b7c8d97000c04d83c5091a1f8c2088b5d0d960b6c3eb89e50fc11b2e00e804f00ee156c54f8acd17361f2c1f086ca97370074087811115aa1f5c1ef8afa96bb1f8c11f8251033605ac0b887cf0f961f4c2d083ef028a1b4611484308d9717ec57a87ca8b93013c088810d015e06b43e7857d82d604162078b7a8007026c1e2801d000604142be804f0b9212344058b83033e06b4441816b081e05445bd858305b62b3445e81370086218a2e4c04f052e007403f848d0b9222f4021804110c620ac0938171026e035606a85788b930b6c0e1457d8afa123446a457d88362b0416a82eb0b9202ec2be45c983862d722bec48d10150d46026840516f50aa616a82e9140e2352082c003091e12344754003831a026c1e2801d047e09440cd8395049a172409983e102e22e6c08283350006013c50b82db05be22d447b804103f620940ef86d081ab03540024003882201cc00e800305aa031450382a8800705c41f0896b0afa15940c68a1700060222082c5c902e20f844b5857f1676026c1e2801d022204345648105142e275c027804d10021b2c43b410588220b5415482db06a222e4082850911350d462088395173a14342c88337074e0d425cec9e5111d0aa60b883e112d615fc567801d11a2141c2c882a911612e6e0b883e112d615f42b28411031a00740448003142e0b544d4468391a20b7c47345c98b920634039809b047e09440cd8b9b16de282c11f83670d052e6e0c6823f04a2066c1ca810f02222b5419b86de9733044408686cb835a02ba2e4c09b082208fc128819b021e044401385a10b922b541f78ac50862111c11482d50ff6070c44745c9804e01cc42980c51316218204ec24d0722138c5cc409b878a0034007823f04a2066c1ca838b048e09341c885c9013606c404e86cb02e205dc24188691226229c1f7841709c60f545cccb4f084d1b2e1288247013606d424186ca972f02dc0da46d583be1b52365c0b70f6d027612883c5047e066c36584830139205e40b8043006e1e4a40bc79f006a215a04ec3950fd61edc0c6803701391b2e1288247013606c40da83c5003a205c36583e1091a120c24789130fd623cc20b898911ba013c50b82db120a2794462481784a208fc0cd8395021e044456a83370906205a5c7c81f020e20e44478b8d842a2ca240bc7eb031a19ea365c48310d1196e087810d020e214c419821501f9026e1e2823f04a2066c5c784830135178e02088168aa302ec3c4409b8bf60e54434809b0f6e00dc19b867b02e605945c6409b824e1fac00e8395021a05c409b85e30cea19342be857f0aca026c4188041013b0cdc33d409b8fd6026c05d881100fe027406a855081371fac1ca8335072a0e2c1c88111021a1b2c32d808901362e4e0578ad2971f0f1411f825103360e54087811115aa00d419b84830fd61edc0c6867b02d605dc5c6c88912262e2620b815e878b08fc128819b16b20f125b1c487121d)))) (q (q (ReplayFast.packedGroup 6 0xf9611f824d158a2d6401f81f6877308fc126841708622b145ac85a1094a00fc11481f683971edc1f483b903950f8e3cd898b0f550ee63c983ff082e10543cb8b6f0f46068c02d8ab50b3205420e5c79b013b1424218409b800610fc04d81cb01390cde46882db11710a26011801f0f95072e1f48b6b08b6104423a834b0a5610ba072c17115690276001809b110e01543f187af117a007c04e80e510c62ad41f3857f1676072c50b89d7009a202c5cc888283970b5416d816111a903963d783f50a8e0fd45b5809d01ca072c0248b991015072e1fa843f08b6027444388bd00ee156c54f8afb07c6146448b40e591060d2c026816100ee23542ac80bb081e11f42e1880a813b10fc0b581711106218c44f812d083a0fd45ac809d001e0f5204dc00300aa094411f8187032a0fd42a3833713ca1f8c47f801f0222043c56a88bd07ca235402780e507fe12c420e803f110620ac0b5810700ee210c2ac809b15f20d6442340e587ca23540278295003e10fc0e58919051205ac441889f004e057c2d089ef1016067c0ff884300fe16c42d385a90ad611d4050851f01ca13141dc854e8513102c027810f021a01dc2ac8af90b62211c490884283970f9446a8abd0aba072c1448525074e15122aec16b1106138c44f41cb809e007c03b84c10aba067c2c681ca957b13e444f49ed882211d24f2c003047e09440ca89e50822000c21f84750822000c11f8251032a0fd421f852b078a11624f2c41107ea10fc086842f0696116423a852d0a5e04924dfc4ef086124762638474866f015400187af066e1eaa435c0ff04490cde20883368a8f04440878ad505aa05842a387af082210bc28387aa8a8f0b542a382db11aa23443c6c41101a9151e16a88bd082210bc28388b880ab000c128810f047e044402a85470f1a21ac56a8195110d21ae16a816110d60b9c170886090d71e8c16c879e8f1b151c02a82d50f1a1e9c16e8b350f451e3602a854705aa0ba41708b3511991c0638082e705d222d2380c7a705c61e7a2a3c54700aa24741748b288a8f015416a8003123a0b9c24385471189157e458854787e61e321bcc251048e044408680af157a07f202ac10f022201540bb83790abe2b54435801f0a8e1c0436a8403009e01dc2ac8b3b15f216fc42389bf06b2121c46283db13da10a2380c54706f226fc1288247022204341798ac1084606c40578b8507521c024dfc4871209126e024804b1012126c3f946d5890e23722a3c3790222043c2af8ad50a8e218402a886b003e000c0bb86d507ca26fc1ff841d10ee01345bd807713ee20024dfc3db087e007c23c89bf121f243c2ad49bf803e275c03b8801009a06b443b46d58abe151c088810f15aa109446881610daa226a430c8b907ca22c22a3c003087e01541bc855f10d6007c088810f15aa0fd40bb8403009e01dc2ad85590aba2cec2a48af90b1a16fc423835910c222e44df83d91192044408683a709fa146422d8547030e0a241f081cb16be1ffa4dfc403021e043421484e90216232c2d880ff1071218602a83790abe21ac0bb801f009e2182435c111021e2b543f087d7090e1fac01283e510d61f622afc37900aa000c128823f032a121c2af87e10f961fac01183e50fb221ac491c7d7110f0fcc443486b809e05dc430c0770ab61fc654f84088abf121c11f8251032a0de402a81770006007c2af89e50806013c509807710c221a42ac8b3b15f216fc423835912460bfc42b83db085213a41b9810b10d613ac3f84923821e043407f82d11065157e0bb839507160e442af83e510d2284c02480bb15a5157e4df886086f30de424887dc86f301540bb8425021e044400f855f15aa248c18b849111ce233445a8403009e0f6c1d580770ab22cec57c85bf108e15041ac84e906f1248e1ca8111021e157c56a833300060fd402a801f02ee2cdc21f845916ba248c2ad8a9f092222d456f851911ed2d860cf8b8296bb12444734b3789222ca624388f28abf01540bb8b2913ca157c4f18487137e15fc59d8491124623ca59aca0701892ca600f817702220434201804f1612284c009898d067a21a43fa8b7b015e06b442749e582ee0e541c5839102a6284c243804d0092237443b8027100126fe0bb8a13090e0134024890510fe2e644044971903e1b8e37181071071248e00f89d700ee013402586e3106a2e643f9405580aa247624387b691df02ec3d348c180fe0d042b44055800623043cf87ab0f0e22b4088810d07ca1e8c20188ef0f7e24744b880af0f12015449149719246016c02a8797035a1e22491c10f021a16c4160878f12430d6407f491d80560f6c2d3890f953e2bea477c419172923660b989e29183000c128810f047e044456a8195090e1edc21f83f308ba0ca4456c4910f4d1f9e156801a8dab000c1fa812b087e043c126839102221f9c18c801b08360f545ca842709fe1b52443c32916d51fc60bb87f110da284c243804d009224a44468b9910292196432841d08322232432c92908422222423c04f058120be4538b951159205e087803f01b5203e21f8b128fdf030c18947e785320a6c18c47bb87e60aca3c6c329055d1b8e087810d06be03fa36ac51904a208fc1b984610da304f40ca46cb821e036a2fdc3f305fe0ace19482b28b230eac14981248af30ccc22e455186122e2a258c10f0222) (ReplayFast.packedGroup 6 0x178433d85e50cf21f9c57b40ff8b8a011402a809b01ca000c1ca8251021e08fc1c58391022203fc0ca815305462dbc2a3812d06c2138c419837510da0d6c30286e10cb6006c2f18af68547013c00f83e9131a01dc4348559087e2e4457c845b15ee131430f40ff8b8a011402a809b01ca0e54087811115aa0ccc07f8111021e04ac151867b0be2006c01f813d0d322082151c16b099621da07fc111021e2b542e2801f009e03fc2d385a90b5a2a7c2a485630ac20f8403b816b068e0cec15188c5057a1ffa07fc0450b8a015404d80e501fe000a15ec02710e503fe0278111021e2b5400f82cf01fe205c15e851d057e283443942bd86760cf415e839504a20e2c1238391022204340d88b9281ff26ec02785a30ac201dc0b58817021e043440c8107106a21fc5ba80ff111a0d642058846902f04440878ad507d21c5e20b84470862143418a42cf809e007c38b816b10de205c2cf856507c21fec01382ce902f04440878ad5111e043457d83af108e205c1ac881b01fe041c41b47178222043c56a888f00ee2ccc2ad45c5803e01140018055013603941f48395021e04440c381890b8a156c2ac8a9f15f21c5c56a8333172204440878ad5091223144538adf169e249238bc39507160e440a98853009e187c1b084e3106616c4436461f809e2dbc427885f081e2dec3fa44c585321044087824d072204440968b1300360ab4262842e8b8b011402a809b01ca1714027804d009621dc41d83611125171600f81c500ed132e4498361137620ec083882088bf21a445389bb106103961ca810f022204343f187af11d6235400f82df009e03940c4886302562b541998317117a187c00d803f10562ccc2ad807702d6041c441858d113d03963f187af11d6235416f8395021e0444072886302562b5419983170db2187c00d803f027a20ac06b871681cb013c16f801f022204340b8898d00ee285c489855b075e15241f0880b16f602bc0d688828137015404d845f0f5e0394088810f053604b400d80411056041c42189d511fd039602a804508be23ac3d787e30222043c14d809b025a006c00e88bd01ca218c01f882b028a103444f4145820e210a072c2e5028a039222fc09b008a000c22f83e9053610fc5898423072a09341c885550b8a06ec2658333084e127c22c45c1825a13da22fc00307d2026c022838b0722170422f840d130e138c1b78a571355245e45c82e511cd117e0228897059f1224453422b832a117a04dc22b0136105416782f90f55140e24487b689ef0fa41268391087e06ec1ea850309ee109a115c00301360fa4115816b10de261c43f422b8136105411582cf05f21f82443c07716220e12115c09b140a08aa367c87b05ca21ca347c8f305ca2312167c9a5000508ae022809b082a000c1f4829b072a094411f824d07220b3c199822b087e117422c819502560f540dd84c5893e13bc213422b803e08ac02680770ab211f41c28b73120908ae1158111021e0a6c095801b007e0f8e40c8107106a2cac43f422b803e0f8c439822b109d0f8e00f804d00ee156c2ac8acd08fa0e144348ab511890de642781890db10b3e2e0809b8572011402a810f02221f8c3d788eb1106007c0b5804d0912244c04d88bd15aa218c06282a9142e0ebc5bd409b809a05ac00f82e500ee156c2ac8a9f08fa2bec1d785c302a22d84405404580aa026c02287e312261ebc00f83e30d1e1314441816b009a0e142c18587159a2cec03b82d506f2202c16784b1008200fc45e80e510c5131614d810f022204b4211801b008200fc45e886302e22ad42bf8b3b098a0b3e16789d68d1f0f8c02a80450f5e1f8c04d891304a2043c11f824702221a3c1bc81b510160694367888715aa065443181890ce9221e02a80450f5e0f8c128809b048e1a3c1bc81b50d9e1f8c4058913105622f44438ab31105221e14a807f0092007c09483850b0623fc2a7851b018e210a367c16b12ea220a347c2f311fd0f8e02a804507c623522c6cb8d10850f8e02a80450f5e026c48987e307c622f416d88c1098b02ec40543e380060fcc19488ff05fe0aba022c04507c50f961858ab0808b08fc1288045032a000c1f4809b048e02ec0da83e5098a0c2c2238433170a1054344855d82d615aa262c3e50176094404d8247036a0444087823f008a065456a81cb072a0e2c1c8855d07fe105c20a8413170a15ac294816b098a1a5c346846515a515761f280bb04a2026c12381b500060fa42ae815f170a15ac0b5868e8ad71f3c444887711821fda2aec2f508650f96088810f047e0944022819515aa000c1f482d507ca0cdc20a843287cb08fc1288045032a000c16a8111021e2b541f4898b0866105444982db111d0f1625880d486a306c45c141cb803e00943eb4045813609441238b5306a201145c1809b00060f140e5834b171215745c283e48abb05ac5b78437158a08b443743e580060f140e5804506962b2455883370d110d46022810d069a0492022c00307d211741e3809d06a20f9411f824d06a207d400183c50222043c1f4845d07a20f4c022801a8a8f05c4429435186a2000a022c0dd0089131602485c30b0e2cec564833700ed0f161f4832906020aba0e5c09b00060fa43c381cb08be116c1e383c4894b2bbc04441cb8f3e1edc1f48251048e072c1dc87970362068c36781c50d1d)) (q (ReplayFast.packedGroup 6 0x1e6a06cc10f00420a2406c87c680ab0fcc01b83030565011600180c30089000e0228003072a01540968379066603fc09980e7020a23aa073c04500aa04b409980ff083a000c087838b072204442d080e707ea00d40a4801b0536233444b84e313de2bac11488fb107e0dd447b835b09d61de2073c13300aa01140968379072a0ccc128823f032a039c00981730cf5054e16e82e3116104ce248800300aa0e54022812d06f20ccc07f8105004e04cc128810f047e04440a9829b003600d40ca886303121b7a0a9c80b06f222f4087811111aa0b5c19e862f033a1d62082c41d087e0412099c05501fe1074001843f072a01140968379066612443f1810587d204ca07fc10501fe23cc24388ea81ff011402a8251048e054c01a84b101fd054e0228055020a054c1ca812d06f20ccc0018251047e065416782fd084601ec56042fd872a0ccc36e82fd00f61b6416b82e311a90bf6458833b11890b3e087811100360f0c1e8845c82a7061c167815301cd0b3e01a8b5882a704b41bc80e502a60b8c15ec7e30312218a0a9c12d07160e440a9809b08460af40c48853081a138c1698ac105f60dba15ec4910fc5054e08781110572054c3e587e3057a05cc2f986a9033b01ec00d4153831212244344105808a01541288247082e03fe5cb815e81cf1f740c4801281cb0b3c3eb405581fe015204dc39507160e443ec818902a5015611f8251020a065402a80450006091c0d7835101362e140ce8b65035a062410c88d90afe2b3c07280e716fd039601b80e48433202c0d08882835b213c0d087f4833b10fc5b4409b86a2091c12881af033a08fc0828195008a026c1e685f903122164306821915ed026e02a8351048e09440d7819d047e04140ca8045072a043c088837906660bf404d82d5003606b45b286750312215c1718862835b0e541c58391035a2b1c2654379821e044414c803700350bf61a8824704a206bc0ce823f020a06540228395021e0e2c1c881110666026c00d837d16ca0de417e84cb899621da1bccb65072a0e2c1c88ac706f2132e0b2815286fb01ec3444351848e09440d7819d020a01143ec87cf0f861f2c0b281a10536043c08881ad0bd2006a0d6c395006e0ccc345419d820a0154128824701fe06bc0ce87cf0f861f2c0b2833d03421a320cec24704a203fc0d78395035a08fc082819500aa0114001835106fa0ccc265819d031201ec36c419d909e06743fa840f067a01fc0d08b868997043c088801b0c02132c316437d848e09440d78351021e044401b84b100360f4c1be84791709132e0c4833d0fe90df63048b710bd10d4616b837d006e0d421bec8570ffe21cc0c4833d03421b321a8c2d5167d0d1e128824706a10b3e0c48856835b0f4411f8251020a065400183c3072a0a642bc4105808a000c1ca8251021e091c088812b15aa00d419984b1003603fc0d7860f09822e1207fc0b70089026e02280b7053621dc1288247035e20040d0860e80ab0114087811100aa233414d809b025600d400d409b90f61f740228251047e091c0ca80130312059405b81af100a068433a405590f60114087811100aa026c0b28013025600d400d8611034202dc402409b8fba011404d800281cb043c08885e10bca006a04dc40f00b6044408680af100a01fc16189f50b060d0456688f3087e11e420884b111d600d44f1801280ab094412380b7035d0116128824702220434022810506fa011407f87a701361f7402a80e504a208fc16781950026062446681ad07160e4444b836109c60dd441f88fb06b619fa167c04500aa026c07280ff0f4e23341a381ad082e04144798407009e000c1f4810f02222b5445a85a105b601dc2ac8af9108e0d6416784cb11ce13d421844cb821e091c126810d10d50b3e1b084e3107e16c447d41ad82e2004c44b89bb06c22094083883e820b011407f87a70006015404d80e507d2043c088810502d605c443d8013059e225a082c4cb000610fc02a804501360394208847901fe1e9c466804f068e094412381ad035e041443d41ad800610fc02a8045013603942088479035a0312265c045013603fc3d3805501ca000c16a82a30d0513160b5840f1611102e458804f06760cf446287ff087e104423c81ad0afa21ca15ec2bd0fb10d1e087811105122b540e5413388ea116429581ba81ff000c02a8045013603941ca810f022203fc099879315aa0ccc281841102560fa421f847508b209341c88519172a14b4213863107a904ce07f878701361e8c02a804501ca000c128823f07160e440998189032a0d1c5b7879b025a105c1b084e30f1e0dd43df835b0c0a13dc372833b0f6d0d1e07f823f04a204cc0ca87870312026c3d183470f6e0cec33e437d86fa03121a3c23f04a204cc0ca800300aa011404d80e507d210445c88af708660c143d542a387d21e3207fc00300aa011404d80e507d203fc16a82df0d0612243c688dc81ff01140018055013603941f4810f022203fc3ec82a302d605c43e787cb0fa60b3e56a8716857b0cec3f542a3809e043c08882a30f962b540e587d700ee156c54f8afb09120ebc3f58b09067a17243e142a3809e000c1f48251047e04cc011819500ee156c2ac8a9f15f2266c3eb84890fd610fc5c8845b098a1f3c42f840f16f61f0a07fc0450b8a03fc0b8823f04a204cc0ca810f0222) (q (ReplayFast.packedGroup 6 0x3c6078809b849a0e4428c84268113200403a87d90b22026c4eb855b0a92007c03f83f5008a001c044409b85d2233416a82e703d622c2028c00501ca0114023800700ea026c17080f3024e007c03b855b0ab22cec2a48af90b7e0acc02884871021014603587f308c6124402842b3808a16441fa800700fe02260a3818701110146201804705820d640a685910b6221941598051083224145ca890a80a323cc47d8051112d10660a68865000e16442fd88c5172a232a159c14d10ca16441fa8007002e01d4126839107b61504274882f029207b41598427101e24a2159c10b09c5049e20182e100ea16443e181270ab6156454f8af9057e0cf43f087dd0bf6072c20487d6824f0acc3e940f385c2011400380750b2203cc0e5801f0f861f3c02c87dd0bf61f82079c073008a01c420182e1008e01d408680770ab211f457c82c106b203cc09387f6828b205420c80f081e70b84022804700ea01dc2ac847d0ab62a7c00380f2824f27642c040f3880601d41708b09067a1644580887b10fe17ec204887281370114023800700ea16443f1880b003e169403b855908fa026c421806b1106103c2e1409b90161f8c02280e500e6038c04d807081e310fc29284768137164400385a51182244c20e80470b22007c03a80770ab22be42d88b95123100160728045008e01d42c88251048e043458a82890abe01dc2ad8559159a2be404d8297028a067c0d78157036a01ac00288630fc6202c4218127142e062403f854f075e193407882c0800b0a5c022804700ea0a2403b85590ace2be458a8403058216a43fa87cb106601fc05080f101e617ac00245a9808a011c1ee80750b22284c24885a912461f7204dc8d5013616bc42c455f808a001c2af82e10b4b169416f88ea8abf0b5446a82e905ce157c46645a585c20b6c47f85fb1179151e3fa885d10d10af61a08b08828b2c5403a81450cea071c34381230d25051658a81c1037a19dc091868081cb01140398069018a01140378145048e01a412881af008e001c03a8591033a0bac0728883109e1f3c15e887285d70bac3dd40e5808a011c072891310d21fac46282bd85ce284a072c289162a011402383850b0e2cec03b8547034e19d407282e70579157644184871111154e17581ea8a8f202c17387fe86a301a406240ef900a20fc3ee887b0566007c03f81a101dd0ace03b89d701b1051602280070b220fd40a3824700d2094403781af00ea05145c2868b08ae1a520f5c329054d0516123804500d2094403781af033a164203ac591001701d4005835107ea124c022800702ba05240f582b300d605dc0a2882a86a305dc0b88862801701d400580e70f5e124c0b9879282bb05dc44f407582ba01d420983e9086213d444d415d80ea104c2a9407582ba002c2a3849301ce0114035806d00ca16941a880750ab905762a384930016039c0ae84170b4a0ed40ae8247082e0e2c20885290bca151c1f48493008a001c0a4800b01ce16940f684150c4610dc14985450a7e16544f083ad062917962a384930016039c20b85090b4905762a983e90a8e124c02280070292005c00580e702560944123824d072208945bc85a500ce05740da843f07aa128421345a582d621ba249c03b0925151e0058b6f082e151c2a9879a8a8f002c5b78547082e154e1f4809c89c7094412385a5165a138a24ec5530939124e1fa8193028d002e005805f0005002e00580330d950f4e03c8002801717941f4800b07a617a4061831100fa01740308063017a2c0c40d88970ff621bc44987d3111e0b5c24988368bd3002c44d45e58bca002c44f45e5801617940b6886e8bcb018400145e3816201122e4cb230cb9002e12882470016000c02e806100c6017c0d788350fe620ec0b681a110860d4442485c586821c122d6c2330a3207ea005c00b07a7001c0188044859f043c08883d107a6006a005c2cf0186038c1c58247049a0e44001805d00c2018c5b283e900160c442868b25044e0dd456882308017038c1c5839106da21fc0b2800a8007030c05e8002859f030c1fa82cf028d0bf620c8478859f064c02282cf00f224c2167c04500c6018402e824704a206bc16782fc8b53013c012899681df03bc2ac45a7818201122d1c10f022204b4037801a80a3085c02845919146240c1dac10d0b21053e1f3802f161a2bd2077c1290ace11f40a8814f01420ed407780048aff02ac02242a985be0aa22bec067015d15e6479838510f5158e07984c3109915862e8828a8a070b9c45c44f78d521a2404f86508997202c16e880089630df419f833d11b90f36037897486fb0e541c58391100a2b4c19d880086f30cf434642cf859e21dc0b688d485fb202c0b687f6859f0bf4475833d059d0bf60b6849110f50b3e10c8704856705ac0bb888282772b9453d8aec826b0b7c4c640e781ce1e2409a80bb02761eca09ac2cf008a039c3c4806900ce1e5c0328251048e0bf43db81b10346122415987a7082613bc09a87aa85fb0b3c02280e705fa1e221a8c015002e104427b42fd88220bf2181c3e90c4d0bf621f80ab08f10b3e07387890f5e124447742b38f1e1e5c3d1838b048e09341c887bf044e0dd41ad82010de508a6217841507160e4416584ef0a0e0dba0cec41b098104ce15381058652066a07fc0990189039e3d58099018a04341d481250526) (ReplayFast.packedGroup 6 0x266c57d87f501be0ebc15942bf853201d42c883e9087e104415482b9116a102c2f942bd8b2201440c3819308ae030414c800500e60af43fa80df067a18ba15ec04f00ea01dc2ad8acd0572164457a814f075e22d42058b088553005c58e41278822049a04dc525013501462c88005001a01440ddc045002a0fa42088017087e0f54126839103760aa421384a1093e052458a845a855300541f48411002e10fc48e83d4818f01fc4fd405180a2013c03a80770ab211f42ad8045052e00141ca838b07220aa415e806b057e0ebc1db84070fd62b4c4248a1700fe153c063845e857f0e541c5839116120afc569833d11e60c2c48242bf86760d04402830b10110aa602780770ab211f4022806705520afc19d838510f60c2c43f42bf809e01dc2ac8af9008a019c15f82c100ca11f44448a1510910afe203840f11110146027807500ee156423e8045000a01cc2c88139057e031403380650af2264457c847d009e2224424840f00a10afe2c88005008a04e4027807500ee156423e83e901760af420b8432857b0ae42b58b8514310aa62628b09080e222209cc015002e0fa421f841107aa10bc23a824d0722131c4d48426812b2bec54d8af4803b0c043dd400d800e00141288247001a105c00e8095036a057a078c55b0ab22b3457c82bf075e101c57a8868812b001c025c0b300890076002800d082e001c022800f0b220fa421f809516250036078804b000e0114006800f0b2200141f480750272001c022803d10e621dc16d801d11120d1c20382bd0fed03c60258007008a00f400280750b22053402680f1066e0aa41a38b8505d6156423e838502a2103c46e42eb803a01da154c007008a003400783e9027103c60258007008a00340078591000a0fa403a80d907ca03c409cc43f08220f5404ac095024f2e5404d40f1829a0074003834701e2200440280a7102103c6026814d00ee156423e8af9070a15e442f88dc81b30b54558404b800e01140028591024e03645b98415007200f4003804b007a245c026801d00ea01dc2ad8559153e11f41c28afb007601d42c883af07ce0544434819f001a003c1f4843f07aa03c404ac459012a116a025c04b103d049e00281270272226c1c88007082a003c2c8838b06c21704271836f154d06b60038ac68273001c5b94127800a001c022803907c5036620a82f51349012e37188b8800b01cc2c8800500960b5415a80d905c20ba417387010a06049c4588139000e00e44b84139853601d42c881110b46025c43980b5030e064c20287ff10ae170c01185990b5d036602580050b220b5415a88bd05ca0304475404b81b2012c441804d000a16440d6849310c5044e095803b0035012e06c8005021a0aa414d85a30226227c025858c822703640028113117a0aa414d85a3007604e443142a9822622f401280750b22044446a804f0552218c0c9803b012e0cb403b88eb0ab62a7c57d80b3075e202c159c33d16110aa602781ad822622f409cc3e7004a01d44cb41138b2203ce1f9803d0271036600280730b22044406c8491022600740128023024e03cc04b82eb0326037a089c49101b200142c881ad0566044c20c82b305360ae42d1803d10c222d2089c00501b206b414d82a90b4600f401c811285d70fcc4e042b38b2201d4003804700de01a424d82eb00ee21cc4fb87fe835b124406c800500ea1644128824702220acc17e8007008e01a40d7849b065a067404b8187032601dc0a781ad07b9126e24d887a85fb0acc24880d9000a164417e84198a0a21ec02684188a0b0944123819d016a06ba20cc4050831126e4028a010a09106603a859104a2091c0ce8b7b035d0bf615982a98922001403a82fd170a0aa4024807707bb156423e81170ab90bf604c82a8856701d406c800507b61244487842300de01dc02482b317320aa624382a88567012424d880485530e541c5839115a602d44794113821a2e3a079c49310ad036600280d901e600740128023092216440888127012e064c08940f3892203cc03a85910552013c03b855b153e0acc2048126856701d402780770ab62b3454f85910222025c0c381930b5e1024089c11310ad0aa603a85910222233419680b5012e20040c381930092216403b857b0b5d07ae02480b3100104e619782b681e7164421f808f012200ec01c803d00ea0434079855b00ee013c026804b10ee20ec5c6889281e701d42c88acd0fe2207c42b83dd027211740ef83f11191036600280f30daa01d42c88111009e01dc2ad8a9f159a121c0f58409118a036419785af030e025a0f5c03d007623144cd8868824f0cb419788b481e7164400e80250046121c06cc111118a036443440e582221ffc3fa80d9865e02260c98096800b011400280670112157403a8045000a019c044859101ca157c06c80f3003e2d5a079c045008e01d403b855908fa045c0d18905076a229a06cc045008e1f8c4418913003e221a044c0050176164421f8045000a019403380e500ea03642bf808911aa220c42185b305fa2462044c0e5000a03640228047000e01d407985871676022403b40f380ea039400280d90afe164421f804500ca019c17e80f310ee20ec5a188e281e70114002806500ce01d4248887b107e16cc47d40d9855223ac17088cc8113007c06c87d280a31aac2c0400581ca0014028808911a9))))) (q (q (q (ReplayFast.packedGroup 6 0x53e18e831300c60b4a0a2c06102b504e60bd826300022a240ca412783c2095a08bc3a1050e14a2089c47307a903c626883d481df11c41eb40e7871a0cc2072c17b14f1013e1ec804e81bf014c16140d984ea2bc2017c02f133500b60168ade81ab0a6c2d140c780860dfa05ac27b0ae6173c05a8119096a038c1b740b584f61482053c0eb023102060d881b5010211ba050c2870c41026e1928396812f082411b8206812b013408b404180820ada044c41309ea10d202cc10f0222044a02ac41b08e901461d3853c809f100427584288093001c560402386521162006c065015d00060118001001a1eaa011c02300ba178a011c00d0046000c031804f0542030c024404f848e09442c8800d000601840d7806300ea234440488b910fe01540d0837911cd012646888b905ae239a011c00d00ea000c128838b048e0e44086806300f2018402f81af06da1a24168883503421fca00ec3e7009d003600e800d00c6000a00ec001001a007417c87af05e622b200ec00101ce02cc0008591001a00743d780230f4e2cac3c7829b04a2091c126878905461edc0da833f034a2b1c257806f0f7e089c0248796803b00040738591056a00740608700803b0004073800d0b2200743d780b3035a1e2407380c10f4e0a6c12882470b461e5c0d781a106061edc19f86fe803b000407380c111590036000801d01ce030400e8001115a003200ec0030186003400e80750b220944123810d00c201740d78059119a200427b805102a5016603a800d0186091c030825100ba06bc1c5839500be16441c88059100a1fdc3f982dd014e16cc0a28ad280b301d400e800d0186091c030825100ba06bc08684f70b220b6416e88b500a30fcc581400d801a00043d780c3001a235400087af00ea094412388eb0006018402e8051099606bc10c8378803b0f4c00e405180c2017444180591015013e0178094803b003400080e7003a0004011c0c101cd00762c880f3062d0036000801d06220c14185859100ea008c006843f08222bcc00083110166039a011c001003a0c442c883e90f36105c4c2401d8b220fa400e841701a900762c882a30b2201d4128838b048e09341c881b10046001c023804f00ba017c5c289a5086e104c286852904460dd400e404f800201d42c8811101ce1edc3cb82b5070a1e7c0068583065a2b3404b818703261e4c01783e715e9008e03a80010b22011415a802300620f9400640238b220fa41e2401d821a193c34b86910ac61a12006c7a30f4e1edc3cf879705ae029a002c067018900062c8800d0002008c002804f066e0074341404f800203640024023800a0004011804500da16441f4841505aa08a2011c0b30b220a6c00685a3000a094412381af01ca000416a8005134e0a6c00685a3170a091c12881af00020b542c882b5049a030436789170d1e12bc113802305ca1ffc41c88cb067e012610086f080470ed444b4001801a164400283e900ea094408782470222008c0288001053610542d182f5131206bc217819d170a182400d804700da03041238251035e2e14303860b049a01dc2ad855908fa159c02483850f9e1fdc41a80c70a1208843774049872a0e2c1c887eb11122b4c4ff884880031644002800d0046014400e800100ea22c40248045008e01dc2ad8559153e11f4027806710ee0e1446e843f082211e40cf8a0d02a1013e0008591000a0034011801d116201243ec805100ea011402380770ab615642b3847d052a09441238801037601fc46e81b5070a069443b80a100d6179c1a2883a809301d42c88111065a02d404b88010326012404d88588047000406f88cd009e037c0008591000a0224011849310b2105c09683e900ea10fc07788b105320cbc1ea812708b103be0f5809a804702242c8849301be000443b804d01121644002807510b2008c03b855908fa0e1446e843f082202cc57940df811202cc14d800d0b46037c02680490fed037e123829b001a168c12881af0222043c077801b02560b3c04480050b2216dc20a807508f2037a077c089000a16442db829b001a168c03a8251048e011c03481af01ca124c06f40e5882a130206fc0df091222d42bc80251401037e43488c50137008c03b855b153e266a044c073008a0d4403a800d0002011406f8089008e005400b8591000a0fa403987d9003e01dc2ac847d018a019c43b838511ba10fc208809a81bf011c00b88cd0b4601b403480ef112d0226022807301120d440228001000a164409c804e81132bdc000800d000a164417781bb009f122446e4001800a013c00f802100020a243e389bb0fa500062c88005001a013c0288023004a00041f480750112004c42b8299065e02cc0728059067a15a44278869025a105c21f809b88ea116404d83d48113124c2c8405180460094088801d0396215c1968088809f013c006800500ea1644088805101be03c400e832d016a025c0c3819300ee156457c8547029e1ffc42e88c481e3037c028804f0572003403a8591092602cc03b855915f2151c078837d0962217447940f1809e01d403b855b153e16440888b0901e2101c0c38097065e266c46240df80a2164400283e9087e037c22c809308b5037e00284110b2210fc028804f001a0fa4039807504a2091c0888127055201dc2ad8a9f08f202cc0d78b13057a025c1dc832d057e) (ReplayFast.packedGroup 6 0xcf411383750b910f6e0d08389071e0d0432e80eb0912226438388ed164a0dd21ddc2dd0b2d015e02b80c68593235c0fec8bf05ae23b20dcc2d50eb9058645d88d305ae23a20a1c2530482050c0a483f50335011e023827502c222fc0d3c2750aa6031a0b0c04705aa270c0d3887500de058427f41a7829a1632023c29b0a2e094c1c9851504aa0e241248513049e04ac14a859907b60b9c0fe821f09320f541ff841b0776011c036806900c60b243c8822703721e2c3cc87c10f7208040d381290de61bc437b815508d612fc5b343bb8b320b9c09581fd043e0b54171875d0f32145428b829b07aa106c1c4839304aa12643e087a90f5a0924127851b0f22089c10087b90f32094c12481b102da168a0fec59905ce0b541fc83f5077a0f6c14a8249049e07f44b3804700da01bc03187910f321eb43da87bd0f1610142bd87b9087a069c1dd87c109f2088427343bb8252125410083bb0b1205522ccc2750b321ec416a80630eb909d609583ef04e9166617282d504a609244768901114213e448d851b108a16642aa8885040215ec48a81b102d6168e0d186848b3313e4124824f1692089a273c5150a26107c273421f8a2e145414d821e89f3145428984f90b31161628a85110b09008e28b8511092212343d480230f69166620f835d09b9165e24388f48b23124445b458d8af613fe24388c680af010c129824100ad12b628a851103da13fc2564587892223d22c2c1ed09591606289847a8aff122448a44e5852613922bdc51704a60924289841b140e06bc23f405780ae17ec0cd45538abe106c48a85530fca064c24189108aa7157c20d891504a60904043819b0aa6122447642758a2e145414d82748af3007c01087c88ae3145c2b6c51300a9139e1ae84e68ad70b8417388b28ad3240417087ac8acf1eb446982db1175158e2b182dd05c622ca2b1c8cf05b222da19fc33f0de1157e28b851502560a641fd83d48abb145c289848700aa22a22adc487123d154646b88bf05b61ec22a7c18b12e515061ed82d90a81045e2898116821303a40848aec81bf037c1f085650b09152618f83348a8f00dc2a84077809a05ac03b4521881e2c621dac0bd06710d5e04981988647105416540ef830603ba13cc2790645076e0ed8356847f09440008449047e066a040c3b5010114364a982e312c1063e035818e8a0b09bc57e421f88460f520bac21f06d5059e0ba8167144d140e0bb8a2d05b628c21fec13f07f9130e261896102da24f227bc26506cd090e121823903e9032e06580da89eb05940b8893a899f04ac26744e385ce292a26bc79d02ee2282264c4c9149e0b6c52c44cf825e065a265c4c912a60b644ac44c985c20b9c52344c7831606244bf44c587d60fbc0fa44c382d605dc51441e584c60792254c26509520d9a196c32d098605b449c44c3865a2522260c091003512e61fa8a8682b7098c0ad44b586a6133c1b744b194aa297c170895c86070a042944289848608e40fd41e784de0a22093c1e7024d05a618184b102d205d449e44b1926605bc4ed4303941e25840b38a28847b092c11e81fa80cb01940338302878b0f241de84aa8583173c2b9817b04fe0b02114c3c5045112b61fc84ac895f01ac55744a182d2257a24cc41f0931081657684bb0aea163c102427b84e609ec39c4205839e0812053c27b014e12e223bca99087e11da24fc26704ad12761fa8458893709ec0a9449784e217321abc357084d119e0e7859685d7119c175871288cf119c232870888ef0ef423b40d981da036223cc271051509ae13582710e710b3e14082ce84eb10541ea40d984ea130c2e380d888df0fd4237447383ae095a238c3ef029111be01a814888bf0fbc0cc42c184f60b0221ac275161d10a6021858a8833066c0cb803b12d1102e0b981711291100601d803903e50f961388b0e822711c408943e3883a11d2104c26504120d9a08dc27b02350f7632584650c790f661e4843087af0b1418d43d387de0fac0fc43c581da03a433943b988c602640d943b787e2116a1dac12f025a06c21d7cb2f0405051e549814687430fd422d419d8a2a06721bfc1b5035e0df620e85a086f30d541cb41098aea15b4084420983ea0fd410440a78baa15dc0534351873e04721a3c57105150d1602e8061035d079612581e5032d0786131819703da0d9a0c8c26303c20642197c2b713c200f40ca432d82ee05ac50e422386a613242508222865309ec54e852282bb05743cd431185b2255a180c3010d8d0b4613d82d08607074411043018cae1b0c09d86a08323064412b42fd80be03f217ac24b03290bae234877685a305ec0d784390132118c53e428780c2168208bc285022d08160748204814b0e8414380a4859f1364294424788e62b9a08bc47308e207aa052c247014a045a161c51903f1081e09882068583148c55c811a857f145c0bf8256857b043c0e98a84856712542758218854701ac0af42a184de158405342898ba2046a0f1c2630496078c0ca424782c6172c03380a0814b02942e5806b023908de155814e8377092c11e8251037508a639b80eb0cc5088e0ea842684331274016420983ea07dc01f8146840f074c00d41eb84c62a1454881d507a903c626b80f0839700f418e41bb9522125c12b41ad8076188a0cec1d504ad056e12b8a9102fe0f520a9c56115d9)) (q (ReplayFast.packedGroup 6 0xb402b805d0112145c2b6891e811300ac1a1816102dd0176242802a80af00b414d802b06860584023851704a61454124812b12221ec41fa821f07aa221420d89150362068c37e82fb120100b6023802d00ae22fc05b880d017a070c3f24057891600aa016c02b09161ec2015c051011200ac2248147005a015c46b80b90f61015e13a87a500ba2a82016c147011200ac028804700ae22cc46b829507be0fbc0aa89bb095a208c470802d0b3602741ff84110826105c46f88e510f210f424a81290a95015e13a8147114202240a381a504ea15c448a804704a6092402b88850362068c34482f31201069613a807309ae05ac02b888482ab014444a41478112123401540b9806a018c17b807c80af0e241c784230aaa01bc206821715820b4c179836e8057014402b88b311b605543d284b9030e124c3ed802b028e235c02384090b3e15941f080b91005055624987db0056051c46b80470a2e144c24388df07c621e42048077961601da0a3c3f5008e0cfc0a387a502aa21e41a5844682ab145c289816b009a01dc2ac847d070a27b446f4147861e10dc284889480af011c28b851502560a6c13a8057117e244424983f50fca087c1ea802b110a0ffc20d89150346050c06187b0828705ac026899280af145c28980550256050c0a3821f07ea2d2417b8056828f05b40bb80c30f31050e14d80470a2e0e4c12a83890256050c2ad848707ea12642ae892b095a013c49341438b7611f414d8517072609541c4812b090e247c1fa821f0932222c4958b431096146c48340898a2e14440b081a500a2233c13a829680a3014404481b9028e055447681ff11f20c2c023849307ea05dc0b687a9113221f401a8b55007e050c47e81dd104d0c2e0a3805111e2055414bc48d11d907fe0bb87a915d622620aac05102c20fbc19f83ef028e06e4044805102c2011c28b82530a2a092409588f103fe23d4203843d06160f54209841711fa21f40aa87df0362068c0b587a901621714403415582520f7c14b851302aa166c57c854b0a42125425b84bf11d223e4280876e8617144432241ff8a2e10442898474828f145c28981ff13da01440b0816f028e08662478910828f01440b0816f03fe022412982410a260acc10c808703360c2c01a81468617122c02b42b38a2e094c124851308ea11ec20e81ae843302240138219056605dc0588798856705b4044421982da1f42100c41d08fd07fe244805102c205bc247891e83bb077415941fd807e1f520dcc05102c2145c28881fd117e0fbc0dc81fd117e014445b85170a2612044f688c683fb01442c841b988b2230a0d2c49d11e105be28b8511093905560158afa811301440b086b480af05dc3da405180a222740288089074e015c27888ae80af1444289853c80a3014402b41498a16139202dc5150a26108410b84de80af022402b82b9008e14541c48513071e240445d890d0806052448484f300b620a401f83bd09ba2c8426f405b857214541c785130712263c440805b005a166c23e8af90a3a14841ac84b309c2241c0ff846902a9052627685848113037c04440518a16014206fc5110a260a4c1d685428113022402b8047018602fe28884d70d61022602b80bf00a2142c45080bf00a2142c04480df0a2e144c1f188a881bf02fc028850b09d20c34044889101be160445440df833e21c43ce809502de11f42dd8540817f022402b82b9008e144c48088bb120e0c6401a889d15d6242424a84eb152600fc0a4882903ba086201fc03f13710226243805712020224028c5110a260142044c50b1141015e1f7805706160d2c05f842b0a26145c23a8907025614541ea85110112119431f40bf80ae144c1a785110a790226289863880af02ec06083ef0c4e092412981b5008e015c3f687c5034a0d0437f405787de189c1248253036a015c023839304820e241c780bf0336188c0038b8901122b4c46381c3123d02fe00f83ef0c4e092412981b5008e145c1c983890a220e3c21983a1088e0ffc0c3808911162b4c0b580de811323043fc816b03461a2202bc0c300ad017612982410111015e02b843706161eb202bc5070f59011e16a804700ba015c0dc82a70ace07f405f8200867f145c28884588403080416f82db116d08063d482d70f4107f602e82d503720a9c02380570ace1e9445982e5017e233a0dcc05700ba011c16a89c30ace058405fc3a90a22144c05f416187260ccc2498330817f141c29e4057817e017402385510f62235c16f856900ae23b2099c56b0f4a0b643d040bf808e017408e82d504a6090405f8567018e0a9c0498132823b2c1c3d482e1119d02fe023805d160e02fc17082d90f42015c3d440bf808e017458387a5119e0b9c02b88b2811302fc0cd405d8372017402380c300be018400b82d50a2e094c28a8249049e04ac0d783bb02c2158c08e88cf100621e441e88d703420fbc04483d5044e23942088201067e237a08ec1b9008e030c1dd856300be018402e80170a2e145409581fd07de04741ea43bb818606e402383fb0abe0924129805d00c206bc02f851308f60474467848911bd04761248253035e144c23d82d5077604744208489109504761248253035e144c23d811d10fa1224445411d8712144c23d8249023a0f6c403848910250f6e289847b07120924127838f03420f6c48a88f50826) (q (ReplayFast.packedGroup 6 0xe40f1823f04ad061e034806f035d00e60a2803904fa0af406d415b881627a40bb892e828b09740918145049e007c0fa85150a2212ac27e889c828b093c00f81f50a22144c253853c8267158408c411d94ee083a089c17b0225045e0bd8aa9022706bc5468275032903ce10a8144809b104c2194025804a0b94026899681e3031c25c833881bf01a456140c9887e106c01040bf807a03cc15b83f706cd003e007815a8177003c254409f801e081a04ec00f0225025600781168117003c0f54081801e06ea02dc00f01e101660078080809f003c02c402f801e203a013c00f0115008e0078b1e8043003c1ea401b801e006a00ec021004e007404a8023016e1e741748898804702ec010c01d012a008c1298249035e008443885110ffa068434a4027803a02540118021005d008e04a8425003a009c01180be805f14443584027812a009c06184870b0d009e0138132804702741d8809d0756007c1278241003a027427e81f509e2047401380951692109428b8253071214441c78187017a02dc0ca80c3009e008c06480df023e027c017805a813f1b24369809f0cb1061e28885130a8504ce28b85130401047600e8095013a2d2421284d7023a04cc1d38187003e093c12084fd03ea13c41c4838f033e032406f419f8a221a720c3c9bd0139009e0c380270565032656c837b01920dd20c3c01d012a2d242128253049214440da80b709ae02ec08e86b082e700dc15840df803e215445581df1039025604a8ab1013902c620b8286813b007444e40959142007606f801c809f158c1644023901a201c16e8802803b0a6400e8023009e0864476404f80461244027405b803e016c14e886680b7062c0c487e8809f123447840238046145c288802f87e6116a011c01f04a609040ca82b50291007614c8023013a007c248801302e6165c45b801f0026145c288851301621ea4173801d030e11dc1db819f11f200bc2cd8a9f08fa16f404a804e803b0b9c00f801d0025013e02788e90a16016a058c0b1003e094c1c982410a220ccc11540b181620aca04ec299013a123424788ec80b723f402d887c8047008c480409d813a23c214ec18d0f990a6e0b281710f310a6628885130a120a4c29f42978086031c39d858a852b003c04684c084f3250c4a482dd128909de06b869a84eb003c1fa880e84ab02b4092422584f229ec13b400f801e190210fc28315c1083e12d847883ff09f421c41fd959605cc0b28a1c83bb29ac2438a66839702cc0da414984a605220e1c2dd05d2253a0dcc4f50025069e0b8816502e624fa0cbc9d302d624ba007c3ab001d052600f8196826704cc2a8414785c22542082c2850871005e13281f6801f003c29a80170209003e0078634802f0f0c1e58430801f003c00b8b4d07860f4422d8299053a024c199401787a20f0c00b834d08b1005e00b81490b4e051a0a4c01f04a60904091834f032e18540e385fe820b0a6c14c81050fde0c62082c00f020a05240a385110c51052600b85a6820b003c082862b0a5a18a2082c62507a20f2c28f846508ea052408288f5092224520a4c29b021a23cc0a488dc834b05cc0b28a2883470e641b6416f84fa2c120b0c0b7134101ce05e8978801f01cc16a8017001e01f20aac189130501ce0aa807305360a6451782db1455055614c829b00e6132416a83c30796142421740738536256403982bb0c7501ce0aa864707960a6c0aa83d1053e01cc1b5839d08ea0f744b2407385320a6c265896105aa0f0c1e5807282ab0a6414d856702aa05840a3c29d053e051a0b0c29b053205844a9895905ae25720b0c29b0532058416f82e5148d058614d829914960b6c52a415585360a6419b87aa829318ac31285db067a0cec53f414787460e5a0a1c4a512d504de1738310826b02f44bb412986960ce2082c3a51515035601881ca8173083c2a64089887e11040da4077877a0f1c22e407389de10ba02bcabb04fe2e22028c189005204dc57783e0808f024c063402d883e16e2015c043003e03545a8401f805a007c474802b018e2784195825304820412016c02b005a0bfc4e1402d8046226400fc491003d00860b68870803f007c0158051061215fc05b82b2803f00ac1fd801f005a00fc03b8491034e00ac2af83ff008e235c4118411082e008446f805710f100b63ce801f0056157c0168423112900b600f802d114a124c44a802b0abe0ffc023841b00e622a402b8870803f0ae41a1802b0abe007c20b80890636270a044c0770056157c00f8517053214541fd8b13082e008c26b8491005a244448a8493026a1f9203bc02b003e157c20b84910f61008e1d58148803f00ac2af83fb003e008c24487b108221ee200fc02d00561244244801f122a241c18289c2803f00ac2af83ff008e144c2088911110a124c3f2801f1662050a039c02b07f6007c0fe857880bb031c04982a680a3270c015402d8056112406382530482066c01580c701262782015c05100ee1554037842304ea00b4039802b06860924127805d16920b4c18e835f06ba21141128107140620b203bc08900a209d4016802b008e122c45f8885004a0f7c03b8afa813b124448840898112014413a891100bb124401540578346050a028c05100ad00b6028802d04ea015e015834302c2123c0b788da805b00b4028802b11ae022424588da805b) (ReplayFast.packedGroup 6 0xc133809308ae2a3429782eb08f60a4c06e82950e361bb433082250e49000e0e2800104ce024c22b8a8d00b900060e2826700960004086800302f6087c0568283030e06740d7841d034a079427b40038002047c02e4001809607141338511024a000c0bd803904fa0002001c125000614dc29780c901560282064c6f5037e1a82055c2990ed9028632f81bf0cad000e02581c500061c0c0df86b680071444001828f0156032202ec28d0df606fc353404b80ba047c29b805d0096028438a87230cc204ec297872481430284025877f0e5e1dac095866e8097071402e80ed009609f40bd80030156032413380d90eda040c0a0815905a219ba076c05d023e02843b687030cde08943b340a18a5e01763a1871d038a0a9c050852b041a1cbc135817b024a087c0568283035e053402e828304b20a2c096859301da0a7c2e784350ee902862a282a7041a1cbc38e82a7050a07140bd8125015a02840d780e3029a04b2106c1c504aa000a041c397041a020a153c74303821c0a14fc0e301da0d443c1429d83e202720e2c1c50dd10a6657685770baa04ec5a28710838b071435d429581ae26d2113c183152d06a612b81a9044d0a46228807e84a72e04113410584a610da025c17b050a099c00180b30156012c54682050206069402d815902090a360e481c10d25010e0218528850f0eb451a41e583ca106213cc26708a60fac1b3427581960e5a013c233004e08c206cc17b04fe03620f0c31d082a0c520a9c181004d04e603c80c481f3119419440f584de054a02ec41d06a203d407c8267152a0502013c27f162d000615e81e10892114c0008139033a009c055805c83ff07c400d4141804e06940cd819902fe008c0a0802082c7058c1b541f583fe07d210cc48f043104ce137813284e7096c24b4261806e0ada09ec17b02b204f405c425f855a0c5a100c4d309b60802129c24d086108362268ad684030834100424f87d2117a126c2c508260dc2124c32d079a0c6a120c39d059d08ae18d831507da2bfa0b7c17d010901661a9805882c7058c1b64071858e01c207bc0f702dd01662698058827b14540ec813c845300dc4f342238446073210dc3bd070107760ee8219890612345344207936e257408389c8840b066c1fa819484030afc01041ff879a141c20b82a308d907d6166850709de105c2578370830f05ec0c341f3806e2a920f8c10f06f107ae5a48a2483c725140b58a1a81f703ec07b801a83bf074411341d988aa113c01041b789b6134c1544147836e04dc0a38a44839b10ac2168020837700641aa8ad681b3075c06c408982b202220d2c453089a0082081c51515b5033610d80cd00d6040a0cfc28109a214a20cbc17f02fa2b5a0c9c03d0b69047608e8b40809f06940274191842a085c1c3401783a2005a0a4c25901ae04561a38114822f112c01040038006045a064c003029102ee00180c8813b000c14a402d800600b203fc0030175016e001809c8087000c02d40278006009a010c0030041006e001801a802b010c0b640038006071400a400380fe000c2f6407f838e0052014c07f0051061e14180d882eb15540ba416f83ae2d1a0b6c1ed12d105260878027047d045e13f817b035e055c2888267022e009c0878472822f099c288827f02f608fc56d8116828b26c40838946828709fc12581d900b904fe22b859503e2066209bc2e3026d02061228080827b09040a44131803e2142097c01f0f2904b612c8466825709cc1024127803e0642089c55f0bdd030600f81268103094c040405983b2109a01dc26708ae111200ac0c1025e04c400a825f099e1124000803b051a036201dc12f0256097c0ca80930c65005600a80c100b2190c01d81c10c190366288849e80b3030430d803b0c2d005602c80c1025a04bc095801504be03640b74015802a186c2ec812f0262144413384cf0892000412b827f050a184c30e8125027614d430c4059818204b412d811300b2190c09781310a22099c01d84cf0892000412b82850c6d044e00a811300761772089c0150bbd036605981948183000c2fe81c90bc1016602c8602805300a40a14095832e05940b88938811309fc11340598b2615cc2e7811b0772148a00ac12d025e0a0c02c4003851a048c00185110c91000e0978131002a098412b8003025a04ac5b785f4802b02241488003825e0054098800304ad022609781310522095c095812d16de17da02cc0ad035d013e4ed816d141d00ee22b8267099d00e60a2827d04ba05ec15e80390076093411f840103e607dc02c804f14160d140ae812301261ada02ec1b5005e06ba01dc113007200ec02e81930585017613e825d0076051454281e506cd00ee089827d028a2a140e6828f04ba2a4415e817b011229e409f803b00b2118c04a805d033e14ec2778507023e02cc01381af030e01ac1b8878504520ca433980d90cc501760bd808914f204fc089814504fa0af412e8a9100ba024c05e80c1004e061c197831680bb05ec0448a790226017408980b304fa05ec0a2828f0226048c0d7837f00c201bc06087630d8a140c13c40898226024c01c8113032607e41f8827d08b202cc0444113828a0a3c13e8a8502f609740ca813d0226027c054837e822709740bd827d033a06ec05581128377174c03381fe833f0ecc57f81fe807305ec0a2825d04fa)))) (q (q (ReplayFast.packedGroup 6 0xe1c18f802d03450486525895d024229520c6cb491279062e33380e90e51051e0a382328303239c04788fe82ff0a240ef417d92c604ac52d417583ce14120b7c3ad015904be14d812e82c708e45bb40f381e60ce2032c06514c9054e04b8654828b10542ce41418002086a02ac52500a904e64e28a2f06b628fa08ac25b0229048e33881390246199209cc1c90ca504de02c81168263000429f40a585ca0292096c2e3014904ae16f80a4824b0b74052412185b6029208fc2d90149042616b80a4811f0ba4052402380462962007c08f001d041e55f811e81f70e740a940db882e060206bc3ed0a8d03061ce81b4815f09fc0d4408b830e022a04dc6e7038e1d22041c5310a66083201ac1c9038e070433a403381ae0422011c9cf06b629ba00cc413137d005e1b283690135002600981711289000600083ad0011003e52084891469002600083ab000214b4004800f08ae050409c859506ae0fdc23d8aeb0a8e04c2007c10700020e9400480bd0246017413385110032005c007823100460d9c0cd822902fa05fc09580030069008e02e80010246002400c8017001e08c41d2812104ce144422684530a3204ac13082fd004611bc0fb81d5034a00cc01ac0a5086e08ea019c24d1499008e05e8195026e01e40114017801202f4000812300ba099c03d8035006e066405785ad026d003e004801901ee00041d280b7017a048c02e8511002e092c122817d02fe065c01180fb00060d4c0318061056210dc1b8822109b606dc11981a5001e0ff200bc23f04ce066c0ca82050a3211bc00b812d018208441b7837100c6049200cc001074a02f411f82670a2200cc06d80cb0032020a083c0010a5a0484091805d028a041c0e486bc828b000409181210a5a04fc3a78749014e199209fc1c90d7204fc2eb8557041e1b0209fc3e50d81041e3a886690eae06743a340bf828a2712020c235007100260ba8009007209e402e8041082a10c2020c00902ea0c5402e8162802b02945288a6105ae296a006c52d000100260ba8009001a0312004c00900820036133816e80130004090801504ce002400682b713c202fc2298198801b0004090852d08ae04e40498b4b027e11ec0068107090628f2020c267000210a400a852d032a05ec23d8a33091228f200ac05d0002005429c82330b2a099c1b380010a7208c40e8804082eb0eac000401584ce00540b7c093017d005628c8015033100e601c831d0149058e0528437007104de0528437075608ea098c08f02620a1a047c491090e28da007c23f04ce144428c819902c6023c1fc89690946003a092c38d06aa05bc00d411f95d203840d740fd81fa25bc0c5897a81fb06240c689fc81e70a5c0cc40ad863602b405240cf862e04dc052c0cf014a1cf2067c12300021d8a052c0a5019e072435940cf83ca14b43af40a5838e033c36c80a504b603cc24d872a81e703cc052825b04e20b0458d40f383821bf4067c25b151e071c36d81c10dfe04e43ad40a583ca0484335409781d603a434f405d8a6a0002025c21500d61684052804b04260d8410a806b029a0f5c2118421015a07b407180fd019e0dac1cc866d0eca1cb413d8aed0aea163c04b8203048e073c38c822d00ba1cfa052c213042a01ac07989ef014a05d41c4838b07320e7c17e8aad1556047c0928001077a09f412e822d057a095c54383c50479047e149822e814b0854035804b019e03f408f81210401012e109821504d20e7403580a50096033c07e426984260e7410a806b036a168212cc48714c5084e10a810103f7048410940a380d2028a056c4b1015a07ec4ac4227835e089c0d9413189122902097c13102d604ba12ac12304a700043be425184fe094a123c7610eca12ec396411788a2045a11dca2b14660b8c51c421f84da087a11ac43103c210da0e1c45503850866221833483f70b744b041c385562c9a0b3c01302ce128449d40ad85d202b20a3c1fb03a208c2021c281008504de10c8147026e070a020c9e103f60fcc020421f84de193a10cc14704320b9416b895a8433255416f8a48832f09440cb4213823e0836000875503921b12100c0010a8507b6090811f0e7e07960e486ac820f271c4d981071295030e55b80c283bb086c4d241c584320774244849114e106ee4ee816b126902be11d82f480bb09bc074849b15da08d41d740098012001c02e80ae82a713640a941b589aa091a0cec0eb01f1020604081b4830f145428b802083030fbc2184163847215ba01cc03902c6297c1728a4e82c70ba42714159838e1baa0aac0a10651054e07d836e8283115c35741398126115c1338a8c811f092c0f2405d811e0172096c213040104ae08781ba822304440c6854e82230554508410d836a056404041038aaa168420b831a81db04440a940a9869604e2042c18101520c84046808481b3027402240c9877a0efc14840c394ea11d2056c2df14b102ae05e80f081431d14232874e80cb27241ad8a5480bb05ec13186d080970b340b1403b84d2095a01cc50d12b9000e03d8079003500060e282670002024c22b8595151a000c2978357007207b401d80c305d611ec521848f146d00ee00181c504ce000401d82450b2a115c1ab803903da047c049817d151a14bc175847b0a6e28f41c1834b0d5e0314182857d015e0cb403283008073000c08f81c50002) (q (ReplayFast.packedGroup 6 0xf401480b7036602c420b827f010100f61f483b48053016c0d7401980320dc2009c00700260aac02680570052017c010831f007a0bb40e382ab055a018457483cd010a0122030c03d02d1017e0038423002600f402680570052071c01b4013800e013402b80290026108c02f40438106010c1184013800e013409480570052071c08b81d900c2004c03182fb03a20384062406383ce0c841c681c70072053c0fe82930a7e0194118401383ce0c841c681c715d215540e8803900c6004c032c07b01f5018e12082550a7d01860f3831f0252071c0d2814f00be15540c884cd0351017e0d2804e80af105417781e702520c7c0e68b78809b06940038029009a02f40e3803901aa0aac193808d00922ba401b404d84aa001c17c82ef082a0a940498029038e01340108a75088210fc218805f00de0f3402b81ca80bf0a940cc404d85f20bbc15281c7085a0fac1f4833101ce01340dc8053891e065a028c01b01f603dc29f80c901b901361908ae900de15540c88091003603ec07b81d70a7e082406e404983ca0f5c163818703fd011601081d90a9100a60148007009a0bb401e802b098500fe0e4874c8053001c0268045038e01241de82c5007e00a4224849300ea079c1c68321034a00e4543800308de07ec0e980d1024e08440804029838e00a2024c007038e0124026802107ea00a609481a5005101360e3841505de0fbc0108049863e29d42498332808b001c0e381a50092024c02281c304920bc435780bb001d012606380ab0071011600381c7012603cc0e181d90176108c0ce81b2807b018c105403782ce069c24881ba8063043c06c4029817a00e2011c315024100761e083d8802f074457440158ef603ac09140138836030a003c1a50282004c0248007002e004c01b8b3f003a005200bc007002600dc03e800700c2118c05b81fb002e00a4041847b004605e413f82268047001c030805f016e09440188007002e216c00e80228063095400b80310cce072432a403184aa005c018803d0392062a01ec255002e0ca40e4875280631a9404b825b026500a6003806100be02f405b825503f6005c42d801d0282042c014847b0a7e0944000823101e204e44e281fd02a500a600b810b000e018402f825510b600740a08527005208cc0ef82308053065451940238282008c2488064803b004c06b8006802f004c0038037028205cc05e8b8b167e0ef459e8b3903de068a00ac1410389001e0098141000e031401e825500920c9c4e18193171626541de80ad03022b045a482cb16b601b400e8363017e0054041823302fe08c200ac141000e004c062803d132a2e2c15a8a930389001e05980130282001c4ae8017015a12f400a8411028210dc0188083066a0c7c23a4017800e05044ae8a07002b12244b24007800e023c00a8069140e2b1c2448a6c800f005450380130282298c2418a6107e6001c4f98206800f050453088e9016601a4022801301be005c00340158282005409580ad126228ca00ac14114aa00540be80ad086e00a4018c08314e500a62448a5c802b05042478a54802700540098141006202dc152816e802b050401c801302c2050401c8013016e268c096899c802700c40a08013023e018c3ae801500a2004c0d0803100a6053403b804f00e60ffc0a88583159a00a405e804c805300a446c8a4e80e70504009803103de047a009c031054a00c40528ae300a2005400989f1148e059419e840f12da04d2009c141006202945718051002a04240098165005201ca052c051082a10442448a5d0212294a028c0a500a210da052c1410062047c0f7814114be106c12c40518282142451940318062050401c8145024100c60a08039086e066c0a08039134e048200ac141002a07ac00a8031025a01445a48a2880a3005401880a5054a0632014c3e7031200a2018c0151692288200ac141023e048407e8a21088e105c50489f10866269412a8031049e0ce400a811101961b5c0e4805081fb07740a08121023e04245118447082e282421989a504aa00c4127833901fa06f20eec1410242047c5258a25088e105c50480130866269412a8031098e093c19c81bd8cf6072436b416f933a267c08489a0819725f44bb810912f101de03b8a0e800f001c0b780cb00ba0772065c007086e05ba03bc12d13e101364bb812d1301001e0038141034a01340248038809b01dc0f74007836e06941f4804d086e14241528323158e269c00380bf01960dba0b7c141034a047c0f9816e809312f4157817305620ef402480ac824304840de8953021225620dec12102560294523405583ca0e341c3844300aa0db20cbc19702e205944a0412583ca12d201ac0350cee06f4343411f823e292c5238125149d047e0f68a55023e297a0f6c109025a2962009c013021227e2016c02d04a5068e0d182528387070c12941e79546094a0f2c39904a507461bb8252839f0e6c12941c78692094a0dbc3a504a505061d6825280ef050403b41b58466003a0d8c2530736090411b8042805f02f420e802f04320082054c1b301262aa4054827f0b4106be20880c28353116c1f483f10a1d06961d58252814706c405181ae82df094c1d5816f04a5067605b832c8337141c28480be8333142404a4197926e05ac4ef413786e604da0caca39024a28ba0c0c1810f5500b619a8b3d0672) (ReplayFast.packedGroup 5 0x9540fd800f058e027c111800508621a8c0288555002208c406984c502c6087c08a401184aa10c411883d2801f05043578007025202f401c81ad00160784011825514ae2ba45ad806d0336001456e8289047a028c01a400b8282001c09480bd0072008c04886af04aa03740a5800b001e295c036819b046602fa007c007058e03dc04e400b81ba05040118255045e155404a8a3b145609dc1ef89af125a00944d64005801200741e483c10026002c008802b055a031c214800f02be011c002400f815a00240ea8263079e0f241e0801502ba003c0458067035602a200ac23102da16ac09e8391084d004606780170081002e0098009003a14540ad8233046208540ea82170032002c0ab8031002214fc00f80af03d2016457481a5015900460ab8515079e0f24251807f026e09940ed8ae901da097c00d400b8032002400e815b0a2a0f3c1e4843b02be0054008853f030a01fc132800b017100660048515003210ec00a853f0946165200cc0e500160a3a00ac1cf033d004e0d2801300120f0402082ad003a0cb411882330a2a0f3c1e48015087606c429f845700fd00561198263015a08c40bd802704fe03b41ca8049020d004e00483c10082007406380368013001c00a81a50026071c01182ad015a0fb400481cd0a2e0c7c01e80190a1200a200cc1e5003207c40fa806b010a006a014c03d002a06940098007038e008c05683ed001210ac01480c7039a145c0fd8255007e02fc02e84fb02020a8c035821d019a07e40c18031007500fe05684ef031e13ec06e8b5b04862664081403d802a06940098007038e008c05683ed001210ac01480c7033100a604980448013069401e8007002a004c0e3802304aa002409880c68013005412a81a50026001c0e380ad00460ab41f683b3005204bc004803d16de06e402983250a7e14640db826504ea051a01ec015034a004c00381c7015a008c1f68255039e020c115843100120f1c0214029846611c404a401f839e0c0a007c0cf0226056a004c015038e002400a8013038e06941154009803e00a4004800e805312240f1400981b61224004401f929a05dc0b8816b148227ac06d8a1e802b005412a81c9037e1be200ac0290282001c00f800f016e004c014803d04aa001c00f81b3055600bc18381fb02822d5402583710462017400a803f1396121c4e6403f891212444e8402f836609fc086401f807e00f4042800304fe007c18382ab028200a4017804e807f00f4042800300f20954014837d007e08c40fe80c7003e0004541403f84aa017401f401f803e10a415e80c6809b029c3a7403d800e004c0a08029034a0c4a014c14101ae))) (q (ReplayFast.packedGroup 4 0x2a0407180990e4e1be409b814309b60222005c00304aa1d12004c00304aa1d24006800304aa001c026800304aa07ec33240078006095402e874a8007000c12d81fb0015000e00181c90d7d000e00780030b261412001c007001e00340028519000603240d285730026002402c8aed0e69002600486c0800f000412a809a800707ec091825500061dec000809a8007000c041800d08c21c7c019873300b2002435f40038022001c12d80dd04de05040e080f5023a1c8438787350292021407b8175010e000c07f4011800e074400287710ee61144009400f83f6048a002c1a5001e0954002800d0e9900160078007000a09543a781fb02460aac0a080110e9202843a2832914fe089407180e901321be4393874d0a22017400a8335005a015427b8105036900560f28007017a0c9c14e815700e100460fd8123001e09543a780eb02a9003e12d8007000a0aac0fd800f0022003409186030b2615cc3bd826f0382046438680e301de03040928020802307ec0918007000a0aac0fd800f0022004c3c0800102b1004e12d86030b26173c2b981e5038209cc24d80b502362d04231835301321c140178730802309540a081c101361c2c04980f2801f096c005c2a1024500160a08a75000e04a405e81e1001600e401180910166021c198832101ce) (q (ReplayFast.packedGroup 1 0x9543a04003827e00343b48001800609543a6800304aa07ec332800104aa0034001874e8003001c004805d000a1144000800304aa04ec00580f9044a) (ReplayFast.packedGroup 0 0x30002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20864 : (runProg 6 (evenMask 217) (s20864,get4 s20864 0) p20864).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h12 h14 h24 h28 h44 h46 h56 h64 h72 h76 h80 h84 h88 h103 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u48 := (R u46 (R u45 (R u14 Z2333 14) 45) 46)
  have u42 := (R u46 (R u45 (R u14 Z2336 14) 45) 46)
  have u38 := (R u46 (R u45 (R u14 Z2338 14) 45) 46)
  have u62 := (R u46 (R u45 (R u14 Z2339 14) 45) 46)
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have good : Claims4 f s20864 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z6134,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1380,Z7536,Z1380,Z1380⟩,(R u49 Z2577 49),(R Z4334 u38 38)⟩,⟨⟨(R u65 Z221 65),(R Z6424 u44 44),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u93 Z1592 93),(R u56 Z2843 56),(R (R Z5322 u48 48) u84 84)⟩,⟨⟨(R Z561 u76 76),(R Z6632 u44 44),(R Z561 u76 76),(R Z561 u76 76)⟩,Z1856,Z3092,(R Z5546 u48 48)⟩,⟨⟨(R u93 Z1082 93),(R Z7016 u44 44),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R Z2293 u76 76),Z3498,(R (R (R Z5852 u42 42) u62 62) u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6198,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1407,(R Z7590 u44 44),Z1407,Z1407⟩,(R u113 Z2616 113),(R Z4557 u103 103)⟩,⟨⟨(R Z321 u8 8),(R Z6512 u28 28),(R Z321 u8 8),(R Z321 u8 8)⟩,Z1712,Z2976,(R (R Z5358 u48 48) u84 84)⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z6678,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,(R u109 Z1906 109),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R Z5637 u42 42) u106 106)⟩,⟨⟨(R u24 Z1154 24),(R Z7145 u44 44),(R u24 Z1154 24),(R u24 Z1154 24)⟩,(R u109 Z2424 109),Z3639,Z5992⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6264,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1488 93),(R Z7719 u28 28),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2714 113),(R (R (R Z4656 u42 42) u48 48) u106 106)⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z6550,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,Z1789,Z3015,(R (R (R Z5402 u42 42) u84 84) u106 106)⟩,⟨⟨Z928,Z6813,Z928,Z928⟩,Z1996,(R u128 Z3313 128),(R (R (R Z5718 u38 38) u42 42) u106 106)⟩,⟨⟨(R u56 (R u24 Z1210 24) 56),(R Z7313 u44 44),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,(R u113 Z2508 113),Z3848,Z6024⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6374 u44 44),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1530 93),(R Z7798 u44 44),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R Z2786 u120 120),(R Z5242 u48 48)⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z6592,(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,Z1828,Z3048,(R Z5475 u38 38)⟩,⟨⟨(R Z986 u84 84),(R Z6863 u44 44),(R Z986 u84 84),(R Z986 u84 84)⟩,Z2225,Z3359,(R Z5780 u48 48)⟩,⟨⟨Z1335,(R Z7512 u28 28),Z1335,Z1335⟩,(R u49 Z2529 49),(R Z4254 u84 84),(R Z6074 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6142 u44 44),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1385 u28 28),Z7542,(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u49 Z2588 49),Z4382⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z6434,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,Z1606,(R u56 (R u24 Z2850 24) 56),(R Z5330 u84 84)⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R Z6644 u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,Z1860,(R u128 Z3096 128),(R (R Z5561 u48 48) u103 103)⟩,⟨⟨(R u24 Z1107 24),(R Z7084 u28 28),(R u24 Z1107 24),(R u24 Z1107 24)⟩,(R u109 Z2320 109),Z3506,Z5958⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6208 u44 44),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1443,(R Z7612 u44 44),Z1443,Z1443⟩,Z2652,(R Z4584 u62 62)⟩,⟨⟨(R u72 Z329 72),(R Z6520 u28 28),(R u72 Z329 72),(R u72 Z329 72)⟩,(R (R Z1737 u38 38) u42 42),Z2990,(R (R Z5374 u84 84) u103 103)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6694,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1962,Z3263,Z5657⟩,⟨⟨Z1187,Z7206,Z1187,Z1187⟩,(R u80 Z2479 80),Z3645,Z6000⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6278,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1492 93),Z7735,(R u93 Z1492 93),(R u93 Z1492 93)⟩,Z2734,(R (R Z4702 u48 48) u62 62)⟩,⟨⟨(R u65 Z434 65),Z6558,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1811,Z3028,Z5418⟩,⟨⟨(R Z933 u84 84),(R Z6833 u28 28),(R Z933 u84 84),(R Z933 u84 84)⟩,Z2067,Z3317,(R (R Z5732 u42 42) u106 106)⟩,⟨⟨(R u56 (R u24 Z1219 24) 56),(R Z7370 u44 44),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,(R u113 Z2512 113),Z3866,Z6036⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6386,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1552 u78 78),Z7804,(R Z1552 u78 78),(R Z1552 u78 78)⟩,(R u56 Z2797 56),Z5265⟩,⟨⟨(R u12 Z518 12),(R Z6604 u44 44),(R u12 Z518 12),(R u12 Z518 12)⟩,Z1837,Z3052,(R (R (R Z5489 u42 42) u48 48) u106 106)⟩,⟨⟨Z993,Z6918,Z993,Z993⟩,Z2233,Z3384,(R (R (R (R Z5800 u38 38) u42 42) u62 62) u106 106)⟩,⟨⟨Z1346,(R Z7516 u28 28),Z1346,Z1346⟩,(R u113 Z2549 113),(R Z4258 u84 84),Z6084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6154,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1392,(R Z7547 u44 44),Z1392,Z1392⟩,(R u113 Z2602 113),(R (R Z4396 u42 42) u106 106)⟩,⟨⟨(R u72 Z286 72),(R Z6496 u28 28),(R u72 Z286 72),(R u72 Z286 72)⟩,(R u128 (R u80 Z1648 80) 128),(R u56 (R u24 Z2859 24) 56),(R Z5334 u84 84)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6656,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1864,(R u109 (R u93 Z3141 93) 109),(R Z5578 u48 48)⟩,⟨⟨Z1128,(R Z7088 u44 44),Z1128,Z1128⟩,(R u109 Z2324 109),Z3613,Z5968⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6218,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1464 u76 76) u84 84),(R Z7699 u28 28),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,(R (R Z2676 u84 84) u120 120),(R (R Z4604 u38 38) u48 48)⟩,⟨⟨(R u72 Z380 72),Z6534,(R u72 Z380 72),(R u72 Z380 72)⟩,(R Z1760 u106 106),(R Z2996 u106 106),(R (R Z5380 u62 62) u84 84)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6798,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R Z1971 u110 110),(R u128 Z3296 128),(R (R (R Z5680 u42 42) u103 103) u106 106)⟩,⟨⟨(R Z1196 u88 88),(R (R Z7241 u28 28) u44 44),(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u49 Z2493 49),Z3756,Z6008⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6352,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1496 93),(R Z7749 u44 44),(R u93 Z1496 93),(R u93 Z1496 93)⟩,Z2777,(R Z5198 u84 84)⟩,⟨⟨Z455,(R Z6574 u44 44),Z455,Z455⟩,Z1815,Z3038,(R Z5434 u38 38)⟩,⟨⟨Z959,Z6840,Z959,Z959⟩,(R (R Z2077 u103 103) u120 120),Z3325,Z5740⟩,⟨⟨(R u93 Z1281 93),Z7384,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u113 Z2516 113),Z3881,Z6052⟩⟩,⟨⟨⟨Z139,(R Z6408 u28 28),Z139,Z139⟩,⟨(R u29 Z1557 29),Z7833,(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2828,(R (R (R Z5293 u42 42) u48 48) u106 106)⟩,⟨⟨Z525,Z6612,Z525,Z525⟩,Z1848,(R u128 Z3084 128),(R Z5524 u103 103)⟩,⟨⟨(R u24 Z1001 24),Z6951,(R u24 Z1001 24),(R u24 Z1001 24)⟩,Z2239,Z3452,(R (R (R (R Z5821 u42 42) u62 62) u103 103) u106 106)⟩,⟨⟨Z1353,(R Z7524 u44 44),Z1353,Z1353⟩,(R u113 Z2553 113),(R (R Z4280 u38 38) u84 84),Z6094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6182,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1396,Z7555,Z1396,Z1396⟩,(R u113 Z2612 113),Z4542⟩,⟨⟨Z300,(R Z6504 u28 28),Z300,Z300⟩,(R u113 (R u65 Z1695 65) 113),(R u113 Z2933 113),(R (R Z5343 u38 38) u84 84)⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),Z6666,(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,Z1868,(R u128 Z3195 128),(R Z5612 u48 48)⟩,⟨⟨(R Z1144 u88 88),Z7092,(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u109 Z2409 109),Z3619,Z5980⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6254,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1484 93),(R (R Z7712 u28 28) u44 44),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R (R Z2680 u84 84) u120 120),(R Z4620 u38 38)⟩,⟨⟨(R u72 Z386 72),(R Z6542 u44 44),(R u72 Z386 72),(R u72 Z386 72)⟩,Z1765,Z3005,(R (R (R (R Z5390 u42 42) u84 84) u103 103) u106 106)⟩,⟨⟨Z907,(R Z6807 u28 28),Z907,Z907⟩,(R Z1976 u110 110),(R u128 Z3306 128),(R Z5701 u48 48)⟩,⟨⟨Z1200,Z7307,Z1200,Z1200⟩,(R u49 Z2503 49),Z3774,Z6016⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6366,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1501 29),(R Z7776 u44 44),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R Z2781 u120 120),Z5209⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z6582,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,Z1821,Z3044,(R Z5464 u38 38)⟩,⟨⟨Z980,(R Z6849 u44 44),Z980,Z980⟩,Z2189,Z3351,(R (R Z5753 u38 38) u103 103)⟩,⟨⟨(R u93 Z1293 93),Z7493,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u49 Z2524 49),Z4210,Z6066⟩⟩,⟨⟨⟨(R u72 Z174 72),Z6416,(R u72 Z174 72),(R u72 Z174 72)⟩,(R u29 Z1568 29),(R (R Z2836 u103 103) u120 120),(R Z5317 u84 84)⟩,⟨⟨Z556,Z6620,Z556,Z556⟩,Z1852,Z3088,(R (R Z5535 u42 42) u106 106)⟩,⟨⟨(R Z1013 u28 28),(R Z7002 u44 44),(R Z1013 u28 28),(R Z1013 u28 28)⟩,(R Z2289 u106 106),Z3488,(R (R Z5840 u42 42) u106 106)⟩,⟨⟨Z1357,(R Z7532 u44 44),Z1357,Z1357⟩,(R u113 Z2557 113),Z4314,Z6120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z6136,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1381 u28 28),(R Z7539 u44 44),(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u49 Z2578 49),(R Z4336 u38 38)⟩,⟨⟨(R u65 Z239 65),Z6426,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u93 Z1593 93),(R u56 (R u24 Z2844 24) 56),(R (R Z5325 u62 62) u84 84)⟩,⟨⟨(R Z562 u76 76),(R Z6634 u44 44),(R Z562 u76 76),(R Z562 u76 76)⟩,Z1857,Z3093,(R (R Z5554 u38 38) u48 48)⟩,⟨⟨(R u93 Z1083 93),(R Z7017 u44 44),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R (R Z2294 u76 76) u106 106),Z3500,(R Z5856 u48 48)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6200,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1408,(R Z7598 u44 44),Z1408,Z1408⟩,(R u113 Z2617 113),(R Z4559 u103 103)⟩,⟨⟨(R Z322 u8 8),(R Z6514 u28 28),(R Z322 u8 8),(R Z322 u8 8)⟩,(R (R Z1734 u38 38) u42 42),Z2979,(R (R (R Z5366 u42 42) u84 84) u106 106)⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z6682,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,(R Z1920 u103 103),(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z5644 u48 48)⟩,⟨⟨(R u24 Z1155 24),(R Z7152 u44 44),(R u24 Z1155 24),(R u24 Z1155 24)⟩,(R u80 Z2470 80),Z3641,Z5994⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6270,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1489 93),(R Z7723 u28 28),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2719 113),(R (R (R Z4666 u42 42) u62 62) u106 106)⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z6552,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,Z1791,Z3018,(R (R Z5409 u48 48) u84 84)⟩,⟨⟨(R Z930 u84 84),(R Z6830 u28 28),(R Z930 u84 84),(R Z930 u84 84)⟩,Z2030,(R u128 (R Z3314 u120 120) 128),(R (R Z5720 u38 38) u48 48)⟩,⟨⟨(R u24 Z1212 24),Z7314,(R u24 Z1212 24),(R u24 Z1212 24)⟩,(R u113 Z2509 113),Z3854,Z6030⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6378,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1531 93),(R Z7799 u44 44),(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2787,(R Z5253 u48 48)⟩,⟨⟨Z512,Z6594,Z512,Z512⟩,Z1830,Z3049,(R (R Z5476 u38 38) u48 48)⟩,⟨⟨Z988,(R Z6864 u44 44),Z988,Z988⟩,Z2229,Z3373,(R (R Z5781 u48 48) u62 62)⟩,⟨⟨Z1341,(R Z7513 u28 28),Z1341,Z1341⟩,(R u49 Z2530 49),(R Z4255 u84 84),Z6078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6146,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1388,Z7543,Z1388,Z1388⟩,(R u49 Z2589 49),Z4383⟩,⟨⟨(R u72 Z276 72),Z6436,(R u72 Z276 72),(R u72 Z276 72)⟩,(R (R (R Z1629 u16 16) u28 28) u64 64),(R u56 Z2852 56),(R (R Z5331 u38 38) u84 84)⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R Z6646 u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,Z1861,(R u128 Z3097 128),(R (R Z5566 u42 42) u106 106)⟩,⟨⟨(R u24 Z1108 24),Z7085,(R u24 Z1108 24),(R u24 Z1108 24)⟩,(R u109 Z2321 109),Z3514,Z5960⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6210,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1446,(R (R Z7690 u28 28) u44 44),Z1446,Z1446⟩,Z2662,Z4588⟩,⟨⟨(R u72 Z332 72),(R Z6524 u28 28),(R u72 Z332 72),(R u72 Z332 72)⟩,Z1750,(R Z2993 u106 106),(R Z5376 u84 84)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6696,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1963,(R u128 Z3291 128),(R (R Z5665 u42 42) u106 106)⟩,⟨⟨Z1192,Z7207,Z1192,Z1192⟩,(R u128 (R u80 Z2480 80) 128),Z3649,(R Z6002 u44 44)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z6280,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1493 93),(R Z7741 u44 44),(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2768,(R Z4708 u48 48)⟩,⟨⟨(R u65 Z441 65),Z6562,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1812 u103 103),Z3029,(R Z5422 u38 38)⟩,⟨⟨Z934,(R Z6834 u28 28),Z934,Z934⟩,(R u72 Z2069 72),Z3318,(R (R Z5735 u42 42) u106 106)⟩,⟨⟨(R u24 (R Z1222 u8 8) 24),Z7371,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,(R u113 Z2513 113),Z3868,Z6046⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6390,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1554 29),Z7808,(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2801,(R (R Z5270 u42 42) u106 106)⟩,⟨⟨(R u12 Z519 12),Z6606,(R u12 Z519 12),(R u12 Z519 12)⟩,Z1845,Z3054,(R (R Z5493 u42 42) u106 106)⟩,⟨⟨(R u24 Z995 24),Z6946,(R u24 Z995 24),(R u24 Z995 24)⟩,Z2236,Z3385,(R (R Z5808 u38 38) u48 48)⟩,⟨⟨Z1347,(R Z7518 u28 28),Z1347,Z1347⟩,(R u113 Z2550 113),(R Z4265 u84 84),Z6086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6156,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1393,(R Z7550 u44 44),Z1393,Z1393⟩,(R u113 Z2603 113),Z4470⟩,⟨⟨(R u72 Z289 72),(R Z6498 u28 28),(R u72 Z289 72),(R u72 Z289 72)⟩,(R u128 (R u80 Z1651 80) 128),Z2893,(R (R Z5335 u48 48) u84 84)⟩,⟨⟨(R u46 (R u14 Z689 14) 46),Z6658,(R u46 (R u14 Z689 14) 46),(R u46 (R u14 Z689 14) 46)⟩,Z1865,(R u109 (R u93 Z3147 93) 109),(R Z5580 u48 48)⟩,⟨⟨Z1140,Z7089,Z1140,Z1140⟩,(R u109 Z2325 109),Z3614,Z5974⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6238,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1465 u76 76) u84 84),(R (R Z7705 u28 28) u44 44),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,(R (R Z2677 u84 84) u120 120),(R (R Z4614 u38 38) u62 62)⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z6536,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,Z1761,(R Z2998 u106 106),(R Z5381 u84 84)⟩,⟨⟨Z883,(R Z6799 u44 44),Z883,Z883⟩,(R Z1972 u110 110),(R u128 Z3297 128),(R (R (R Z5691 u42 42) u62 62) u106 106)⟩,⟨⟨(R Z1197 u88 88),(R Z7243 u28 28),(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u49 Z2494 49),Z3763,Z6010⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z6358 u28 28),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1497 93),(R Z7750 u44 44),(R u93 Z1497 93),(R u93 Z1497 93)⟩,Z2778,(R (R (R Z5201 u42 42) u84 84) u106 106)⟩,⟨⟨Z459,(R Z6576 u44 44),Z459,Z459⟩,(R Z1817 u103 103),Z3041,(R Z5435 u103 103)⟩,⟨⟨Z960,(R Z6841 u44 44),Z960,Z960⟩,(R u109 Z2121 109),Z3326,Z5742⟩,⟨⟨(R u93 Z1286 93),(R Z7490 u28 28),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u113 Z2517 113),Z3883,(R Z6058 u28 28)⟩⟩,⟨⟨⟨Z141,Z6410,Z141,Z141⟩,(R u29 Z1565 29),Z2831,(R Z5298 u48 48)⟩,⟨⟨Z531,Z6614,Z531,Z531⟩,Z1849,(R u128 Z3085 128),Z5526⟩,⟨⟨(R u24 Z1002 24),(R Z6952 u44 44),(R u24 Z1002 24),(R u24 Z1002 24)⟩,Z2240,Z3460,(R (R (R Z5822 u42 42) u103 103) u106 106)⟩,⟨⟨Z1354,Z7525,Z1354,Z1354⟩,(R u113 Z2554 113),(R (R Z4284 u84 84) u103 103),Z6106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z6190 u28 28),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1400,(R Z7580 u28 28),Z1400,Z1400⟩,(R u113 Z2613 113),(R Z4546 u62 62)⟩,⟨⟨Z314,(R (R Z6506 u28 28) u44 44),Z314,Z314⟩,(R u113 (R u65 Z1701 65) 113),Z2942,(R (R (R Z5345 u42 42) u84 84) u106 106)⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z6668,(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,Z1869,(R u128 Z3199 128),(R (R Z5627 u48 48) u103 103)⟩,⟨⟨(R Z1145 u88 88),Z7093,(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u109 Z2411 109),Z3632,(R Z5986 u28 28)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6258,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1485 93),(R (R Z7713 u28 28) u44 44),(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2681,(R (R (R Z4624 u42 42) u103 103) u106 106)⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R Z6544 u44 44),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,Z1770,Z3006,(R (R (R (R Z5398 u42 42) u48 48) u84 84) u106 106)⟩,⟨⟨Z908,Z6810,Z908,Z908⟩,Z1983,(R u128 Z3309 128),(R Z5709 u103 103)⟩,⟨⟨(R u24 Z1202 24),Z7310,(R u24 Z1202 24),(R u24 Z1202 24)⟩,(R u49 Z2505 49),Z3793,Z6018⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6368,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z7777 u44 44),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,(R Z2782 u120 120),(R Z5213 u38 38)⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z6584,(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,Z1822,Z3045,(R Z5465 u103 103)⟩,⟨⟨(R Z983 u84 84),Z6850,(R Z983 u84 84),(R Z983 u84 84)⟩,Z2209,Z3352,(R (R Z5766 u62 62) u103 103)⟩,⟨⟨(R u93 Z1299 93),(R Z7494 u44 44),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u49 Z2525 49),Z4216,Z6068⟩⟩,⟨⟨⟨(R u72 Z180 72),Z6418,(R u72 Z180 72),(R u72 Z180 72)⟩,(R u29 Z1569 29),(R (R Z2837 u103 103) u120 120),(R (R Z5318 u38 38) u84 84)⟩,⟨⟨Z558,Z6622,Z558,Z558⟩,Z1853,(R u128 Z3089 128),(R Z5537 u48 48)⟩,⟨⟨(R u93 Z1070 93),Z7004,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R (R Z2290 u76 76) u106 106),Z3489,(R (R (R Z5841 u42 42) u62 62) u106 106)⟩,⟨⟨Z1358,Z7533,Z1358,Z1358⟩,(R u113 Z2558 113),Z4316,(R Z6126 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z6138,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1383 u28 28),Z7540,(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u49 Z2579 49),Z4348⟩,⟨⟨Z244,Z6428,Z244,Z244⟩,(R u93 Z1594 93),(R u56 Z2846 56),(R Z5328 u84 84)⟩,⟨⟨(R Z563 u76 76),(R Z6638 u44 44),(R Z563 u76 76),(R Z563 u76 76)⟩,Z1858,Z3094,(R (R (R Z5559 u42 42) u103 103) u106 106)⟩,⟨⟨Z1091,Z7054,Z1091,Z1091⟩,(R u109 Z2318 109),Z3501,(R (R Z5868 u48 48) u62 62)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6202,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1409,(R Z7605 u44 44),Z1409,Z1409⟩,Z2628,(R Z4560 u103 103)⟩,⟨⟨(R Z323 u8 8),(R Z6516 u28 28),(R Z323 u8 8),(R Z323 u8 8)⟩,(R Z1735 u38 38),Z2985,(R Z5367 u84 84)⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z6690,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,Z1956,(R u128 Z3242 128),(R Z5646 u48 48)⟩,⟨⟨(R u24 Z1158 24),Z7202,(R u24 Z1158 24),(R u24 Z1158 24)⟩,(R u128 (R u80 Z2471 80) 128),Z3642,Z5996⟩⟩,⟨⟨⟨Z87,Z6272,Z87,Z87⟩,⟨(R u93 Z1490 93),Z7733,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2726 113),(R (R (R Z4668 u42 42) u62 62) u106 106)⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z6554,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,Z1799,Z3025,(R (R (R Z5410 u48 48) u62 62) u84 84)⟩,⟨⟨(R Z931 u84 84),(R Z6831 u28 28),(R Z931 u84 84),(R Z931 u84 84)⟩,(R u56 Z2036 56),(R u128 (R Z3315 u120 120) 128),(R (R (R Z5725 u42 42) u103 103) u106 106)⟩,⟨⟨(R u56 (R u24 Z1214 24) 56),(R (R Z7346 u28 28) u44 44),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,(R u113 Z2510 113),Z3856,Z6032⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6382,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1533 93),(R Z7801 u44 44),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u56 Z2795 56),(R (R Z5261 u42 42) u106 106)⟩,⟨⟨(R u12 Z513 12),Z6596,(R u12 Z513 12),(R u12 Z513 12)⟩,Z1831,Z3050,(R Z5482 u103 103)⟩,⟨⟨(R u24 Z990 24),(R Z6865 u44 44),(R u24 Z990 24),(R u24 Z990 24)⟩,Z2230,Z3375,(R Z5782 u48 48)⟩,⟨⟨Z1342,(R Z7514 u28 28),Z1342,Z1342⟩,(R u49 Z2531 49),(R Z4256 u84 84),Z6080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6148,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1390,Z7544,Z1390,Z1390⟩,(R u49 Z2590 49),(R Z4386 u38 38)⟩,⟨⟨(R u72 Z277 72),Z6442,(R u72 Z277 72),(R u72 Z277 72)⟩,(R u128 (R u80 Z1642 80) 128),(R u56 (R u24 Z2853 24) 56),(R (R Z5332 u84 84) u103 103)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z6648 u44 44),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z1862,Z3098,(R (R (R Z5570 u42 42) u62 62) u106 106)⟩,⟨⟨(R u24 Z1111 24),Z7086,(R u24 Z1111 24),(R u24 Z1111 24)⟩,(R u109 Z2322 109),Z3547,Z5962⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6212,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1452,(R Z7691 u28 28),Z1452,Z1452⟩,Z2668,(R (R Z4590 u38 38) u103 103)⟩,⟨⟨(R u72 Z334 72),(R Z6526 u28 28),(R u72 Z334 72),(R u72 Z334 72)⟩,Z1751,Z2994,(R (R Z5377 u48 48) u84 84)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6753 u28 28),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1966,(R u128 Z3293 128),(R Z5667 u48 48)⟩,⟨⟨Z1193,(R Z7216 u28 28),Z1193,Z1193⟩,(R u128 (R u80 Z2481 80) 128),Z3651,(R Z6004 u44 44)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6286,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1494 93),Z7742,(R u93 Z1494 93),(R u93 Z1494 93)⟩,Z2769,(R Z5193 u84 84)⟩,⟨⟨(R u65 Z446 65),Z6570,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1813 u103 103),Z3035,(R Z5423 u103 103)⟩,⟨⟨Z936,(R Z6835 u28 28),Z936,Z936⟩,(R u72 Z2071 72),Z3319,(R (R (R Z5736 u42 42) u62 62) u106 106)⟩,⟨⟨Z1254,Z7373,Z1254,Z1254⟩,(R u113 Z2514 113),Z3875,Z6048⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6394,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1555 29),(R Z7819 u44 44),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2803,(R Z5272 u48 48)⟩,⟨⟨(R u12 Z522 12),Z6608,(R u12 Z522 12),(R u12 Z522 12)⟩,Z1846,Z3082,(R Z5516 u48 48)⟩,⟨⟨(R u24 Z996 24),(R Z6948 u28 28),(R u24 Z996 24),(R u24 Z996 24)⟩,Z2237,Z3434,(R (R Z5810 u38 38) u48 48)⟩,⟨⟨Z1348,Z7522,Z1348,Z1348⟩,(R u113 Z2551 113),(R Z4270 u84 84),Z6088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6162,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1394,Z7553,Z1394,Z1394⟩,(R u113 Z2604 113),Z4516⟩,⟨⟨Z292,(R Z6500 u28 28),Z292,Z292⟩,(R u49 (R u1 Z1669 1) 49),(R u49 Z2895 49),(R (R Z5338 u62 62) u84 84)⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z6660,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,Z1866,(R u109 (R u93 Z3150 93) 109),(R Z5593 u48 48)⟩,⟨⟨(R Z1142 u88 88),Z7090,(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u109 Z2326 109),Z3615,Z5976⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6242,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 Z1469 29),(R Z7706 u28 28),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R Z2678 u84 84),(R (R Z4616 u38 38) u62 62)⟩,⟨⟨(R u72 Z383 72),Z6538,(R u72 Z383 72),(R u72 Z383 72)⟩,(R Z1762 u106 106),Z2999,(R (R (R (R Z5383 u38 38) u42 42) u84 84) u106 106)⟩,⟨⟨Z904,Z6800,Z904,Z904⟩,(R Z1974 u110 110),(R u128 Z3302 128),(R (R Z5692 u42 42) u106 106)⟩,⟨⟨(R Z1198 u88 88),(R Z7244 u28 28),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u49 Z2497 49),Z3765,Z6012⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6360 u28 28),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1498 93),(R Z7769 u44 44),(R u93 Z1498 93),(R u93 Z1498 93)⟩,Z2779,(R Z5202 u84 84)⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z6578,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,Z1818,Z3042,(R (R Z5436 u42 42) u106 106)⟩,⟨⟨Z962,Z6842,Z962,Z962⟩,(R u109 Z2122 109),Z3327,(R (R Z5745 u48 48) u62 62)⟩,⟨⟨(R u93 Z1287 93),Z7491,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u113 Z2521 113),Z3885,(R Z6060 u28 28)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z6412,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u29 Z1566 29),(R (R Z2834 u103 103) u120 120),(R Z5313 u84 84)⟩,⟨⟨Z551,Z6616,Z551,Z551⟩,Z1850,Z3086,(R Z5527 u48 48)⟩,⟨⟨Z1005,Z6953,Z1005,Z1005⟩,Z2241,Z3463,(R (R Z5823 u48 48) u103 103)⟩,⟨⟨Z1355,Z7529,Z1355,Z1355⟩,(R u113 Z2555 113),(R (R (R Z4286 u42 42) u84 84) u106 106),Z6114⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z6192 u28 28),Z35,Z35⟩,⟨Z1403,(R Z7582 u28 28),Z1403,Z1403⟩,(R u113 Z2614 113),Z4550⟩,⟨⟨Z317,(R (R Z6508 u28 28) u44 44),Z317,Z317⟩,(R u113 (R u65 Z1704 65) 113),(R Z2970 u42 42),(R (R Z5350 u62 62) u84 84)⟩,⟨⟨Z776,Z6674,Z776,Z776⟩,Z1870,(R Z3209 u110 110),(R (R (R Z5633 u42 42) u48 48) u106 106)⟩,⟨⟨(R Z1147 u88 88),(R Z7130 u44 44),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u109 Z2420 109),Z3633,(R Z5988 u28 28)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6260,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1486 93),(R (R Z7714 u28 28) u44 44),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2682 49),(R (R Z4632 u48 48) u103 103)⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z6546,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,Z1787,Z3009,(R (R (R Z5400 u42 42) u84 84) u106 106)⟩,⟨⟨Z926,(R Z6811 u44 44),Z926,Z926⟩,Z1984,(R u128 (R Z3311 u120 120) 128),(R (R Z5710 u42 42) u106 106)⟩,⟨⟨(R u56 (R u24 Z1205 24) 56),Z7311,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,(R u113 Z2506 113),Z3794,Z6020⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6370,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1527 93),(R Z7778 u44 44),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R Z2783 u120 120),(R Z5227 u103 103)⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z6586,(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,Z1824,Z3046,(R (R Z5473 u38 38) u103 103)⟩,⟨⟨(R Z984 u84 84),(R Z6856 u44 44),(R Z984 u84 84),(R Z984 u84 84)⟩,Z2223,Z3353,(R (R Z5768 u42 42) u106 106)⟩,⟨⟨Z1307,Z7495,Z1307,Z1307⟩,(R u49 Z2526 49),(R Z4218 u38 38),Z6070⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z6420,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,(R u93 Z1581 93),(R (R Z2838 u103 103) u120 120),(R (R Z5319 u84 84) u103 103)⟩,⟨⟨(R Z559 u76 76),Z6624,(R Z559 u76 76),(R Z559 u76 76)⟩,Z1854,(R u128 Z3090 128),(R Z5542 u38 38)⟩,⟨⟨(R u93 Z1076 93),(R Z7009 u44 44),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R (R Z2291 u76 76) u106 106),Z3491,(R (R (R (R Z5845 u42 42) u48 48) u62 62) u106 106)⟩,⟨⟨Z1359,Z7534,Z1359,Z1359⟩,Z2574,Z4326,(R Z6128 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z6140,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1384 u28 28),Z7541,(R Z1384 u28 28),(R Z1384 u28 28)⟩,(R u49 Z2587 49),Z4381⟩,⟨⟨Z247,Z6430,Z247,Z247⟩,(R u93 Z1595 93),(R u56 (R u24 Z2847 24) 56),(R Z5329 u84 84)⟩,⟨⟨(R u12 Z567 12),(R Z6640 u44 44),(R u12 Z567 12),(R u12 Z567 12)⟩,Z1859,(R u128 Z3095 128),(R Z5560 u103 103)⟩,⟨⟨Z1095,Z7082,Z1095,Z1095⟩,(R u109 Z2319 109),Z3505,Z5954⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6204,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1412,Z7606,Z1412,Z1412⟩,Z2648,Z4565⟩,⟨⟨(R Z325 u8 8),(R Z6518 u28 28),(R Z325 u8 8),(R Z325 u8 8)⟩,(R Z1736 u42 42),Z2987,(R (R Z5368 u48 48) u84 84)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6692,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1957,(R u128 Z3246 128),(R (R Z5656 u42 42) u106 106)⟩,⟨⟨Z1167,(R Z7204 u28 28),Z1167,Z1167⟩,(R u128 Z2478 128),Z3644,Z5998⟩⟩,⟨⟨⟨Z88,Z6274,Z88,Z88⟩,⟨(R u93 Z1491 93),(R Z7734 u44 44),(R u93 Z1491 93),(R u93 Z1491 93)⟩,Z2731,(R Z4676 u48 48)⟩,⟨⟨(R u1 Z408 1),Z6556,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1800,Z3026,(R (R Z5411 u48 48) u84 84)⟩,⟨⟨(R Z932 u84 84),(R (R Z6832 u28 28) u44 44),(R Z932 u84 84),(R Z932 u84 84)⟩,(R (R (R Z2052 u8 8) u38 38) u48 48),(R u128 (R Z3316 u120 120) 128),(R Z5729 u103 103)⟩,⟨⟨(R u56 (R u24 Z1216 24) 56),(R Z7348 u28 28),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,(R u113 Z2511 113),Z3861,Z6034⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6384,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1535 93),Z7803,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u56 Z2796 56),Z5262⟩,⟨⟨(R u12 Z516 12),(R Z6602 u44 44),(R u12 Z516 12),(R u12 Z516 12)⟩,Z1834,Z3051,(R (R Z5488 u42 42) u106 106)⟩,⟨⟨Z992,Z6887,Z992,Z992⟩,Z2232,Z3382,(R (R (R Z5791 u38 38) u48 48) u103 103)⟩,⟨⟨Z1344,(R (R Z7515 u28 28) u44 44),Z1344,Z1344⟩,(R u49 Z2532 49),(R Z4257 u84 84),Z6082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6150,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1391,(R Z7546 u44 44),Z1391,Z1391⟩,(R u49 Z2591 49),(R Z4388 u38 38)⟩,⟨⟨(R u72 Z285 72),(R Z6494 u28 28),(R u72 Z285 72),(R u72 Z285 72)⟩,(R u128 Z1645 128),(R u56 (R u24 Z2856 24) 56),(R (R (R Z5333 u42 42) u84 84) u106 106)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6654,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z1863,Z3102,(R (R Z5571 u42 42) u106 106)⟩,⟨⟨Z1114,Z7087,Z1114,Z1114⟩,(R u109 Z2323 109),Z3575,Z5966⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6214,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R Z7698 u28 28) u44 44),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,(R Z2675 u120 120),(R (R Z4592 u38 38) u103 103)⟩,⟨⟨(R Z352 u103 103),(R Z6528 u28 28),(R Z352 u103 103),(R Z352 u103 103)⟩,(R Z1759 u106 106),(R Z2995 u106 106),(R Z5379 u84 84)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6795 u28 28),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1969,(R u128 Z3294 128),(R (R Z5675 u38 38) u48 48)⟩,⟨⟨(R Z1195 u88 88),(R Z7240 u28 28),(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u49 Z2490 49),Z3691,Z6006⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6350,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1495 93),(R Z7748 u44 44),(R u93 Z1495 93),(R u93 Z1495 93)⟩,Z2770,(R Z5194 u84 84)⟩,⟨⟨(R u65 Z447 65),Z6572,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1814 u103 103),Z3037,(R (R Z5424 u42 42) u106 106)⟩,⟨⟨Z957,Z6839,Z957,Z957⟩,(R u72 Z2074 72),Z3320,(R (R Z5737 u42 42) u106 106)⟩,⟨⟨(R u29 Z1255 29),(R Z7377 u44 44),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u113 Z2515 113),Z3880,Z6050⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6406 u28 28),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1556 29),(R Z7821 u44 44),(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2807,(R (R Z5280 u38 38) u48 48)⟩,⟨⟨Z524,Z6610,Z524,Z524⟩,Z1847,(R u128 Z3083 128),Z5522⟩,⟨⟨Z999,Z6950,Z999,Z999⟩,Z2238,Z3437,(R Z5815 u38 38)⟩,⟨⟨Z1349,Z7523,Z1349,Z1349⟩,(R u113 Z2552 113),(R Z4273 u84 84),Z6090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6178,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1395,Z7554,Z1395,Z1395⟩,(R u113 Z2605 113),(R Z4518 u38 38)⟩,⟨⟨(R Z298 u78 78),(R Z6502 u28 28),(R Z298 u78 78),(R Z298 u78 78)⟩,(R u49 (R u1 Z1675 1) 49),(R u113 Z2921 113),(R Z5339 u84 84)⟩,⟨⟨Z724,Z6662,Z724,Z724⟩,Z1867,(R u109 (R u93 Z3151 93) 109),(R Z5608 u38 38)⟩,⟨⟨(R Z1143 u88 88),Z7091,(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R (R u109 Z2328 109) u110 110),Z3616,Z5978⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6250 u28 28),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1473 29),(R Z7708 u28 28),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R (R Z2679 u84 84) u120 120),(R Z4618 u38 38)⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z6540,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,(R Z1763 u106 106),Z3002,(R (R (R Z5385 u38 38) u48 48) u84 84)⟩,⟨⟨Z906,Z6801,Z906,Z906⟩,(R Z1975 u110 110),(R u128 Z3303 128),(R Z5693 u48 48)⟩,⟨⟨(R Z1199 u88 88),(R Z7265 u44 44),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u49 Z2498 49),Z3767,Z6014⟩⟩,⟨⟨⟨(R u1 Z102 1),Z6362,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1499 93),Z7770,(R u93 Z1499 93),(R u93 Z1499 93)⟩,Z2780,(R (R Z5203 u48 48) u84 84)⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z6580,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,Z1819,Z3043,(R Z5455 u38 38)⟩,⟨⟨Z979,Z6848,Z979,Z979⟩,(R u109 Z2128 109),Z3339,Z5751⟩,⟨⟨(R u93 Z1292 93),Z7492,(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2522,Z3886,Z6062⟩⟩,⟨⟨⟨(R Z164 u8 8),Z6414,(R Z164 u8 8),(R Z164 u8 8)⟩,(R u29 Z1567 29),(R Z2835 u120 120),(R Z5316 u84 84)⟩,⟨⟨Z554,Z6618,Z554,Z554⟩,Z1851,Z3087,Z5531⟩,⟨⟨(R u24 Z1008 24),(R Z6994 u44 44),(R u24 Z1008 24),(R u24 Z1008 24)⟩,Z2273,Z3465,(R (R Z5831 u48 48) u103 103)⟩,⟨⟨Z1356,Z7531,Z1356,Z1356⟩,(R u113 Z2556 113),(R (R Z4306 u62 62) u84 84),Z6118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6194,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1406,(R Z7584 u28 28),Z1406,Z1406⟩,(R u113 Z2615 113),(R Z4556 u38 38)⟩,⟨⟨Z320,(R Z6510 u28 28),Z320,Z320⟩,(R u113 (R u65 Z1705 65) 113),Z2973,(R Z5357 u84 84)⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z6676,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,(R u109 Z1905 109),Z3211,(R (R (R Z5636 u42 42) u62 62) u106 106)⟩,⟨⟨Z1148,(R Z7138 u44 44),Z1148,Z1148⟩,(R u109 Z2421 109),Z3635,Z5990⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6262,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1487 93),(R (R Z7716 u28 28) u44 44),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2708 113),(R (R Z4644 u62 62) u103 103)⟩,⟨⟨(R u72 Z392 72),Z6548,(R u72 Z392 72),(R u72 Z392 72)⟩,Z1788,Z3011,(R (R (R (R Z5401 u42 42) u62 62) u84 84) u106 106)⟩,⟨⟨Z927,Z6812,Z927,Z927⟩,Z1987,(R u128 (R Z3312 u120 120) 128),(R Z5712 u48 48)⟩,⟨⟨(R u56 (R u24 Z1208 24) 56),Z7312,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,(R u113 Z2507 113),Z3799,Z6022⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6372,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1528 93),(R Z7797 u44 44),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R Z2784 u120 120),(R Z5230 u48 48)⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z6588,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,Z1825,Z3047,(R (R (R Z5474 u38 38) u42 42) u106 106)⟩,⟨⟨(R Z985 u84 84),Z6857,(R Z985 u84 84),(R Z985 u84 84)⟩,Z2224,Z3357,(R (R (R Z5772 u42 42) u62 62) u106 106)⟩,⟨⟨Z1327,Z7496,Z1327,Z1327⟩,(R u49 Z2528 49),(R Z4246 u62 62),Z6072⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z6422 u44 44),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u93 Z1590 93),(R Z2839 u103 103),(R Z5321 u84 84)⟩,⟨⟨(R Z560 u76 76),(R Z6630 u44 44),(R Z560 u76 76),(R Z560 u76 76)⟩,Z1855,(R u128 Z3091 128),(R Z5543 u103 103)⟩,⟨⟨(R u93 Z1077 93),Z7011,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R (R Z2292 u76 76) u106 106),Z3495,(R (R (R Z5846 u42 42) u48 48) u106 106)⟩,⟨⟨Z1360,Z7535,Z1360,Z1360⟩,Z2575,Z4332,Z6130⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20864 ok20864)
