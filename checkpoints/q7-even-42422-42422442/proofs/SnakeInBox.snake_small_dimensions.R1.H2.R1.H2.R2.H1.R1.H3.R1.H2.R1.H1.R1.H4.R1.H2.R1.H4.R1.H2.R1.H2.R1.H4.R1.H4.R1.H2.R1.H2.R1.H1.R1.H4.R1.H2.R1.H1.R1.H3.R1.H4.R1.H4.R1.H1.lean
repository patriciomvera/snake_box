import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s43091 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304358953199) (lf 1153030365653811212) (lf 57349)) (node (lf 6510092313) (lf 954857689941966892) (lf 6510092313) (lf 6510092313)) (node (lf 516147) (lf 8265006121918684200988) (lf 516147) (lf 516147)) (node (lf 1827019) (lf 1130531059885998102) (lf 1827019) (lf 1827019))) (node (node (lf 9814001136676590682123) (lf 3195173) (lf 9076734915458884042774) (lf 9814001136676590682123)) (node (lf 15772000427) (lf 1135017068199903304) (lf 15772000427) (lf 15772000427)) (node (lf 11806208975238779568176) (lf 9371765740242601426990) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852597349) (lf 1044931880975925296) (lf 7852597349) (lf 7852597349))) (node (node (lf 97316511015053) (lf 3277145) (lf 7305793455477668479024) (lf 97316511015053)) (node (lf 8781442908838841073806) (lf 7895990169053459496976) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912455614661) (lf 7896161336625625464904) (lf 114912455614661) (lf 114912455614661)) (node (lf 16980484331) (lf 1130534362313244752) (lf 16980484331) (lf 16980484331))) (node (node (lf 819738705199775878) (lf 864770297789153296) (lf 1153056757825585222) (lf 819738705199775878)) (node (lf 134702322458773) (lf 9371729699350954491928) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309182611) (lf 1130531059214909452) (lf 16309182611) (lf 16309182611)) (node (lf 139104664461493) (lf 140748494503944) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1204363) (lf 17249050817) (lf 1153018271159943182) (lf 1204363)) (node (lf 11611185285) (lf 1008913530592428078) (lf 11611185285) (lf 11611185285)) (node (lf 2056371) (lf 9372080982320913285148) (lf 2056371) (lf 2056371)) (node (lf 15101305045) (lf 828752499644497956) (lf 15101305045) (lf 15101305045))) (node (node (lf 95118293049483) (lf 3408175) (lf 9002803831672416895012) (lf 95118293049483)) (node (lf 90673421238059478307651620) (lf 1135024764781297750) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 680003) (lf 9372080992216517935150) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 936849887965347896) (lf 16443547845) (lf 16443547845))) (node (node (lf 14161207443) (lf 3260777) (lf 9076861030542101807152) (lf 14161207443)) (node (lf 11879702701) (lf 8264961079325340647440) (lf 11879702701) (lf 11879702701)) (node (lf 15906463941) (lf 85221680726024) (lf 15906463941) (lf 15906463941)) (node (lf 140203773485231) (lf 1071986464089030764) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3825410071) (lf 810737553325326360) (lf 9076870070726705397868) (lf 3825410071)) (node (lf 65424633159703) (lf 9371810764144247308312) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098995421161226388) (lf 792718756098211854) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577781943) (lf 936849882931986440) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 1153051256509267982) (lf 10000375941)) (node (lf 12282355879) (lf 1135006073083625524) (lf 12282355879) (lf 12282355879)) (node (lf 12953559221) (lf 7379517379178834346028) (lf 12953559221) (lf 12953559221)) (node (lf 794705) (lf 1130538757407031332) (lf 794705) (lf 794705))) (node (node (lf 139279) (lf 3391803) (lf 9076734923155465437220) (lf 139279)) (node (lf 6936768500368374268044) (lf 7379382255796850196496) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1630279) (lf 9372080995515052818484) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 1130517868833275972) (lf 16577798375) (lf 16577798375))) (node (node (lf 99516339626131) (lf 3309943) (lf 8560181070686570725444) (lf 99516339626131)) (node (lf 12282405043) (lf 9298113855443775946768) (lf 12282405043) (lf 12282405043)) (node (lf 1062970472298741900) (lf 108862053597192) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 7315529777) (lf 140754334695542) (lf 7315529777) (lf 7315529777))) (node (node (lf 12349284500) (lf 1144003925751349272) (lf 12349284500) (lf 12349284500)) (node (lf 9076653868811560468630) (lf 6715389547731715719196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116066455) (lf 738675560972320788) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248886969) (lf 1098987168514752520) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 4765048839) (lf 3277077) (lf 6493992586751244533782) (lf 4765048839)) (node (lf 15637815461) (lf 963875884313002048) (lf 15637815461) (lf 15637815461)) (node (lf 4228309039) (lf 8265105209906579554348) (lf 4228309039) (lf 4228309039)) (node (lf 1892581) (lf 1071947981182058534) (lf 1892581) (lf 1892581))) (node (node (lf 44531361898509) (lf 3211591) (lf 8781541983078813581350) (lf 44531361898509)) (node (lf 91277957880799342247591950) (lf 9371648630159615164432) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 40136939708425) (lf 9372080996614564446262) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257865) (lf 1130531063107223622) (lf 15638257865) (lf 15638257865))) (node (node (lf 7822230220957683957892) (lf 3473791) (lf 1153055658179723332) (lf 7822230220957683957892)) (node (lf 64324987297813) (lf 8264843990133075312664) (lf 64324987297813) (lf 64324987297813)) (node (lf 794705) (lf 698136016963354636) (lf 794705) (lf 794705)) (node (lf 68727329415221) (lf 936830091722391560) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 237585) (lf 954848888547205148) (lf 237585) (lf 237585)) (node (lf 12953526455) (lf 9371729701549977747484) (lf 12953526455) (lf 12953526455)) (node (lf 6510157849) (lf 1130534358286712852) (lf 6510157849) (lf 6510157849)) (node (lf 14020088513050675347548) (lf 140753461166088) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 548871) (lf 9445881521099734106334) (lf 9076861010750892507148) (lf 548871)) (node (lf 303139) (lf 1008913530458210348) (lf 303139) (lf 303139)) (node (lf 11585104751533025017898) (lf 7896107269240841109532) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 2056403) (lf 1130534358420930582) (lf 2056403) (lf 2056403))) (node (node (lf 13624270987) (lf 3326245) (lf 8781713111068560949270) (lf 13624270987)) (node (lf 1417261) (lf 1144024269602144328) (lf 1417261) (lf 1417261)) (node (lf 141300197728441) (lf 9298023799943902789678) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315693637) (lf 1071953478740197424) (lf 7315693637) (lf 7315693637))) (node (node (lf 96766755192972) (lf 3391835) (lf 1153029268558086192) (lf 96766755192972)) (node (lf 1450033) (lf 6715425569931664982032) (lf 1450033) (lf 1450033)) (node (lf 114362699792580) (lf 9371909869724328706120) (lf 114362699792580) (lf 114362699792580)) (node (lf 139104127590573) (lf 140751448268880) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 963870386017198214) (lf 963849490866135056) (lf 1153049061915164752) (lf 963870386017198214)) (node (lf 9002839869819446395028) (lf 8264952076524132401176) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6241820741) (lf 1130534357749841932) (lf 6241820741) (lf 6241820741)) (node (lf 69826975260759) (lf 1071947978161569800) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 7158066364012550996100) (lf 3162371) (lf 7674728318260832927758) (lf 7158066364012550996100)) (node (lf 15369281669) (lf 1144009971319988270) (lf 15369281669) (lf 15369281669)) (node (lf 9224227824150015983770) (lf 7379481350381815316524) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810645) (lf 891802896575283236) (lf 1810645) (lf 1810645))) (node (node (lf 95117487743109) (lf 3244337) (lf 1153022670682914852) (lf 95117487743109)) (node (lf 130304007577771) (lf 1135030259721961539) (lf 130304007577771) (lf 130304007577771)) (node (lf 1728707) (lf 9371765743541136310324) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 1062950675384467512) (lf 1892455) (lf 1892455))) (node (node (lf 29139004465171) (lf 3457387) (lf 7305793459875714990136) (lf 29139004465171)) (node (lf 11879702673) (lf 7822284257551779889168) (lf 11879702673) (lf 11879702673)) (node (lf 15906513093) (lf 85222217662472) (lf 15906513093) (lf 15906513093)) (node (lf 131407344877742) (lf 1108015261108060268) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 31337759285257) (lf 878307490654584856) (lf 1153056760375722092) (lf 31337759285257)) (node (lf 101717107859607) (lf 9298059816646293913624) (lf 101717107859607) (lf 101717107859607)) (node (lf 5839151175) (lf 1130511268139532302) (lf 5839151175) (lf 5839151175)) (node (lf 140204310323415) (lf 891820483057057800) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 13221666949) (lf 3227913) (lf 1153003977911222292) (lf 13221666949)) (node (lf 15503646887) (lf 900827140072210486) (lf 15503646887) (lf 15503646887)) (node (lf 12685058221) (lf 7379562415175108132908) (lf 12685058221) (lf 12685058221)) (node (lf 123709958095056) (lf 1130500274633703462) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 96216999387275) (lf 3350935) (lf 8781713118765142343716) (lf 96216999387275)) (node (lf 8707709974640019669132) (lf 9297843639466133225488) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 98531217821732469624815622) (lf 9298023804341949300790) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 1130533261996294212) (lf 16040911047) (lf 16040911047))) (node (node (lf 99516339658901) (lf 3219847) (lf 9076689904751377694788) (lf 99516339658901)) (node (lf 16308953267) (lf 9371909838938003128336) (lf 16308953267) (lf 16308953267)) (node (lf 7449747471) (lf 127553751547912) (lf 7449747471) (lf 7449747471)) (node (lf 1657385143260282928) (lf 1062926485121237000) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1286173) (lf 783715955829489692) (lf 1286173) (lf 1286173)) (node (lf 35737953558553) (lf 7895981168451274506268) (lf 35737953558553) (lf 35737953558553)) (node (lf 1108003719927611542) (lf 1130500273425743892) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 135256306679992) (lf 1062963868517138440) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 11208417415) (lf 3391773) (lf 8781442895090918227990) (lf 11208417415)) (node (lf 1044936280432230564) (lf 1008911876090257472) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 8523341871) (lf 9372080991117006307372) (lf 8523341871) (lf 8523341871)) (node (lf 1925351) (lf 1107976778201088038) (lf 1925351) (lf 1925351))) (node (node (lf 3288473615) (lf 3359055) (lf 8707908129171172032550) (lf 3288473615)) (node (lf 97318524510375) (lf 7084324422609508073488) (lf 97318524510375) (lf 97318524510375)) (node (lf 4899528713) (lf 9298059838636526469184) (lf 4899528713) (lf 4899528713)) (node (lf 1925227) (lf 1130534361642156102) (lf 1925227) (lf 1925227))) (node (node (lf 3691192343) (lf 734170311808974864) (lf 9076734941847163109446) (lf 3691192343)) (node (lf 93091568025198314593222676) (lf 6715389545532692463640) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 15101206729) (lf 738675560435449868) (lf 15101206729) (lf 15101206729)) (node (lf 16980549875) (lf 828744798566531080) (lf 16980549875) (lf 16980549875))) (node (node (lf 532505) (lf 1008895937198424092) (lf 532505) (lf 532505)) (node (lf 12953526453) (lf 7896017197248293535772) (lf 12953526453) (lf 12953526453)) (node (lf 1549291054011318296) (lf 747682760361295894) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 114852565098911132447113276) (lf 7674485122781442850828) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1138821) (lf 9408965512754617893054) (lf 6493992582353198022670) (lf 1138821)) (node (lf 1400995) (lf 810743601377476654) (lf 1400995) (lf 1400995)) (node (lf 1548443) (lf 8265096193911231774748) (lf 1548443) (lf 1548443)) (node (lf 9224371956932425629850) (lf 1130538756467507222) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 24740957921293) (lf 3260711) (lf 7674593222366639472676) (lf 24740957921293)) (node (lf 59926403964941) (lf 1008922871206674499) (lf 59926403964941) (lf 59926403964941)) (node (lf 9445602264933595545776) (lf 9371846805035894243374) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6778560549) (lf 1107982275759226928) (lf 6778560549) (lf 6778560549))) (node (node (lf 114361021636750) (lf 3514795) (lf 8560226095687728234544) (lf 114361021636750)) (node (lf 35737416622097) (lf 7896017190651223769104) (lf 35737416622097) (lf 35737416622097)) (node (lf 127557309112516) (lf 9371954912317672259668) (lf 127557309112516) (lf 127557309112516)) (node (lf 1957999) (lf 1071984265065775208) (lf 1957999) (lf 1957999))) (node (node (lf 13745439023113) (lf 1134996725959720976) (lf 1153055658985029712) (lf 13745439023113)) (node (lf 31339772796967) (lf 8264961083723387158552) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135043605) (lf 1130538755796418572) (lf 64327135043605) (lf 64327135043605)) (node (lf 13798700558169410289718) (lf 891809487940616200) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 2483101701) (lf 3227907) (lf 1153030365788028942) (lf 2483101701)) (node (lf 1368103) (lf 864790088998453300) (lf 1368103) (lf 1368103)) (node (lf 4362575901) (lf 9371729710346070769708) (lf 4362575901) (lf 4362575901)) (node (lf 1810589) (lf 1044925283906158628) (lf 1810589) (lf 1810589))) (node (node (lf 11611021453) (lf 3359031) (lf 7674737337554715590692) (lf 11611021453)) (node (lf 103915728511141) (lf 1144052854756982908) (lf 103915728511141) (lf 103915728511141)) (node (lf 97926681115941660810297348) (lf 9298023803242437673012) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274535) (lf 1130537659237564472) (lf 7047274535) (lf 7047274535))) (node (node (lf 29139004465157) (lf 3457393) (lf 1153030368606601272) (lf 29139004465157)) (node (lf 106114751766673) (lf 9371810759746200797200) (lf 106114751766673) (lf 106114751766673)) (node (lf 15906611397) (lf 91269867290632) (lf 15906611397) (lf 15906611397)) (node (lf 7449976937) (lf 1130537662861443182) (lf 7449976937) (lf 7449976937))) (node (node (lf 204809) (lf 954846689523949592) (lf 204809) (lf 204809)) (node (lf 105015642742935) (lf 8265105198911463276568) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426780905495) (lf 1130531059349127182) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577896681) (lf 1071964470836232200) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 1006706695) (lf 3457291) (lf 7674674278363839266836) (lf 1006706695)) (node (lf 8486322024707295297670) (lf 1008913531129298998) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16980091053) (lf 9298023798844391161900) (lf 16980091053) (lf 16980091053)) (node (lf 140752589652176) (lf 891803996086911014) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 783705509597364358) (lf 3522881) (lf 9076897052742051069988) (lf 783705509597364358)) (node (lf 26941189316623) (lf 6641530507245635469328) (lf 26941189316623) (lf 26941189316623)) (node (lf 1035945575462789314) (lf 8265042165009354391606) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15503777959) (lf 1130537660042870852) (lf 15503777959) (lf 15503777959))) (node (node (lf 117110136316053) (lf 3441021) (lf 1153035866970128452) (lf 117110136316053)) (node (lf 31339638579237) (lf 6346382606463792283672) (lf 31339638579237) (lf 31339638579237)) (node (lf 1504262754050588742) (lf 130852286480392) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 7852679219) (lf 882783596853706760) (lf 7852679219) (lf 7852679219))) (node (node (lf 846763051944411276) (lf 864776894657355804) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1405158271937331224) (lf 6641611578635998052380) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 5839167561) (lf 1130511268542185492) (lf 5839167561) (lf 5839167561)) (node (lf 1040507) (lf 1062977062656868360) (lf 1040507) (lf 1040507)))) (node (node (node (lf 9739988966106397196292) (lf 3440927) (lf 8781478923887937257494) (lf 9739988966106397196292)) (node (lf 127555698294948) (lf 1144019869408149568) (lf 127555698294948) (lf 127555698294948)) (node (lf 17114341567) (lf 8264952088618760306734) (lf 17114341567) (lf 17114341567)) (node (lf 1990891) (lf 828759098861748272) (lf 1990891) (lf 1990891))) (node (node (lf 44531361882121) (lf 3539279) (lf 1153051258119880742) (lf 44531361882121)) (node (lf 105015240155279) (lf 8264916043329066860560) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535120437257) (lf 9298113881832055013440) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726059) (lf 1130538759688732742) (lf 15906726059) (lf 15906726059))) (node (node (lf 47832446984211) (lf 774708755769425936) (lf 1153049061244076102) (lf 47832446984211)) (node (lf 134702322573461) (lf 8264916047727113371672) (lf 134702322573461) (lf 134702322573461)) (node (lf 123159329702032) (lf 1130500272888872972) (lf 123159329702032) (lf 123159329702032)) (node (lf 134706483601589) (lf 1071939182068416520) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 794689) (lf 1134992876326379548) (lf 794689) (lf 794689)) (node (lf 1515701) (lf 7084369465202851627036) (lf 1515701) (lf 1515701)) (node (lf 1007691) (lf 1130500273559961622) (lf 1007691) (lf 1007691)) (node (lf 9445872513900345000124) (lf 6493992581253686394892) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 1138823) (lf 17249067233) (lf 1153012773601722382) (lf 1138823)) (node (lf 10773132750418740527108) (lf 900815593925050414) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1564827) (lf 9298122869240100470812) (lf 1564827) (lf 1564827)) (node (lf 6510321693) (lf 1130494776941264932) (lf 6510321693) (lf 6510321693))) (node (node (lf 9887652997285959254020) (lf 3391789) (lf 7674638258362913259556) (lf 9887652997285959254020)) (node (lf 59926672416781) (lf 1144030862041055299) (lf 59926672416781) (lf 59926672416781)) (node (lf 1153027620096901296) (lf 9298122879135705120814) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15638241445) (lf 882806692436803640) (lf 15638241445) (lf 15638241445))) (node (node (lf 10109185075051545919507) (lf 3309923) (lf 8707908134668730171440) (lf 10109185075051545919507)) (node (lf 4362477613) (lf 7084369458605781860368) (lf 4362477613) (lf 4362477613)) (node (lf 1925323) (lf 9372081019704308629600) (lf 1925323) (lf 1925323)) (node (lf 1040495) (lf 1108013062084804712) (lf 1040495) (lf 1040495))) (node (node (lf 3825410071) (lf 734172511369134104) (lf 1153052362060709992) (lf 3825410071)) (node (lf 65424767508503) (lf 7822284261949826400280) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704470204565) (lf 698140415144149006) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783975) (lf 1071953475719790600) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 4630618117) (lf 3416479) (lf 1153035863346249742) (lf 4630618117)) (node (lf 10847144912193109418018) (lf 963869282075697204) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8389107765) (lf 8264952087519248678956) (lf 8389107765) (lf 8389107765)) (node (lf 17114587351) (lf 1071946881670430756) (lf 17114587351) (lf 17114587351))) (node (node (lf 11611119757) (lf 3211577) (lf 8560226089090658467876) (lf 11611119757)) (node (lf 130304007577741) (lf 6420151563962208682000) (lf 130304007577741) (lf 130304007577741)) (node (lf 13490495621) (lf 9371846808334429126708) (lf 13490495621) (lf 13490495621)) (node (lf 7986798663) (lf 140754334187576) (lf 7986798663) (lf 7986798663))) (node (node (lf 83418980840616371656237060) (lf 3162487) (lf 1153051259327840312) (lf 83418980840616371656237060)) (node (lf 3691421747) (lf 9298059812248247402512) (lf 3691421747) (lf 3691421747)) (node (lf 990906280788394124) (lf 101165472088072) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 7449944113) (lf 140754334629998) (lf 7449944113) (lf 7449944113))) (node (node (lf 10268885140) (lf 1008895936929988632) (lf 10268885140) (lf 10268885140)) (node (lf 9076653869361651925158) (lf 9371954879332323426328) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164759) (lf 1107970730014720014) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577798329) (lf 936857579513495560) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 1543626759) (lf 3260685) (lf 1153035863748902932) (lf 1543626759)) (node (lf 12416589991) (lf 900825483422752832) (lf 12416589991) (lf 12416589991)) (node (lf 4362592311) (lf 8265042159511796252716) (lf 4362592311) (lf 4362592311)) (node (lf 827427) (lf 1044926383417786406) (lf 827427) (lf 827427))) (node (node (lf 1187857) (lf 3227973) (lf 1153029267886997542) (lf 1187857)) (node (lf 34637770711055) (lf 7822122127965194256400) (lf 34637770711055) (lf 34637770711055)) (node (lf 1035945575395639430) (lf 8265105215404137693238) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047258185) (lf 140754334285892) (lf 7047258185) (lf 7047258185))) (node (node (lf 6641530511650192507012) (lf 3359103) (lf 9003074065242245660740) (lf 6641530511650192507012)) (node (lf 64324987412501) (lf 7084252369413516525592) (lf 64324987412501) (lf 64324987412501)) (node (lf 1504262753647902734) (lf 135250333057032) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 16577880275) (lf 1098956382188716040) (lf 16577880275) (lf 16577880275))) (node (node (lf 8117414155484147122316) (lf 900809546141335580) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 101717107974297) (lf 7822203199355556839452) (lf 101717107974297) (lf 101717107974297)) (node (lf 5839069209) (lf 1044920335634071572) (lf 5839069209) (lf 5839069209)) (node (lf 2089211) (lf 1071986461069115400) (lf 2089211) (lf 2089211)))) (node (node (node (lf 9740205143287027277830) (lf 3178785) (lf 7674737329858134196246) (lf 9740205143287027277830)) (node (lf 3154468875) (lf 963880277192015939) (lf 3154468875) (lf 3154468875)) (node (lf 1144019871287656622) (lf 7379517380278345973806) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1990819) (lf 891809493645049904) (lf 1990819) (lf 1990819))) (node (node (lf 3288473609) (lf 3424599) (lf 7674674293757002055728) (lf 3288473609)) (node (lf 131403384938639) (lf 6715398548333900709904) (lf 131403384938639) (lf 131403384938639)) (node (lf 7047094345) (lf 9371909865326282195008) (lf 7047094345) (lf 7047094345)) (node (lf 1941613) (lf 1130531063778312272) (lf 1941613) (lf 1941613))) (node (node (lf 118207768879251) (lf 810737552788455440) (lf 1153051260267364422) (lf 118207768879251)) (node (lf 134702591025301) (lf 7379481339386699038744) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309199059) (lf 891797947766325260) (lf 16309199059) (lf 16309199059)) (node (lf 16443547861) (lf 882795691481792520) (lf 16443547861) (lf 16443547861))) (node (node (lf 4362313745) (lf 878297596391964716) (lf 4362313745) (lf 4362313745)) (node (lf 12953526425) (lf 9371765730346996776988) (lf 12953526425) (lf 12953526425)) (node (lf 1810635) (lf 891797948437413910) (lf 1810635) (lf 1810635)) (node (lf 1720444884832141422) (lf 7674638245168773726220) (lf 1720444884832141422) (lf 1720444884832141422)))))) (node (node (node (node (node (lf 155653) (lf 141304358887647) (lf 8560226075896518934540) (lf 155653)) (node (lf 6510092305) (lf 963864889196724268) (lf 6510092305) (lf 6510092305)) (node (lf 516139) (lf 9298023790048298139676) (lf 516139) (lf 516139)) (node (lf 2056415) (lf 1062934734277804054) (lf 2056415) (lf 2056415))) (node (node (lf 9597722763) (lf 3227941) (lf 1153035863883120662) (lf 9597722763)) (node (lf 11745452171) (lf 1135017065582231619) (lf 11745452171) (lf 11745452171)) (node (lf 106115691389105) (lf 7822284274044454305838) (lf 106115691389105) (lf 106115691389105)) (node (lf 7047258181) (lf 1130531061630828592) (lf 7047258181) (lf 7047258181))) (node (node (lf 114908697059469) (lf 3293529) (lf 7674728336952530599984) (lf 114908697059469)) (node (lf 8781505959783715651726) (lf 8264925050528321617936) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 128106595147973) (lf 8265096218100487585864) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127639725) (lf 1098992668690514000) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 963853893275631750) (lf 900799095143686160) (lf 8707908152260916215888) (lf 963853893275631750)) (node (lf 6936804533563976614036) (lf 7084360455804573614104) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8929188018558074372242) (lf 1062934733606715404) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 134705544077493) (lf 882796790993436680) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 1335435) (lf 141304224555201) (lf 7674674275065304383502) (lf 1335435)) (node (lf 15369347237) (lf 1135002774548742190) (lf 15369347237) (lf 15369347237)) (node (lf 1400987) (lf 6641611587432091074604) (lf 1400987) (lf 1400987)) (node (lf 1843421) (lf 1130504672546062372) (lf 1843421) (lf 1843421))) (node (node (lf 10537246859) (lf 3457327) (lf 9076590807967389319204) (lf 10537246859)) (node (lf 90673421184014633310388236) (lf 1135024762163740739) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1614019) (lf 7379517383576880857140) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 1044936279022436408) (lf 16443547813) (lf 16443547813))) (node (node (lf 7748434236364146507923) (lf 3309929) (lf 1153051258790969392) (lf 7748434236364146507923)) (node (lf 106114751783085) (lf 9297978747454954586128) (lf 106114751783085) (lf 106114751783085)) (node (lf 13624713357) (lf 137998238859272) (lf 13624713357) (lf 13624713357)) (node (lf 140203773452463) (lf 1130534364192292972) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1677893641) (lf 819744752580083736) (lf 1153052362329145452) (lf 1677893641)) (node (lf 93694038668630720082395158) (lf 7822320290746845429784) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002017000365523092) (lf 792711607997562894) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577650871) (lf 1062950674377408520) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 11074117765) (lf 3383707) (lf 9003083042754686468110) (lf 11074117765)) (node (lf 11745419399) (lf 1144013272338382900) (lf 11745419399) (lf 11745419399)) (node (lf 12953559213) (lf 8264961094718503436332) (lf 12953559213) (lf 12953559213)) (node (lf 141302345490641) (lf 140748495478820) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 3154255887) (lf 3440955) (lf 1153035864822644772) (lf 3154255887)) (node (lf 8707709976289488486564) (lf 7822104113566684741648) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5839069255) (lf 7379562420672666271798) (lf 5839069255) (lf 5839069255)) (node (lf 15638257863) (lf 1044942876092203076) (lf 15638257863) (lf 15638257863))) (node (node (lf 117108525670547) (lf 3342711) (lf 8707755023276515573828) (lf 117108525670547)) (node (lf 12148170899) (lf 9371900831738748370960) (lf 12148170899) (lf 12148170899)) (node (lf 5436432399) (lf 138001997414408) (lf 5436432399) (lf 5436432399)) (node (lf 7047094321) (lf 639588113840177160) (lf 7047094321) (lf 7047094321))) (node (node (lf 1286299) (lf 1143997876692082712) (lf 1286299) (lf 1286299)) (node (lf 1515577) (lf 7084324429206577840156) (lf 1515577) (lf 1515577)) (node (lf 1108007568553951430) (lf 747682760227078164) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140753999134952) (lf 1107994367903711240) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 10134610055) (lf 3162391) (lf 7674584207470803320854) (lf 10134610055)) (node (lf 15637880997) (lf 963875879145463872) (lf 15637880997) (lf 15637880997)) (node (lf 516151) (lf 9298122878036193493036) (lf 516151) (lf 516151)) (node (lf 1925349) (lf 1130534359494672422) (lf 1925349) (lf 1925349))) (node (node (lf 1140973577) (lf 3260743) (lf 1153030367398641702) (lf 1140973577)) (node (lf 91277957943850287122169870) (lf 6420241635954756255760) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5436416071) (lf 7822320312737077985344) (lf 5436416071) (lf 5436416071)) (node (lf 15638241481) (lf 1062958374113345606) (lf 15638241481) (lf 15638241481))) (node (node (lf 7822230220957885309060) (lf 3506559) (lf 8560226107782356140102) (lf 7822230220957885309060)) (node (lf 93089501971846011145191444) (lf 9297861658262689251352) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 663569) (lf 698139315498287116) (lf 663569) (lf 663569)) (node (lf 68727329300533) (lf 1062930883167813640) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 532509) (lf 954870333855924252) (lf 532509) (lf 532509)) (node (lf 12416639129) (lf 7084360458003596869660) (lf 12416639129) (lf 12416639129)) (node (lf 1549291054145634328) (lf 1098963531162615828) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 14020088513050675347516) (lf 140753863868424) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 155659) (lf 9445881521099734106302) (lf 1153051256375050252) (lf 155659)) (node (lf 319523) (lf 1135001675037114412) (lf 319523) (lf 319523)) (node (lf 1564861) (lf 8265042150715703230492) (lf 1564861) (lf 1564861)) (node (lf 1728667) (lf 1098963531296833558) (lf 1728667) (lf 1728667))) (node (node (lf 7453250302387237781643) (lf 3162407) (lf 9076861016248450646038) (lf 7453250302387237781643)) (node (lf 26941055131685) (lf 963886874261880899) (lf 26941055131685) (lf 26941055131685)) (node (lf 141300197728433) (lf 9371810776238875213870) (lf 141300197728433) (lf 141300197728433)) (node (lf 7315693605) (lf 1130534360165761072) (lf 7315693605) (lf 7315693605))) (node (node (lf 114358941237388) (lf 3473755) (lf 7674737344151785357360) (lf 114358941237388)) (node (lf 35737416622125) (lf 7084360451406527102992) (lf 35737416622125) (lf 35737416622125)) (node (lf 1044949476249747652) (lf 9298167929425630068808) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906676909) (lf 140754334384208) (lf 15906676909) (lf 15906676909))) (node (node (lf 963870385950048390) (lf 963849490866397200) (lf 8781713142954398154832) (lf 963870385950048390)) (node (lf 9002857884217955877012) (lf 9371756720948718764056) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7852433477) (lf 1098963530625744908) (lf 7852433477) (lf 7852433477)) (node (lf 69826975260727) (lf 140748628738056) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 1089541) (lf 3187075) (lf 1153029266276384782) (lf 1089541)) (node (lf 99517413499013) (lf 1144021519413788718) (lf 99517413499013) (lf 99517413499013)) (node (lf 1548349) (lf 7822203208151649861676) (lf 1548349) (lf 1548349)) (node (lf 16980353237) (lf 1130512369127571492) (lf 16980353237) (lf 16980353237))) (node (node (lf 9731940485) (lf 3375413) (lf 7305793448880598712356) (lf 9731940485)) (node (lf 95119232770189) (lf 1144037461594194016) (lf 95119232770189) (lf 95119232770189)) (node (lf 1613893) (lf 7379562419573154644020) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 1130533261190987832) (lf 7449944167) (lf 7449944167))) (node (node (lf 46731190509587) (lf 3285391) (lf 1153029269094957112) (lf 46731190509587)) (node (lf 106114751783057) (lf 7896071233846752313360) (lf 106114751783057) (lf 106114751783057)) (node (lf 14027366541) (lf 137998775795720) (lf 14027366541) (lf 14027366541)) (node (lf 139654017663150) (lf 1108015258960576620) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 1677893641) (lf 900809545872900120) (lf 1677893641) (lf 1677893641)) (node (lf 135802102669479) (lf 9371846792941266337816) (lf 135802102669479) (lf 135802102669479)) (node (lf 7986667591) (lf 891797947900542990) (lf 7986667591) (lf 7986667591)) (node (lf 140204310192311) (lf 936856480001851400) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 13221798021) (lf 3260681) (lf 6493992585651732906004) (lf 13221798021)) (node (lf 15503515783) (lf 954870335600754742) (lf 15503515783) (lf 15503515783)) (node (lf 12685058205) (lf 7822284272944942678060) (lf 12685058205) (lf 12685058205)) (node (lf 140752589668572) (lf 1130504672680280102) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 96216999387271) (lf 3375425) (lf 9003074047650059616292) (lf 96216999387271)) (node (lf 8707709976289488437388) (lf 9371630615761105649680) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 127008023060679) (lf 9371810780636921724982) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911015) (lf 1071964473856475204) (lf 16040911015) (lf 16040911015))) (node (node (lf 117108525703317) (lf 3375485) (lf 1153030369411907652) (lf 117108525703317)) (node (lf 16308920467) (lf 9298167898639304491024) (lf 16308920467) (lf 16308920467)) (node (lf 7449698375) (lf 138004279394312) (lf 7449698375) (lf 7449698375)) (node (lf 1657385142991847472) (lf 1071933684510195720) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 1946329101) (lf 783712101566103580) (lf 1946329101) (lf 1946329101)) (node (lf 35737953542169) (lf 8264916049926136627228) (lf 35737953542169) (lf 35737953542169)) (node (lf 1108007568553853078) (lf 828747553519894548) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140753999036600) (lf 1071971067906097160) (lf 140753999036600) (lf 140753999036600)))) (node (node (node (lf 13355901063) (lf 3490077) (lf 1153018271696814102) (lf 13355901063)) (node (lf 127555161342116) (lf 1008913531800387648) (lf 127555161342116) (lf 127555161342116)) (node (lf 1040447) (lf 6715425586424339398702) (lf 1040447) (lf 1040447)) (node (lf 1990887) (lf 1130538757541249062) (lf 1990887) (lf 1990887))) (node (node (lf 44533509398543) (lf 3408207) (lf 1153049059096592422) (lf 44533509398543)) (node (lf 97318524510351) (lf 7379472327789397770256) (lf 97318524510351) (lf 97318524510351)) (node (lf 57729259986953) (lf 9371846814931498893376) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976939) (lf 1098987171132375110) (lf 7449976939) (lf 7449976939))) (node (node (lf 5838675991) (lf 684626312694005776) (lf 1153035867104346182) (lf 5838675991)) (node (lf 101716973740197) (lf 7084324427007554584600) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027399313) (lf 747682759690207244) (lf 14027399313) (lf 14027399313)) (node (lf 16443662549) (lf 891795194289242120) (lf 16443662549) (lf 16443662549))) (node (node (lf 794649) (lf 1008892084880957468) (lf 794649) (lf 794649)) (node (lf 106115288703129) (lf 8264952078723155656732) (lf 106115288703129) (lf 106115288703129)) (node (lf 761939) (lf 1130494776001740822) (lf 761939) (lf 761939)) (node (lf 141304224719085) (lf 8707502790911056789516) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 1204357) (lf 17249067261) (lf 7674584203072756809742) (lf 1204357)) (node (lf 1466531) (lf 819750800632234030) (lf 1466531) (lf 1466531)) (node (lf 2056381) (lf 9298113862040845713436) (lf 2056381) (lf 2056381)) (node (lf 1810525) (lf 140747891458070) (lf 1810525) (lf 1810525))) (node (node (lf 80999653353768227677749252) (lf 3309863) (lf 6789194542823244169252) (lf 80999653353768227677749252)) (node (lf 33538393350181) (lf 1008922877850550356) (lf 33538393350181) (lf 33538393350181)) (node (lf 1153027620231151800) (lf 8265096203806836424750) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906709733) (lf 1130538758212337712) (lf 15906709733) (lf 15906709733))) (node (node (lf 114361021636748) (lf 3162467) (lf 8707800048277673082928) (lf 114361021636748)) (node (lf 4362477615) (lf 8264952072126085890064) (lf 4362477615) (lf 4362477615)) (node (lf 1663051) (lf 9298167937122211463254) (lf 1663051) (lf 1663051)) (node (lf 909419) (lf 1130534363923857512) (lf 909419) (lf 909419))) (node (node (lf 31337759301653) (lf 1134986279256612880) (lf 8781713156148537688168) (lf 31337759301653)) (node (lf 34638441930791) (lf 9297978751853001097240) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974726246480931749908) (lf 140747891376140) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114783987) (lf 936845484885409800) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 4630585349) (lf 3285391) (lf 8560226076996030562318) (lf 4630585349)) (node (lf 30239724199943) (lf 900818892459933748) (lf 30239724199943) (lf 30239724199943)) (node (lf 8389140541) (lf 7084360466799689891884) (lf 8389140541) (lf 8389140541)) (node (lf 16980353181) (lf 1130531060825522212) (lf 16980353181) (lf 16980353181))) (node (node (lf 95118293049477) (lf 3408183) (lf 8707755005684329529380) (lf 95118293049477)) (node (lf 97318390243469) (lf 1144052852273938499) (lf 97318390243469) (lf 97318390243469)) (node (lf 11953940565910645915652) (lf 9371810779537410097204) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7986864231) (lf 1107986673805738040) (lf 7986864231) (lf 7986864231))) (node (node (lf 46732801187861) (lf 3482023) (lf 1153035866164822072) (lf 46732801187861)) (node (lf 12953460881) (lf 7822320286348798918672) (lf 12953460881) (lf 12953460881)) (node (lf 14832672909) (lf 137999849668616) (lf 14832672909) (lf 14832672909)) (node (lf 7449976913) (lf 1108016360619688046) (lf 7449976913) (lf 7449976913))) (node (node (lf 466969) (lf 954870333587488792) (lf 466969) (lf 466969)) (node (lf 135802505322663) (lf 9298122867041077215256) (lf 135802505322663) (lf 135802505322663)) (node (lf 12618104419007622332438) (lf 1062934733740933134) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16577896633) (lf 1098986069003108360) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 1543577607) (lf 3178765) (lf 1153022669609173012) (lf 1543577607)) (node (lf 11879637157) (lf 1135007172595253302) (lf 11879637157) (lf 11879637157)) (node (lf 16980091037) (lf 9371810775139363586092) (lf 16980091037) (lf 16980091037)) (node (lf 843877) (lf 1130512369261789222) (lf 843877) (lf 843877))) (node (node (lf 95667176464522) (lf 3547567) (lf 1153022670817132582) (lf 95667176464522)) (node (lf 61026184060967) (lf 6715317483540607893520) (lf 61026184060967) (lf 61026184060967)) (node (lf 963880284776317062) (lf 9298059833138968330294) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9076870068535266164902) (lf 1107993270875504708) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 99516339626117) (lf 3473789) (lf 8707908145663846449220) (lf 99516339626117)) (node (lf 64325255864371) (lf 6420169582758764707864) (lf 64325255864371) (lf 64325255864371)) (node (lf 1504246260973486094) (lf 138004682096648) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 16577896691) (lf 936826793187459080) (lf 16577896691) (lf 16577896691))) (node (node (lf 990878240020267148) (lf 864780749122306076) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1405158271937314840) (lf 6715398554930970476572) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 5839167513) (lf 891797948303196180) (lf 5839167513) (lf 5839167513)) (node (lf 1007731) (lf 1071984262045827080) (lf 1007731) (lf 1007731)))) (node (node (node (lf 79791760533807327459983364) (lf 3473695) (lf 1153022669743390742) (lf 79791760533807327459983364)) (node (lf 1400875) (lf 1144019866924638272) (lf 1400875) (lf 1400875)) (node (lf 12819292335) (lf 9297969756748374245422) (lf 12819292335) (lf 12819292335)) (node (lf 1925315) (lf 1130504673351368752) (lf 1925315) (lf 1925315))) (node (node (lf 3288473613) (lf 3375445) (lf 1153052357631524902) (lf 3288473613)) (node (lf 131403519221903) (lf 9297933711458680799248) (lf 131403519221903) (lf 131403519221903)) (node (lf 7047028805) (lf 9371900858127027437632) (lf 7047028805) (lf 7047028805)) (node (lf 16040943819) (lf 140750777180230) (lf 16040943819) (lf 16040943819))) (node (node (lf 5838921751) (lf 774698305241579536) (lf 8781713137456840015942) (lf 5838921751)) (node (lf 103916265447589) (lf 9371720692151699734552) (lf 103916265447589) (lf 103916265447589)) (node (lf 1728595) (lf 828747552983023628) (lf 1728595) (lf 1728595)) (node (lf 16980549861) (lf 140747554865160) (lf 16980549861) (lf 16980549861))) (node (node (lf 1946361873) (lf 1144003926019784732) (lf 1946361873) (lf 1946361873)) (node (lf 12416622745) (lf 7379517370382741323804) (lf 12416622745) (lf 12416622745)) (node (lf 1558312547454173258) (lf 1130504671606538262) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 9445872513899808129212) (lf 7674584201973245181964) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 1204359) (lf 17249067201) (lf 6789194530728616263694) (lf 1204359)) (node (lf 10773348923200854310916) (lf 900827139535339566) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 2056383) (lf 9371909845535072895004) (lf 2056383) (lf 2056383)) (node (lf 8389369941) (lf 792723704772952100) (lf 8389369941) (lf 8389369941))) (node (node (lf 86321394720907) (lf 3440941) (lf 8560081973902582349860) (lf 86321394720907)) (node (lf 33538124849165) (lf 1144030866671910996) (lf 33538124849165) (lf 33538124849165)) (node (lf 565315) (lf 9371909855430677545006) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 1130511270958104632) (lf 16443613413) (lf 16443613413))) (node (node (lf 10134659219) (lf 3342691) (lf 8781695110963702595632) (lf 10134659219)) (node (lf 3288702993) (lf 7379517363785671557136) (lf 3288702993) (lf 3288702993)) (node (lf 1663115) (lf 129752774959212) (lf 1663115) (lf 1663115)) (node (lf 8523735087) (lf 1130538761970434152) (lf 8523735087) (lf 8523735087))) (node (node (lf 204823) (lf 702645109250031640) (lf 1153055660595642472) (lf 204823)) (node (lf 30239992635415) (lf 7896071238244798824472) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098999269653364932) (lf 738675560569667598) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17114783959) (lf 140749299908616) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 2483200005) (lf 3449251) (lf 1153049057485979662) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 1008905283517022260) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4094009373) (lf 9297969755648862617644) (lf 4094009373) (lf 4094009373)) (node (lf 139653010940118) (lf 1130534359360454692) (lf 139653010940118) (lf 139653010940118))) (node (node (lf 6346382602072256233604) (lf 3277113) (lf 8707800041680603316260) (lf 6346382602072256233604)) (node (lf 103915460010125) (lf 6641512492847125954576) (lf 103915460010125) (lf 103915460010125)) (node (lf 15369674949) (lf 8265096207105371308084) (lf 15369674949) (lf 15369674949)) (node (lf 7986798631) (lf 891820488761327684) (lf 7986798631) (lf 7986798631))) (node (node (lf 86321931657363) (lf 3211639) (lf 1153052358839484472) (lf 86321931657363)) (node (lf 7717953587) (lf 9371846788543219826704) (lf 7717953587) (lf 7717953587)) (node (lf 1062963874826322060) (lf 138001057775624) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 7449747505) (lf 1130538762775740532) (lf 7449747505) (lf 7449747505))) (node (node (lf 101165338640532) (lf 1008889885857701912) (lf 101165338640532) (lf 101165338640532)) (node (lf 9076653869361651925142) (lf 9372080980121890029592) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804653068487) (lf 1130538755930636302) (lf 135804653068487) (lf 135804653068487)) (node (lf 17248985321) (lf 1044943972181000200) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 2617368583) (lf 3457297) (lf 8707908119275567382548) (lf 2617368583)) (node (lf 15637815463) (lf 900827140743299136) (lf 15637815463) (lf 15637815463)) (node (lf 4362592303) (lf 9371846803936382615596) (lf 4362592303) (lf 4362592303)) (node (lf 942183) (lf 1130531060959739942) (lf 942183) (lf 942183))) (node (node (lf 9346855575561) (lf 3293509) (lf 7674737338654227218470) (lf 9346855575561)) (node (lf 61026049777679) (lf 7895909104260166680592) (lf 61026049777679) (lf 61026049777679)) (node (lf 1646665) (lf 9371909859828724056118) (lf 1646665) (lf 1646665)) (node (lf 1621353597059760200) (lf 936857584546742342) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7822122132367603810436) (lf 3383707) (lf 9076861041537218084932) (lf 7822122132367603810436)) (node (lf 31339638464533) (lf 7379400274593406222360) (lf 31339638464533) (lf 31339638464533)) (node (lf 1712209) (lf 138005219033096) (lf 1712209) (lf 1712209)) (node (lf 9224480056519836713138) (lf 140747017928712) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 188431) (lf 900805692213452828) (lf 188431) (lf 188431)) (node (lf 12416639157) (lf 7895990175650529263644) (lf 12416639157) (lf 12416639157)) (node (lf 6510256201) (lf 1130531059751780372) (lf 6510256201) (lf 6510256201)) (node (lf 2056435) (lf 1099008059235991560) (lf 2056435) (lf 2056435)))) (node (node (node (lf 9740205143287027277828) (lf 3211553) (lf 1153030366324899862) (lf 9740205143287027277828)) (node (lf 7181033515) (lf 963880284506996808) (lf 7181033515) (lf 7181033515)) (node (lf 1581121) (lf 7896026214343152943150) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 1130512369932877872) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5435957257) (lf 3490135) (lf 8707691961886615994416) (lf 5435957257)) (node (lf 131404458745999) (lf 7084333429808762830864) (lf 131404458745999) (lf 131404458745999)) (node (lf 5436416009) (lf 9298167925027583557696) (lf 5436416009) (lf 5436416009)) (node (lf 7315742765) (lf 1062963871671484496) (lf 7315742765) (lf 7315742765))) (node (node (lf 100615582834823) (lf 810727102260609040) (lf 9003083073541012045894) (lf 100615582834823)) (node (lf 103915996881045) (lf 7895990173451506008088) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295916691) (lf 1130512367516958732) (lf 14295916691) (lf 14295916691)) (node (lf 16443547829) (lf 891802890870751240) (lf 16443547829) (lf 16443547829))) (node (node (lf 6510092317) (lf 810742501865848876) (lf 6510092317) (lf 6510092317)) (node (lf 1515673) (lf 7379562406379015110684) (lf 1515673) (lf 1515673)) (node (lf 2056413) (lf 1130512368188047382) (lf 2056413) (lf 2056413)) (node (lf 1720444884832141374) (lf 8707655913298387664908) (lf 1720444884832141374) (lf 1720444884832141374)))))) (node (node (node (node (node (lf 548869) (lf 141304358887615) (lf 9076734909961325903884) (lf 548869)) (node (lf 10625756967207180632080) (lf 1008900885470511148) (lf 10625756967207180632080) (lf 10625756967207180632080)) (node (lf 417835) (lf 9371810766343270563868) (lf 417835) (lf 417835)) (node (lf 1826971) (lf 1130533258909286422) (lf 1826971) (lf 1826971))) (node (node (lf 11476770955) (lf 3260709) (lf 8707908120375079010326) (lf 11476770955)) (node (lf 15772016811) (lf 1135017070347386952) (lf 15772016811) (lf 15772016811)) (node (lf 141300197744817) (lf 7896071250339426730030) (lf 141300197744817) (lf 141300197744817)) (node (lf 7047258149) (lf 1062946279485440048) (lf 7047258149) (lf 7047258149))) (node (node (lf 114910844559503) (lf 3342681) (lf 8560172052492199690288) (lf 114910844559503)) (node (lf 8781505959783715618958) (lf 9297942718657935556624) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128107132035271) (lf 9371900862525073948744) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726061) (lf 1130537660848177232) (lf 15906726061) (lf 15906726061))) (node (node (lf 963870386017198226) (lf 954852740864573456) (lf 8781695128555888640080) (lf 963870386017198226)) (node (lf 9002857885867424759972) (lf 7379508360984463310872) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1744981) (lf 1130533258238197772) (lf 1744981) (lf 1744981)) (node (lf 9298262528114529304756) (lf 891803990382395400) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1597579) (lf 17248821441) (lf 8781478919489890746382) (lf 1597579)) (node (lf 12148056197) (lf 1135002771931029550) (lf 12148056197) (lf 12148056197)) (node (lf 2056363) (lf 6715398563727063498796) (lf 2056363) (lf 2056363)) (node (lf 16980386013) (lf 882795697320525860) (lf 16980386013) (lf 16980386013))) (node (node (lf 11610988683) (lf 3506479) (lf 1153018272636338212) (lf 11610988683)) (node (lf 90673421238059478307651596) (lf 1144031961552699459) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1630403) (lf 8264961099116549947444) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 1130531062167699512) (lf 15369543845) (lf 15369543845))) (node (node (lf 1220629) (lf 3342697) (lf 9003083061446384140336) (lf 1220629)) (node (lf 97318524526737) (lf 9371765723749927010320) (lf 97318524526737) (lf 97318524526737)) (node (lf 15906463885) (lf 85222083428360) (lf 15906463885) (lf 15906463885)) (node (lf 139654017663206) (lf 1099008061853302892) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 3825410069) (lf 864780748853870616) (lf 9076897092324469669996) (lf 3825410069)) (node (lf 93696104730989123407855638) (lf 7896107267041817853976) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269653250196) (lf 828747553117241358) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140204310421719) (lf 1071957873766367240) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 13221601413) (lf 3178761) (lf 1153052356020912142) (lf 13221601413)) (node (lf 15503581351) (lf 864791194952532022) (lf 15503581351) (lf 15503581351)) (node (lf 12953559197) (lf 9297978762848117375020) (lf 12953559197) (lf 12953559197)) (node (lf 141302345474257) (lf 140754334023716) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 3154239499) (lf 3473723) (lf 8781695104366632828964) (lf 3154239499)) (node (lf 8707655931444491223180) (lf 7895891089861657165840) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6912811079) (lf 7896071254737473241142) (lf 6912811079) (lf 6912811079)) (node (lf 15638257831) (lf 1130531062973005892) (lf 15638257831) (lf 15638257831))) (node (node (lf 117110136283283) (lf 3449251) (lf 8781541999571487998020) (lf 117110136283283)) (node (lf 16308936883) (lf 8265105194513416765456) (lf 16308936883) (lf 16308936883)) (node (lf 7449747527) (lf 114359611817992) (lf 7449747527) (lf 7449747527)) (node (lf 1657385143260479568) (lf 792710503452475400) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1269907) (lf 774708756574732316) (lf 1269907) (lf 1269907)) (node (lf 35737953558581) (lf 7379472334386467536924) (lf 35737953558581) (lf 35737953558581)) (node (lf 999917328870719638) (lf 1130494775867523092) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153056760913526968) (lf 140750776483848) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 11208351879) (lf 3277079) (lf 7305658333195195957270) (lf 11208351879)) (node (lf 15637881009) (lf 963877535526600768) (lf 15637881009) (lf 15637881009)) (node (lf 8523341879) (lf 9298167914032467279916) (lf 8523341879) (lf 8523341879)) (node (lf 1990885) (lf 1098969578946330662) (lf 1990885) (lf 1990885))) (node (node (lf 26939175854089) (lf 3293511) (lf 8560226090190170095654) (lf 26939175854089)) (node (lf 91277957943850287122137102) (lf 6641602564839673528336) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535120453641) (lf 7896107289032050409536) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908965) (lf 1130533262130511942) (lf 1908965) (lf 1908965))) (node (node (lf 1237015) (lf 3539327) (lf 8707800060372300988486) (lf 1237015)) (node (lf 93091568025198314593337364) (lf 9371648634557661675544) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510223433) (lf 1130484879725854732) (lf 6510223433) (lf 6510223433)) (node (lf 68727329169461) (lf 140747420631048) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 794653) (lf 963859940924637212) (lf 794653) (lf 794653)) (node (lf 1515703) (lf 7379508363183486566428) (lf 1515703) (lf 1515703)) (node (lf 1549285556453179416) (lf 1130538756333289492) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 14020088513050675216444) (lf 140753998102536) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9445881521099733975230) (lf 1153055654421626892) (lf 77978150488493595035746308)) (node (lf 1351843) (lf 1144008874291871788) (lf 1351843) (lf 1351843)) (node (lf 1548467) (lf 9298059818845317169180) (lf 1548467) (lf 1548467)) (node (lf 2056395) (lf 1130537656955863062) (lf 2056395) (lf 2056395))) (node (node (lf 1155085) (lf 3211559) (lf 1153051257046138902) (lf 1155085)) (node (lf 24741897609229) (lf 963886881576763476) (lf 24741897609229) (lf 24741897609229)) (node (lf 141300197695665) (lf 7896107279136445759534) (lf 141300197695665) (lf 141300197695665)) (node (lf 7852564549) (lf 1098975076504469552) (lf 7852564549) (lf 7852564549))) (node (node (lf 936845489248256140) (lf 3490139) (lf 8781541988576371720240) (lf 936845489248256140)) (node (lf 26941189365777) (lf 7379508356586416799760) (lf 26941189365777) (lf 26941189365777)) (node (lf 127556839325892) (lf 9371954905720602493000) (lf 127556839325892) (lf 127556839325892)) (node (lf 16980484269) (lf 1062977065811017832) (lf 16980484269) (lf 16980484269))) (node (node (lf 1253401) (lf 1008895936393117712) (lf 9003074071839315427408) (lf 1253401)) (node (lf 9002857885867424645268) (lf 7084369463003828371480) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5704818709) (lf 1130537656284774412) (lf 5704818709) (lf 5704818709)) (node (lf 69826975031351) (lf 828759092217905160) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 872488965) (lf 3195139) (lf 7674737325460087685134) (lf 872488965)) (node (lf 125906229502117) (lf 819754099167117364) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362575925) (lf 7895990184446622285868) (lf 4362575925) (lf 4362575925)) (node (lf 14832803997) (lf 936838892849070116) (lf 14832803997) (lf 14832803997))) (node (node (lf 95118293082253) (lf 3391797) (lf 7674728330355460833316) (lf 95118293082253)) (node (lf 130303739125925) (lf 1144037459110920259) (lf 130303739125925) (lf 130303739125925)) (node (lf 11953868501719538221060) (lf 7896071253637961613364) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7986815079) (lf 1071957876786708536) (lf 7986815079) (lf 7986815079))) (node (node (lf 46731190542357) (lf 3375473) (lf 8707755016679445807160) (lf 46731190542357)) (node (lf 12953460909) (lf 8265006115321614434320) (lf 12953460909) (lf 12953460909)) (node (lf 14832771213) (lf 90170355646472) (lf 14832771213) (lf 14832771213)) (node (lf 139654017630382) (lf 1130538762238869612) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 3825410069) (lf 900803493190197272) (lf 3825410069) (lf 3825410069)) (node (lf 135802102669463) (lf 8265096191712208519192) (lf 135802102669463) (lf 135802102669463)) (node (lf 5839052823) (lf 936833944174329870) (lf 5839052823) (lf 5839052823)) (node (lf 9372058511608756486326) (lf 1044942872669356040) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 882795696851353733) (lf 3293449) (lf 7674584206371291693076) (lf 882795696851353733)) (node (lf 100617059360903) (lf 1008906383028650038) (lf 100617059360903) (lf 100617059360903)) (node (lf 16980091061) (lf 7896071249239915102252) (lf 16980091061) (lf 16980091061)) (node (lf 1153045214564942032) (lf 882796796832153638) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 783705509597364358) (lf 3408193) (lf 9076861023945032040484) (lf 783705509597364358)) (node (lf 1433647) (lf 6346382602065745772560) (lf 1433647) (lf 1433647)) (node (lf 118210990497927) (lf 7822320307239519846454) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781959) (lf 1130534361507938372) (lf 16577781959) (lf 16577781959))) (node (node (lf 99516071190661) (lf 3391869) (lf 8560226106682844512324) (lf 99516071190661)) (node (lf 8929043885775664726162) (lf 9371954874934276915216) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5033746447) (lf 129752774836232) (lf 5033746447) (lf 5033746447)) (node (lf 1657384043480219696) (lf 140746883694600) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 10478164998020038557708) (lf 810737553593761820) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 11511056563710617616408) (lf 9297933718055750565916) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 9076798001593970114710) (lf 1130504671472320532) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140753864818872) (lf 1107999865461932040) (lf 140753864818872) (lf 140753864818872)))) (node (node (node (lf 13356032135) (lf 3359007) (lf 7305739397988488773654) (lf 13356032135)) (node (lf 127555698213028) (lf 1135012670153392192) (lf 127555698213028) (lf 127555698213028)) (node (lf 12953575607) (lf 7084360467899201519662) (lf 12953575607) (lf 12953575607)) (node (lf 1892547) (lf 140748629696550) (lf 1892547) (lf 1892547))) (node (node (lf 1140957193) (lf 3457359) (lf 9003074048749571244070) (lf 1140957193)) (node (lf 97318524477583) (lf 7822194185559232315408) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436416069) (lf 7896161332227578953792) (lf 5436416069) (lf 5436416069)) (node (lf 109412288176133265261412394) (lf 1130537660177088582) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 47832447000599) (lf 734172510832263184) (lf 8707908146763358076998) (lf 47832447000599)) (node (lf 99517816152213) (lf 7379472332187444281368) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101206673) (lf 1130494775330652172) (lf 15101206673) (lf 15101206673)) (node (lf 16443662517) (lf 936831191234035720) (lf 16443662517) (lf 16443662517))) (node (node (lf 532497) (lf 1008913529384468508) (lf 532497) (lf 532497)) (node (lf 12953526453) (lf 9297969746852769595420) (lf 12953526453) (lf 12953526453)) (node (lf 761931) (lf 792718756635082774) (lf 761931) (lf 761931)) (node (lf 9445872513900345131228) (lf 8781289767206029213708) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 1335429) (lf 141304359002337) (lf 1153011674090078222) (lf 1335429)) (node (lf 1351717) (lf 864786796906020910) (lf 1351717) (lf 1351717)) (node (lf 1564851) (lf 9371900838335818137628) (lf 1564851) (lf 1564851)) (node (lf 6510321749) (lf 140754333909014) (lf 6510321749) (lf 6510321749))) (node (node (lf 9887580933094851559428) (lf 3326247) (lf 7231916400593078714404) (lf 9887580933094851559428)) (node (lf 26941055082509) (lf 1135023662652096579) (lf 26941055082509) (lf 26941055082509)) (node (lf 1153027620231151792) (lf 9371900848231422787630) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16443580645) (lf 140749300785200) (lf 16443580645) (lf 16443580645))) (node (node (lf 1204243) (lf 3195235) (lf 8781587024572645507120) (lf 1204243)) (node (lf 3288719377) (lf 9297969740255699828752) (lf 3288719377) (lf 3288719377)) (node (lf 876619) (lf 9371954913417183887446) (lf 876619) (lf 876619)) (node (lf 7449960495) (lf 1099005862830047336) (lf 7449960495) (lf 7449960495))) (node (node (lf 1677910037) (lf 1144003925214478352) (lf 9003074085033454960744) (lf 1677910037)) (node (lf 31339772698647) (lf 9371765728147973521432) (lf 31339772698647) (lf 31339772698647)) (node (lf 117112149942421) (lf 140754333827084) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880279) (lf 1044931877552914440) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1409392645) (lf 3293443) (lf 8781587005880947834894) (lf 1409392645)) (node (lf 56628540203047) (lf 900827139937992756) (lf 56628540203047) (lf 56628540203047)) (node (lf 4094074925) (lf 7379508371979579588652) (lf 4094074925) (lf 4094074925)) (node (lf 15101321431) (lf 1062939682415673380) (lf 15101321431) (lf 15101321431))) (node (node (lf 10537246853) (lf 3424567) (lf 8781541981979301953572) (lf 10537246853)) (node (lf 130304007577765) (lf 5756068777307456864272) (lf 130304007577765) (lf 130304007577765)) (node (lf 14295834821) (lf 7896107282434980642868) (lf 14295834821) (lf 14295834821)) (node (lf 7449927751) (lf 1130538758749208632) (lf 7449927751) (lf 7449927751))) (node (node (lf 83418980840616371656237074) (lf 3195253) (lf 8781713129760258621496) (lf 83418980840616371656237074)) (node (lf 864788446912544912) (lf 7896107262643771342864) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15906414733) (lf 96767425511432) (lf 15906414733) (lf 15906414733)) (node (lf 7449976881) (lf 1130538762373087342) (lf 7449976881) (lf 7449976881))) (node (node (lf 3825410057) (lf 963859940656201752) (lf 3825410057) (lf 3825410057)) (node (lf 135801968320663) (lf 9371909843336049639448) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164807) (lf 1071941932995690510) (lf 135804116164807) (lf 135804116164807)) (node (lf 17249001705) (lf 1107993268392067080) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 2617319431) (lf 3195149) (lf 8707754996888236507156) (lf 2617319431)) (node (lf 12416508069) (lf 1144014371850010678) (lf 12416508069) (lf 12416508069)) (node (lf 9298023808193998979228) (lf 7822320301741961707564) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 942181) (lf 936839992360697894) (lf 942181) (lf 942181))) (node (node (lf 95667176464518) (lf 3178821) (lf 7305793449980110340134) (lf 95667176464518)) (node (lf 61026184060943) (lf 7084252365015470014480) (lf 61026184060943) (lf 61026184060943)) (node (lf 1035937878814244998) (lf 9371846809433940754486) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1908841) (lf 1130538759554515012) (lf 1908841) (lf 1908841))) (node (node (lf 117108525670533) (lf 3506557) (lf 8781695121958818873412) (lf 117108525670533)) (node (lf 29140480991253) (lf 6641530511643681980440) (lf 29140480991253) (lf 29140480991253)) (node (lf 1504262754050588686) (lf 134150821412872) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 16443662547) (lf 1062927584632881160) (lf 16443662547) (lf 16443662547))) (node (node (lf 990895282651873428) (lf 864776894858919964) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115288719541) (lf 7084333436405832597532) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510272585) (lf 936833944576983060) (lf 6510272585) (lf 6510272585)) (node (lf 1007723) (lf 1108013059601661960) (lf 1007723) (lf 1007723)))) (node (node (node (lf 9740205138888510980100) (lf 3490079) (lf 8707745990788493377558) (lf 9740205138888510980100)) (node (lf 3154485291) (lf 954873085252239432) (lf 3154485291) (lf 3154485291)) (node (lf 17114325175) (lf 9371756733043346669614) (lf 17114325175) (lf 17114325175)) (node (lf 1925283) (lf 882802294390292528) (lf 1925283) (lf 1925283))) (node (node (lf 5435957261) (lf 3391829) (lf 7231952435987167510576) (lf 5435957261)) (node (lf 96218744414351) (lf 9371720687753653223440) (lf 96218744414351) (lf 96218744414351)) (node (lf 4899512329) (lf 8265105220901695832128) (lf 4899512329) (lf 4899512329)) (node (lf 16040943787) (lf 140754334302278) (lf 16040943787) (lf 16040943787))) (node (node (lf 84023517546404981246148614) (lf 783715955024183312) (lf 9003074066341757288518) (lf 84023517546404981246148614)) (node (lf 101716973625493) (lf 6715398552731947221016) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839167571) (lf 882790748511567884) (lf 5839167571) (lf 5839167571)) (node (lf 16980549845) (lf 792723697592205320) (lf 16980549845) (lf 16980549845))) (node (node (lf 4362313753) (lf 1144000075715338268) (lf 4362313753) (lf 4362313753)) (node (lf 12953526425) (lf 8264961085922410414108) (lf 12953526425) (lf 12953526425)) (node (lf 1827037) (lf 882790749182656534) (lf 1827037) (lf 1827037)) (node (lf 9335178535360133824700) (lf 1153011673955860492) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1335431) (lf 141304358772929) (lf 7674638246268285353998) (lf 1335431)) (node (lf 10773348927598900822020) (lf 1008901984982138926) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1466539) (lf 9298167905236374257692) (lf 1466539) (lf 1466539)) (node (lf 6241820701) (lf 1130500274499485732) (lf 6241820701) (lf 6241820701))) (node (node (lf 95117487743115) (lf 3457325) (lf 8707655926492527198244) (lf 95117487743115)) (node (lf 59926403915789) (lf 1008923970718318659) (lf 59926403915789) (lf 59926403915789)) (node (lf 581699) (lf 9298167915131978907694) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 891813891691561016) (lf 15906676933) (lf 15906676933))) (node (node (lf 12013707411) (lf 3178857) (lf 1153049059767681072) (lf 12013707411)) (node (lf 4362477585) (lf 7822239221555506102288) (lf 4362477585) (lf 4362477585)) (node (lf 14027415749) (lf 85221546491912) (lf 14027415749) (lf 14027415749)) (node (lf 909359) (lf 140753058881640) (lf 909359) (lf 909359))) (node (node (lf 31337759301641) (lf 774708756306296856) (lf 1153056760107286632) (lf 31337759301641)) (node (lf 65424633258007) (lf 8265006119719660945432) (lf 65424633258007) (lf 65424633258007)) (node (lf 990909030104334484) (lf 1130493675953225742) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17114783927) (lf 882806686598234120) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 8781713106670514438158) (lf 4630683653)) (node (lf 10847144912192639614982) (lf 1008905279020490804) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8389107757) (lf 9371756731943835041836) (lf 8389107757) (lf 8389107757)) (node (lf 1843297) (lf 1098968479434702884) (lf 1843297) (lf 1843297))) (node (node (lf 1171471) (lf 3309881) (lf 8781587017975575740452) (lf 1171471)) (node (lf 130304812884133) (lf 6715299469142098378768) (lf 130304812884133) (lf 130304812884133)) (node (lf 14295801989) (lf 9298167918430513791028) (lf 14295801989) (lf 14295801989)) (node (lf 6912794663) (lf 1130512371275055172) (lf 6912794663) (lf 6912794663))) (node (node (lf 99516071190675) (lf 3252619) (lf 1153055657374416952) (lf 99516071190675)) (node (lf 3691405331) (lf 7896161305839299887120) (lf 3691405331) (lf 3691405331)) (node (lf 1062970472298791052) (lf 107762541953032) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 7315726417) (lf 140753864188020) (lf 7315726417) (lf 7315726417))) (node (node (lf 101165338640532) (lf 1134996726496591896) (lf 101165338640532) (lf 101165338640532)) (node (lf 9076626847213796245654) (lf 6420241642551826022428) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122609976533143) (lf 140747891392526) (lf 122609976533143) (lf 122609976533143)) (node (lf 17248985273) (lf 1062958370958917640) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 2617434119) (lf 3424531) (lf 9003074038853966594068) (lf 2617434119)) (node (lf 15637880999) (lf 954868679756505152) (lf 15637880999) (lf 15637880999)) (node (lf 532543) (lf 8265096202707324796972) (lf 532543) (lf 532543)) (node (lf 843843) (lf 1062940781927301158) (lf 843843) (lf 843843))) (node (node (lf 1140973581) (lf 3342661) (lf 8560181054193896308774) (lf 1140973581)) (node (lf 91276186993368266130636814) (lf 8264843985735028801552) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 4899528773) (lf 9298167919530025418806) (lf 4899528773) (lf 4899528773)) (node (lf 15638257865) (lf 1130517868967493702) (lf 15638257865) (lf 15638257865))) (node (node (lf 7822230220957885309074) (lf 3408255) (lf 1153051260133146692) (lf 7822230220957885309074)) (node (lf 64325255864357) (lf 7822122132363240767512) (lf 64325255864357) (lf 64325255864357)) (node (lf 663625) (lf 17181138952) (lf 663625) (lf 663625)) (node (lf 2007157) (lf 675621309442588680) (lf 2007157) (lf 2007157))) (node (node (lf 157234323701774) (lf 900827138327379996) (lf 157234323701774) (lf 157234323701774)) (node (lf 12953526455) (lf 8264925057125391384604) (lf 12953526455) (lf 12953526455)) (node (lf 6510256153) (lf 1062934734143586324) (lf 6510256153) (lf 6510256153)) (node (lf 2056427) (lf 1108015258624950280) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1138699) (lf 3277089) (lf 8560226081394077073430) (lf 1138699)) (node (lf 11745468587) (lf 1008916278633300040) (lf 11745468587) (lf 11745468587)) (node (lf 4362575929) (lf 8264961095818015064110) (lf 4362575929) (lf 4362575929)) (node (lf 1876069) (lf 936845489918836784) (lf 1876069) (lf 1876069))) (node (node (lf 44533509398537) (lf 3178841) (lf 9076626843361478115376) (lf 44533509398537)) (node (lf 7010555477762724118670) (lf 7379481334988652527632) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 57729796874249) (lf 9371954901322555981888) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693613) (lf 1130533262801600592) (lf 7315693613) (lf 7315693613))) (node (node (lf 118207768879239) (lf 819744752043212816) (lf 1153052359779008582) (lf 118207768879239)) (node (lf 134702859460773) (lf 8264925054926368129048) (lf 134702859460773) (lf 134702859460773)) (node (lf 16309215443) (lf 936833944040112140) (lf 16309215443) (lf 16309215443)) (node (lf 16443416757) (lf 936838887815544840) (lf 16443416757) (lf 16443416757))) (node (node (lf 4362280977) (lf 864785697394393132) (lf 4362280977) (lf 4362280977)) (node (lf 499763) (lf 7822284264148849655836) (lf 499763) (lf 499763)) (node (lf 1810587) (lf 936833944711200790) (lf 1810587) (lf 1810587)) (node (lf 1720444884832075838) (lf 1153018271025725452) (lf 1720444884832075838) (lf 1720444884832075838)))))) (node (node (node (node (node (lf 90119) (lf 140204310388959) (lf 1153049057351761932) (lf 90119)) (node (lf 1335331) (lf 1008900880973979692) (lf 1335331) (lf 1335331)) (node (lf 1007659) (lf 7822320292945868685340) (lf 1007659) (lf 1007659)) (node (lf 1728715) (lf 1071941933532561430) (lf 1728715) (lf 1728715))) (node (node (lf 11476787339) (lf 3309861) (lf 1153049058022850582) (lf 11476787339)) (node (lf 8633859947400709554314) (lf 1144024264971190339) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 106115557171377) (lf 8265006131814288850990) (lf 106115557171377) (lf 106115557171377)) (node (lf 7852630117) (lf 1130533260654116912) (lf 7852630117) (lf 7852630117))) (node (node (lf 114910844559501) (lf 3359067) (lf 8781532981377116962864) (lf 114910844559501)) (node (lf 8781505959233624260750) (lf 9371729694952907980816) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128107132035269) (lf 9298122893429356281928) (lf 128107132035269) (lf 128107132035269)) (node (lf 16980484325) (lf 1130538760359821392) (lf 16980484325) (lf 16980484325))) (node (node (lf 7896026202252887867526) (lf 954842291477438480) (lf 9076843033735778336848) (lf 7896026202252887867526)) (node (lf 9002857885867424759956) (lf 7822230218754297856024) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5704933445) (lf 1071941932861472780) (lf 5704933445) (lf 5704933445)) (node (lf 2023543) (lf 1062940778772611080) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1335443) (lf 1157564759124213952) (lf 1153022669206519822) (lf 1335443)) (node (lf 15369412773) (lf 1144009973803499566) (lf 15369412773) (lf 15369412773)) (node (lf 2056347) (lf 7084333445201925619756) (lf 2056347) (lf 2056347)) (node (lf 15101304989) (lf 1130511269615927332) (lf 15101304989) (lf 15101304989))) (node (node (lf 86321394720901) (lf 3522863) (lf 7674674287159932289060) (lf 86321394720901)) (node (lf 90673421238059478307602444) (lf 1135030262339436640) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1663171) (lf 9297978767246163886132) (lf 1663171) (lf 1663171)) (node (lf 9003074085041038983332) (lf 1062950677531951160) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 15944596496403) (lf 3391851) (lf 1153052358302613552) (lf 15944596496403)) (node (lf 12953460911) (lf 7379562399781945344016) (lf 12953460911) (lf 12953460911)) (node (lf 14832771269) (lf 137998641561608) (lf 14832771269) (lf 14832771269)) (node (lf 1144045712696983726) (lf 1130537662727225452) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 204821) (lf 864774695835664408) (lf 1153055660864077932) (lf 204821)) (node (lf 93696104730988573316399126) (lf 8265042148516679974936) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1761367) (lf 882790748645785614) (lf 1761367) (lf 1761367)) (node (lf 140204310421687) (lf 140749836845064) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 11074183301) (lf 3211529) (lf 7674521155976508391444) (lf 11074183301)) (node (lf 12282290311) (lf 900819991971561526) (lf 12282290311) (lf 12282290311)) (node (lf 16980123837) (lf 9371765739143089799212) (lf 16980123837) (lf 16980123837)) (node (lf 1153045214564942032) (lf 792724804284579878) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 385039) (lf 3522875) (lf 1153049058962374692) (lf 385039)) (node (lf 8707709976289488486540) (lf 8264825971336519286800) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 4899528711) (lf 8265006136212335362102) (lf 4899528711) (lf 4899528711)) (node (lf 16577847527) (lf 1062957274601717828) (lf 16577847527) (lf 16577847527))) (node (node (lf 86321931657349) (lf 3187075) (lf 9002902928456405270596) (lf 86321931657349)) (node (lf 12282388627) (lf 9298122862643030704144) (lf 12282388627) (lf 12282388627)) (node (lf 5436399631) (lf 138002668584968) (lf 5436399631) (lf 5436399631)) (node (lf 1657385143260479536) (lf 936825693675814920) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 1269899) (lf 774704902311346204) (lf 1269899) (lf 1269899)) (node (lf 31339772813337) (lf 7822194192156302082076) (lf 31339772813337) (lf 31339772813337)) (node (lf 1108007568553951382) (lf 792718756500865044) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140753999134904) (lf 1044949469739221000) (lf 140753999134904) (lf 140753999134904)))) (node (node (node (lf 13355835527) (lf 3326231) (lf 7674638250666331865110) (lf 13355835527)) (node (lf 101166882275492) (lf 1008911880586788928) (lf 101166882275492) (lf 101166882275492)) (node (lf 516143) (lf 9371954890327439704108) (lf 516143) (lf 516143)) (node (lf 1876131) (lf 1130537658029604902) (lf 1876131) (lf 1876131))) (node (node (lf 44531361898505) (lf 3342663) (lf 1153035864956862502) (lf 44531361898505)) (node (lf 91277957943849737030778894) (lf 6715389541134645952528) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7047028807) (lf 8265042170506912530496) (lf 7047028807) (lf 7047028807)) (node (lf 1908937) (lf 1071965573368102982) (lf 1908937) (lf 1908937))) (node (node (lf 47830433718291) (lf 138549404860483) (lf 8781587036667273412678) (lf 47830433718291)) (node (lf 93091568025196665124454420) (lf 6420241640352802766872) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5436416017) (lf 698140415009931276) (lf 5436416017) (lf 5436416017)) (node (lf 13724904574675183108148) (lf 747680004065902600) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 204817) (lf 1008892084880695324) (lf 204817) (lf 204817)) (node (lf 12416639129) (lf 7822230220953321111580) (lf 12416639129) (lf 12416639129)) (node (lf 1549291054145536024) (lf 140754333892628) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 14020088513050138345532) (lf 6493893502061884063756) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 1106053) (lf 9445881521099197104318) (lf 7674521152677973508110) (lf 1106053)) (node (lf 1368227) (lf 1144008871808360492) (lf 1368227) (lf 1368227)) (node (lf 1548459) (lf 9371846795140289593372) (lf 1548459) (lf 1548459)) (node (lf 1663131) (lf 1107970730551590934) (lf 1663131) (lf 1663131))) (node (node (lf 24740152582155) (lf 3227943) (lf 6494001601647080685604) (lf 24740152582155)) (node (lf 59926403964965) (lf 1008922875703066708) (lf 59926403964965) (lf 59926403964965)) (node (lf 869299194305118384) (lf 8265042160611307880494) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7852564517) (lf 1130537658700693552) (lf 7852564517) (lf 7852564517))) (node (node (lf 936845489248256140) (lf 3318163) (lf 1153030368069730352) (lf 936845489248256140)) (node (lf 3288719405) (lf 7822230214356251344912) (lf 3288719405) (lf 3288719405)) (node (lf 127557309112518) (lf 9372081006510169096264) (lf 127557309112518) (lf 127557309112518)) (node (lf 1135037413930598572) (lf 1130533264412213352) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1677910037) (lf 1008885487811190800) (lf 9076861048134287851600) (lf 1677910037)) (node (lf 1499191) (lf 7379517368183718068248) (lf 1499191) (lf 1499191)) (node (lf 7852433429) (lf 1107970729880502284) (lf 7852433429) (lf 7852433429)) (node (lf 13798732086116386390102) (lf 882802288551657480) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 8781541969884674048014) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 864790095440904244) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362575917) (lf 8264925065921484406828) (lf 4362575917) (lf 4362575917)) (node (lf 2072797) (lf 1130517866685792292) (lf 2072797) (lf 2072797))) (node (node (lf 10537279629) (lf 3424565) (lf 1153029267752779812) (lf 10537279629)) (node (lf 130303739125901) (lf 1144037463741677664) (lf 130303739125901) (lf 130303739125901)) (node (lf 11953940559313576148996) (lf 8265006135112823734324) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047274567) (lf 1130534360702631992) (lf 7047274567) (lf 7047274567))) (node (node (lf 46732801155093) (lf 3408241) (lf 8781541992974418231352) (lf 46732801155093)) (node (lf 11879686289) (lf 9298023783451228373008) (lf 11879686289) (lf 11879686289)) (node (lf 15906513037) (lf 137999715434504) (lf 15906513037) (lf 15906513037)) (node (lf 1144045712696983726) (lf 140754334613612) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3825410057) (lf 954852741401444376) (lf 3825410057) (lf 3825410057)) (node (lf 135801968418983) (lf 9371900836136794882072) (lf 135801968418983) (lf 135801968418983)) (node (lf 7986667543) (lf 1044920335231418382) (lf 7986667543) (lf 7986667543)) (node (lf 17249001717) (lf 1062957271447273480) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 1105927) (lf 3326217) (lf 1153018271562596372) (lf 1105927)) (node (lf 127005875298439) (lf 1008906378532118582) (lf 127005875298439) (lf 127005875298439)) (node (lf 12684992669) (lf 8265006130714777223212) (lf 12684992669) (lf 12684992669)) (node (lf 140752589668560) (lf 1130511269750145062) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 79174434898054) (lf 3473729) (lf 1153051257985663012) (lf 79174434898054)) (node (lf 26941189349415) (lf 6420169578360718196752) (lf 26941189349415) (lf 26941189349415)) (node (lf 127008023044231) (lf 7896107283534492270646) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577781927) (lf 1098986071620747332) (lf 16577781927) (lf 16577781927))) (node (node (lf 117108257235077) (lf 3416479) (lf 9002947964452679057476) (lf 117108257235077)) (node (lf 1482805) (lf 9372080975723843518480) (lf 1482805) (lf 1482805)) (node (lf 7449665551) (lf 138004547862536) (lf 7449665551) (lf 7449665551)) (node (lf 7986913395) (lf 792711602964119560) (lf 7986913395) (lf 7986913395))) (node (node (lf 103914386137229) (lf 819744752848519196) (lf 103914386137229) (lf 103914386137229)) (node (lf 1405154423445291032) (lf 9371720694350722990108) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 6510272597) (lf 882790749048438804) (lf 6510272597) (lf 6510272597)) (node (lf 1024123) (lf 140751447654408) (lf 1024123) (lf 1024123)))) (node (node (node (lf 891803995751956615) (lf 3408159) (lf 7674674279463350894614) (lf 891803995751956615)) (node (lf 127555698294950) (lf 1135012667535679552) (lf 127555698294950) (lf 127555698294950)) (node (lf 12953575599) (lf 7822230230848925761582) (lf 12953575599) (lf 12953575599)) (node (lf 1892515) (lf 140754334040102) (lf 1892515) (lf 1892515))) (node (node (lf 26939175837705) (lf 3490127) (lf 9076861025044543668262) (lf 26939175837705)) (node (lf 131403519221927) (lf 7895981161854204739600) (lf 131403519221927) (lf 131403519221927)) (node (lf 57729796874309) (lf 8265096213702441074752) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040960235) (lf 1107994370387132486) (lf 16040960235) (lf 16040960235))) (node (node (lf 3691175955) (lf 702640711203520528) (lf 8781695123058330501190) (lf 3691175955)) (node (lf 134702322573477) (lf 7895981166252251250712) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709085524113) (lf 792718755963994124) (lf 123709085524113) (lf 123709085524113)) (node (lf 139104664576181) (lf 1062931982679457800) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 794641) (lf 1134996726765027356) (lf 794641) (lf 794641)) (node (lf 12416622745) (lf 9371756723147742019612) (lf 12416622745) (lf 12416622745)) (node (lf 680011) (lf 792716006044074006) (lf 680011) (lf 680011)) (node (lf 9445872513900345131196) (lf 1153003977374351372) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 1597573) (lf 141304359002305) (lf 7674593210272011567118) (lf 1597573)) (node (lf 55528894341157) (lf 878307492130979886) (lf 55528894341157) (lf 55528894341157)) (node (lf 1564843) (lf 8265105201110486532124) (lf 1564843) (lf 1564843)) (node (lf 8389402717) (lf 747687708499165220) (lf 8389402717) (lf 8389402717))) (node (node (lf 9887652990688889487364) (lf 3375405) (lf 7305703376888051138596) (lf 9887652990688889487364)) (node (lf 59926672416805) (lf 1144030864524427348) (lf 59926672416805) (lf 59926672416805)) (node (lf 1153027620231119024) (lf 8265105211006091182126) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15638241477) (lf 140754334122032) (lf 15638241477) (lf 15638241477))) (node (node (lf 1543675923) (lf 3260771) (lf 1153035865627951152) (lf 1543675923)) (node (lf 35737416605713) (lf 9371756716550672252944) (lf 35737416605713) (lf 35737416605713)) (node (lf 614411) (lf 9372081014206750490710) (lf 614411) (lf 614411)) (node (lf 7449927727) (lf 1130537662458789992) (lf 7449927727) (lf 7449927727))) (node (node (lf 1677910025) (lf 1143993478645571600) (lf 9076861061328427384936) (lf 1677910025)) (node (lf 65424767508519) (lf 7379562404179991855128) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510330671253) (lf 698139315632504846) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880247) (lf 1062946276330831880) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 2483134469) (lf 3350935) (lf 9076734911060837531662) (lf 2483134469)) (node (lf 10846928735012479320070) (lf 954862087988478004) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4094074909) (lf 7822230229749414133804) (lf 4094074909) (lf 4094074909)) (node (lf 17114603743) (lf 1130533259848810532) (lf 17114603743) (lf 17114603743))) (node (node (lf 11610988677) (lf 3178809) (lf 1153030367264423972) (lf 11610988677)) (node (lf 103915728511117) (lf 6346364587667236257808) (lf 103915728511117) (lf 103915728511117)) (node (lf 15369576645) (lf 8265042163909842763828) (lf 15369576645) (lf 15369576645)) (node (lf 7449927719) (lf 140749837656120) (lf 7449927719) (lf 7449927719))) (node (node (lf 83418980840614172431630340) (lf 3277173) (lf 9076861034940148318264) (lf 83418980840614172431630340)) (node (lf 1466419) (lf 8265042144118633463824) (lf 1466419) (lf 1466419)) (node (lf 1062970472298791108) (lf 138000520839176) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 7449944145) (lf 140753461534830) (lf 7449944145) (lf 7449944145))) (node (node (lf 101715094462613) (lf 963853888912908312) (lf 101715094462613) (lf 101715094462613)) (node (lf 7010591510958326464662) (lf 9298167903037351002136) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 118211661586583) (lf 1130534357884059662) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249001657) (lf 140750642249736) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 4764803079) (lf 3244301) (lf 1153030366190682132) (lf 4764803079)) (node (lf 15637733541) (lf 900825489529700416) (lf 15637733541) (lf 15637733541)) (node (lf 1564735) (lf 7896107278036934131756) (lf 1564735) (lf 1564735)) (node (lf 827459) (lf 1130517866820010022) (lf 827459) (lf 827459))) (node (node (lf 95667109314694) (lf 3195205) (lf 8707745999584586399782) (lf 95667109314694)) (node (lf 25841409253391) (lf 7379400270195359711248) (lf 25841409253391) (lf 25841409253391)) (node (lf 8486466154191170060422) (lf 9371900852629469298742) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274569) (lf 140750642962500) (lf 7047274569) (lf 7047274569))) (node (node (lf 117110136348821) (lf 3539325) (lf 1153049061109858372) (lf 117110136348821)) (node (lf 64324987412517) (lf 6715317487938654404632) (lf 64324987412517) (lf 64324987412517)) (node (lf 1504262754050555918) (lf 138005084798984) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 16443662515) (lf 1071934784021839880) (lf 16443662515) (lf 16443662515))) (node (node (lf 990895282651873420) (lf 878307490923020316) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12416639157) (lf 7379481341585722294300) (lf 12416639157) (lf 12416639157)) (node (lf 6510272537) (lf 1130517865612050452) (lf 6510272537) (lf 6510272537)) (node (lf 2072827) (lf 140753058463752) (lf 2072827) (lf 2072827)))) (node (node (node (lf 9740205143286557491204) (lf 3522847) (lf 1153029266813255702) (lf 9740205143286557491204)) (node (lf 7181017131) (lf 963880282359513160) (lf 7181017131) (lf 7181017131)) (node (lf 17114325167) (lf 7084369475098456277038) (lf 17114325167) (lf 17114325167)) (node (lf 1990851) (lf 1130511270421233712) (lf 1990851) (lf 1990851))) (node (node (lf 44533509398541) (lf 3424597) (lf 7305739412282139934768) (lf 44533509398541)) (node (lf 105015105872015) (lf 6641611572038928285712) (lf 105015105872015) (lf 105015105872015)) (node (lf 57729259970569) (lf 9298122889031309770816) (lf 57729259970569) (lf 57729259970569)) (node (lf 9224444023324234301610) (lf 1044949473161969744) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 100615582834835) (lf 878297594512916496) (lf 9076861042636729712710) (lf 100615582834835)) (node (lf 134702591025317) (lf 7084333434206809341976) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430150867) (lf 1130511268005314572) (lf 14430150867) (lf 14430150867)) (node (lf 16980549813) (lf 828752495148040200) (lf 16980549813) (lf 16980549813))) (node (node (lf 6509797401) (lf 783720904101576748) (lf 6509797401) (lf 6509797401)) (node (lf 1581241) (lf 9297978754052024352796) (lf 1581241) (lf 1581241)) (node (lf 1810643) (lf 1130511268676403222) (lf 1810643) (lf 1810643)) (node (lf 2089087) (lf 1153012773467504652) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1597575) (lf 17249050849) (lf 8781442890692871716878) (lf 1597575)) (node (lf 12148121765) (lf 1008901980485607470) (lf 12148121765) (lf 12148121765)) (node (lf 1466523) (lf 9371954881531346681884) (lf 1466523) (lf 1466523)) (node (lf 8389369885) (lf 828752501791981604) (lf 8389369885) (lf 8389369885))) (node (node (lf 9731940491) (lf 3359023) (lf 8781442902787499622436) (lf 9731940491)) (node (lf 90671650296583557193433100) (lf 1008923977362178134) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 614467) (lf 9371954891426951331886) (lf 614467) (lf 614467)) (node (lf 15906676901) (lf 1130512370469748792) (lf 15906676901) (lf 15906676901))) (node (node (lf 14161191059) (lf 3211625) (lf 8781713125362212110384) (lf 14161191059)) (node (lf 11215908654132681342992) (lf 7896026197850478526480) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14027415693) (lf 137998104625160) (lf 14027415693) (lf 14027415693)) (node (lf 8523735087) (lf 140754334580840) (lf 8523735087) (lf 8523735087))) (node (node (lf 1677910025) (lf 783715955561054232) (lf 9003083094431732973676) (lf 1677910025)) (node (lf 34638307581975) (lf 9298023787849274884120) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098999269653364884) (lf 747682759824424974) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577781975) (lf 891813885987192840) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 4630814725) (lf 3514795) (lf 9076861011850404134926) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 1008913530995081268) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8389107741) (lf 7084369473998944649260) (lf 8389107741) (lf 8389107741)) (node (lf 794717) (lf 1130537657895387172) (lf 794717) (lf 794717))) (node (node (lf 3154255887) (lf 3359035) (lf 9002947946860493013028) (lf 3154255887)) (node (lf 130303739076749) (lf 7084234350616960499728) (lf 130303739076749) (lf 130303739076749)) (node (lf 8412670170696942895236) (lf 9371954894725486215220) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040927463) (lf 936856485035114564) (lf 16040927463) (lf 16040927463))) (node (node (lf 117108257235091) (lf 3277175) (lf 7674737355146901635140) (lf 117108257235091)) (node (lf 7717969971) (lf 8265096187314162008080) (lf 7717969971) (lf 7717969971)) (node (lf 1062970471896088716) (lf 138001863180296) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7315726385) (lf 140754334679156) (lf 7315726385) (lf 7315726385))) (node (node (lf 12349284502) (lf 1134990677303123992) (lf 12349284502) (lf 12349284502)) (node (lf 9076653869361651826838) (lf 6641602571436743295004) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653068439) (lf 140754333843470) (lf 135804653068439) (lf 135804653068439)) (node (lf 16443580601) (lf 1071965570347876360) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 4764917767) (lf 3195157) (lf 9076861015148939018260) (lf 4764917767)) (node (lf 12416589989) (lf 954870336271843392) (lf 12416589989) (lf 12416589989)) (node (lf 8523358271) (lf 9371900847131911159852) (lf 8523358271) (lf 8523358271)) (node (lf 106994141370981130044981282) (lf 1130533259983028262) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 26939175854093) (lf 3162439) (lf 8707755006783841157158) (lf 26939175854093)) (node (lf 91277957943850287122169894) (lf 9297861653864642740240) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 57729259987013) (lf 9371954895824997842998) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908967) (lf 1044943975603830854) (lf 1908967) (lf 1908967))) (node (node (lf 7822230218758660702340) (lf 3441023) (lf 1153052359644790852) (lf 7822230218758660702340)) (node (lf 64325255864341) (lf 7895909108658213191704) (lf 64325255864341) (lf 64325255864341)) (node (lf 5436416017) (lf 17181925384) (lf 5436416017) (lf 5436416017)) (node (lf 68727329415253) (lf 828743699054886920) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 237593) (lf 954852741669879836) (lf 237593) (lf 237593)) (node (lf 106115288719513) (lf 9297942725255005323292) (lf 106115288719513) (lf 106115288719513)) (node (lf 5704851481) (lf 1071941933398343700) (lf 5704851481) (lf 5704851481)) (node (lf 2072701) (lf 140753326931976) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1006739467) (lf 3178789) (lf 8781587010278994346006) (lf 1006739467)) (node (lf 11611234443) (lf 1008916280780783688) (lf 11611234443) (lf 11611234443)) (node (lf 4362543153) (lf 9297978763947629002798) (lf 4362543153) (lf 4362543153)) (node (lf 7315726437) (lf 1130517867491098672) (lf 7315726437) (lf 7315726437))) (node (node (lf 82209907429028706310520840) (lf 3211609) (lf 1153022671488221232) (lf 82209907429028706310520840)) (node (lf 8781505959783715651750) (lf 7822203192758487072784) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7047028745) (lf 9372081002112122585152) (lf 7047028745) (lf 7047028745)) (node (lf 8389500973) (lf 1071971070926241872) (lf 8389500973) (lf 8389500973))) (node (node (lf 118209782161559) (lf 864780748316999696) (lf 1153055658313941062) (lf 118209782161559)) (node (lf 134702859460757) (lf 9297942723055982067736) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430134419) (lf 1044920335097200652) (lf 14430134419) (lf 14430134419)) (node (lf 139104664461525) (lf 1098968476816801800) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 6509764625) (lf 900814494413422636) (lf 6509764625) (lf 6509764625)) (node (lf 499755) (lf 7896071240443822080028) (lf 499755) (lf 499755)) (node (lf 1827027) (lf 1044920335768289302) (lf 1827027) (lf 1827027)) (node (lf 14093884496544902529086) (lf 1153022669072302092) (lf 14093884496544902529086) (lf 14093884496544902529086)))))))
set_option maxRecDepth 524288 in
private def p43091 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x227299ec1d30236479299dc6af0db54ce686187af217d4cde13a82e2a66b1a9411753338b2a1842998c719265f158c18d8838a65b0b8c4a6c94d129e2282995c08301754ca60f381ed13494c9e23983b6a64b046c0c1531f8ac64c7a991d1ff00514c8644580c304754c7e061871d20694c763ec80d4a3a30b8c3e891d083af070c0eb53159192249244cd3151131075e31881d68437082401b829d04354c6e08d815ea633020c06653178e32449a88ac1e716e1444e88991150e624442967c409259e252a98ac94f12b94c1e0a19306a627083c988c6cf04a14c3e412864ea54311bc950530987ee125a328c1ef2611193e32885f50c9d4c364b288c78812234c463530b92be22d64a288b4a613079c0f08b60a60f18b48d8530583de079c0f68b9ca607070c0eb530187ee123a97fc80525fb11bc39352fb83da079c0f08b5883e707bc0f952f98af21d6a49ac94912694bde04180cea5eb200439252f3842209fc01452f1872e08f2977c46f091d4bb600e867aa5d7127403084c8a5d3221449bc92b126d4b9e1a08428a5cb104421182c0a5c7083c365867aa1bb015402b90dca5c308f496fc72b10894b7640180d4a5b701d4440c881127b252442348a9927a22a296cc72b12394b5e03a92d591be251c42248f7928a23da8e5c7cf23954b4e33d87db0eb21842968c049097d4b3e4ad88bea59b116c24052cb88661f8a964c49b095d4b1e4a388dea58b17f43078538a587001c04b52c18412086a95fcbfb03d22d6a3f1c7cf0fc54af607680fb01f23fe295dc1e3157d4ae617e87288fc31f3c3f052b784861ca295ac7cf08721f8a958c7db25614ace24d868309de12ba958c7550c214abe1ad868500760872956c68309e61b6a955c3cf2553222c4a388b6a54f046c0ad52a58c5212d429c52a38fb218e43d5880c8fe718dc3f952a184fa0c8c181529f8fae18ac3ba87f48fe71f6440e8471101d07ce0f98b6103f22e720f9c1f303fa300224cc62f0fe5058e3eb87f10fe61d4c34d867a82bb05740098162892f12642058496905f008400d80ce905b0034417882c89b301ac26c529d8fb21e4c40685ff0eb54a6e191920689b312942e086cd09b14a6623b8810a52f01ec2f2927110954a56342821aa52711d440552918b0a12fa947c7910caa1b6a939c009000249ca946c4a50a0a1b0c26b528b86820ee2944c04902bd0df6024859902bd0ac6350804b05620df41175287a4f222e2480c021030520ce41989010bc94a161448334a507046c0c348118fb2204245dc92b11754a06251820d009600a293fc5770c2149f6281888890bf252442f527b9b6e36d430848db921e236a93cc949110149de2d385e4a4eb1414444c6c324d920de41b88888117071c04552738d061b6c91484b0a4e324ac480526f894a134a936c4a509a949ae36882fea4c31294930526986de1a8c3ab8784a4cf08840145265907a21ca8ebc02103011ff63e887190aae1ff4476d1d711d9498e3778724a4c31b4426a525f841e094292ec11b0301496e2b4864890d7189c4355259889e075292bc155028600a292ac13f029e00a20eac62d03a9494e314859ca4a3051c014524f8d9a493625284d8a4970fd4221832d091d492625292478da2136291cc1c32471491610786d104a1490e2228494a483206440d881319f5236646c8857927a215a91fc62d0296169291bc1c3246d23a64ad88e890c324ac430523d8fae1fca91dc94911ad20f641e88ec91f7253c44c48f9922223ea41dc83b11f148960e19224a47318c491bc44503ad48d646d890f110d48ce22191fca4631b9c288522f91ae252447f51b38c6246ca912c633244948b61fb922b8dce1f2a405c7d9101548a646b8949123d489e0e380cea44b114c0eb5223a42e4886377870ea43f0c9c902495992b21d2290ec8af128a254290dc27d05fd486633586710e49485e33086630e49485638c920924271d2c4acc95912b624b2908c7d10e32483e8f586ff12a61d24498c83d126147ae21d91eaa41b470c4a5520b83c22cea904c7d10e321fe2903c443091d48161fa848ea4070fac8dd5201816a075a8ffc211042610a28fec27d058d47ee445894711a947e628d8610a3ef1f5c228870d0fe9477e3e791dea3c711648f14869929e21a28fac843090147ce10f8449058122b64a788aca3e3129c2548610a39347243a651ef80d613528f6c6ff054947ae30f86ff0fcd47a613e8449085146fe18c831d15d5210e8e388cc90731f3c21e86ff0e9224b44978843107223a44a691bea3cf112c0a491b0a3cb075c0e9844b02bd478e19c83a4a3c30f8c0df51df8c3e1f928eec1510381476e35084be8e5b21fc395c9471115035639586690e59034e069801901a94766465848091a32594240884190822342453c841114d244e3e887fc905720ac489865ea3a347443fe51d7926625828eac3e323a705ec0df51d192c2228e49988a2913f256c44f51cf823600a28e6c5770b3d472e3a487e7239324bc8e3c94f129921b64ad886ca38b258c43ac91110e9470e4ad8958a38325644b08843107a252c47691bf8fce17b42aa51bd87d246ee220848ea373112c1c251b788920b0a8dac95912b6232a8d9c1c3017221ae22781d6907f20fc43541d58386052c0ea51b1838607528d7c3130e3a1d2a8d6c5190a6d46ae37b84230c21) (q (ReplayFast.packedGroup 6 0x13d48568697097e18a426885b50b761e5430885190cf513469d584a52172073c26d84d0a75f015435d93aea79f4eac0e784db111242e29e4d0b927561b0c25281cf09b613529dec4a509ab01b426a53bb83520d7c45f53aba162073c2748f7c917f0e5c955807a90cb008406b46b992b622fc204423f90ca24ac42541cfa172073c02786b900da01ac033909120c63df4809820b27561ee43df90c1217e067c1d086bb0b5e1d3c3c8893f128624ac46488911096219c11f8175000602fc03953ab80da4244105806720263df40359063009e429c0ce8395275608dc4458947108a038c03c53ab80ce031c80944d18d8613429d4c6e50cf51ae685c81cf27561ae29cec20b27394e6607c80788d73429c858804f1efa4ea40da86b921224a5c83180632026038c85886bd1efa12740278079109e2134464890f11ce224c26493a10b4e0e3c0c252978b5a4a5a35cd0a71efa01a403290632026038c8588f7d0d724e629d4d0a7216206fc03493a8a77319c43945297893a4a5a35cc3990d714a5e35e9297276f0e549d041cf839e3df29d7c07b0e9e4eb63c893bd112916963d183bc8b4316842fb85a4a643018499053a9a1224e6435e80610b560e5c9cd88e5121e25043c8874f276d4e3e3da8496a7131e8c2e45323894612fa94bd38f099149de31681d290c7198c39446878c0e18042e14659881e0bf2175c94710c5073e85c9297039e0bac25286c30cb206bc85387bf217e1a349d44659839e19643df90bf0d0e1a3485d90ad0a6a3fcc07782652131196685382eb27a61b0c25281cf0cb2194c07c909924ee096c8488077109a243c449807b047a43049d787b109ae42fc281868d2159195e32c86530b970e5411e42eb83624eac85882eb1fe64dbc32b42eba14e42c402b81cf0b96418c07c82b705d5172e2e590c10f6242fc343868d271242ea32bc0ef05d70bac84c45cb8cae195432985b126d60e6447293bb0f210bae0e7865305d6172a990d39b271e01ea175c05701b201dc42289472642404c9e7808327a9073e1759277039e4eb293bc0550b97096c84841cf839e42c49e981af00ee213448788930b96430403d9277212101ee105807aa4ef096c17545cb909e232448288471292235c9e987b1217e49dc9bf93b8839f0bac12d909127aa4f2435e81b500ae03647178e2d01064f649e782f100ee00ac0018033005e172c856904d20c6128c08d81cf26454ebe1cb8395275e43029efc1af00ed4f7646b858d129223fc2f453db86f205729ecc08301b203429ebc11702e94f560768ff2a7a71b0c252803327514f46336866f00514f3e105884d121e224c11d93cd859a03429e5c49d07424dac9d0938fa71e23929e4c0e3202514ce29985230c214f1e2da86108b9706d402a83950b5a05d4432892b0b950bae07c909885530bac1548087050d4f160bf81bea787148430853c18dde4efe39292d18f2619ea1d9c05727350ebe1d783b308511ae60cf86b925a14ef64648942922b252448a865ea777243c4a04939928e24e29dcc69721594b4602b849d0b5a132446f88e3128e24ac422886525a14df6041810101a14b46039800302e949de36192770a0642b424d803326f949de25284d725a249da9dbd0bf0f76430a968c58525a14bc6105805500f71aec978407980f2000403d53b5893600cc25853b38dde1ca29d8c1b725054cae23f83d0a52f42e494b932aa75f17048315297a52e4eb685393ab8f82430a94bc6c3094a06d437286e709ae169c94b8001005600cc03c90ad109e12fc4648585120a179294bc1b5252e161486187bb217e4b462c5858f215a4b4482653a9a15a140c26a493d927a235a9d3c03326fd4e9610586bb074208f2995d32b21714e8e85e854f20254e8610586bd04794b86105819d072a4b8403c539d85a208ea995d39d0f724caa9cfc2cd01ad4cae858805721824e6c46f8947108a4caa9ced0b100ae429c0da8079109e2324473939b27334e64860539b893a1ae42d584c8a7331ed48615397809206f29cacf7d2176036407180f92026426439890bd27270bcc069532184164c829c8c9230db54e3e4878892a71b180429b44af8a6a42b401984aea71719fc85d8683271314d485653878cfe1b6a9c2c6c70f5a19c43975383a58e2472995c1b100f10ade06c802f209a046c01990ad09464dbc0158e2f1c5a03e407190992026020c01482130422073c21482f12631073e15b81cf26554e06169823aa6ff126c346937d8b1612c29bdc6e70a1d172e425807700f203049b780d925ee404a2e4c5c90bfe172a9bcc06d24c14dde2bb85c6a6eb1d4c350867aa6e7163425851db8946476a9b8c05302ea000c03b536387424d8a9b7c031005a3fca9b6c19f0b5a2e929b5c6b90b6213229b4d33b00ae4d9e491936580ee0efe487884c877b0ef420a83bea55f0824957536384164d629b0c2cd01a94d7e009800f03014d760078182a6b7082c11d92df00ed4d66358805d04794d5e25284d0a6ab082c08b8193072a08f40ba935391224d464958864871b019c26a4389871a10341c4534f8c424d3631a8648a697052c316859ea69315a49a0493b8cbe1e3c48a894912754d1e9a28cb1087a30ca9a2c433085a10bc61d41898bf617d423a880c830b062400d8184a5271e749495343823605629a0c6210c914cfe4a9889d9266) (ReplayFast.packedGroup 6 0xd36109834c8b0712a42c147f58fae1fd285fc43f23bd42f636693c88553084415450bb88ea4a8a85cc06d248942c631791f6a15b107420b83b8a14f090406950998aee170a848c34f2685135627984d486fb1a0c11ec6b104160df411e42cb86e210a2162c2c5081e0b2a831c05d04164f949a99358897f13cc25f504d8d9a49b2269c4a50b4e134a809c03d097d3fce01080ba9efb1b249364e2f8512024a716c6cb0e4924961a7815e912b232444a48f58bee170a3c7c5a7030d195632a878e91bf18e494c48d788f60f4a433c5a703092136377867a89ab00f49569229097d12be03d837da5b21b6a0e7cf7d039e13fc12842b7929e23d2128cf7d09aa424402a81cf09aa424435884af06fa3df412890630b6e16f443390ad124a248c487884d03620ada433c1cf03624ce2128cf7d04a2135484881cf0d62067c99c90ad11ae1b6c9c38681217642fc29a936f10ce01da46bcf7d033e247c4918949121e235c426807700f200149ca4867909a243c44993630f66430226ad38b04a112fe24d868326e512be1be85a71efa073c36a90b10a1e127435780570992239446f890f128e248c42293ab27e642fc826933b255a19f485684a3009212fa128c37d0b4e135484c8f7d039e429c0da84af10ce013c02a805300a242448319013041e1b442e082ed218209441c789431192213c03c80d901da4c647f94867a14e12bc7be81b5039e0df443385b70b8216f486086ad267242b44928923121e213415b4925839e38bc71693872176222e29893c290cf429c25781cf0daa219c036826c90cf0df40e790a7095e3df483188672182249436684d52132222c94786ab0d6242f484882ef04a21eac06a488b839e3df483181b5123a248c4a3890f111621342e5807700f24ccc8484925839e1b54470c20f04d912be7be81b5039e0df42d390b1093a1abc02b84c92672239446f90ad121e251c4918845270e01dc85d853526dd0df626a90991efa073c47084af2172430435690c3036e046c923806b04b24ec4848838f0416015411e8895119224941be5247a186073c85c90c10d5a12bc4708f7d0daa42c42878057273616ac4728a7b121e0f9449193b1255a1b6c9d5800f215a19f425f90bea187238426a90991efa096484880551efa42e4860904d039e1ab447093f3109e232486150b9895e23841d690b9209a06dc0c250b991c2135484c8f7d039e1ecc12c90bf21221a0435880550db642e49f944af9efa073c831805327de424425790c10b5e0e8492344afa0c63df40cf88e100a64fbc84893f500f201dc9b78005039e1ac4947891f1292235c25753f5839e1ac4427884d1192243c49288930db64d8c34090c10f6642fa9f7c8e12717135412c9098a6cf12749f7533980664d9c9564121a5621844090858291c3073c36a88e104d9219e2d78866a6674dbc06c84d521323df4071901305da4c62470c8e1249301b4924411f823e1842948c59726654a3e0e793390db523867be90a7036a073c36a90b10a1e015c470906325224304947909127160ade03b8079056e038c0319012a523015c0e786af036a4e6c2d588e511be29ec48789471246211447e86db255a01dc2f2867d215a00ac948528fa1621354947909891c33df485881b50b5a2382433c399033a250c464886692871ab44a153ed8b2212c624d84b0a747082c11e45cb84161ac42e542a98de20aa2470c1cf0d5e12747be80570992237c4a3884511c2252446b807900ee4e56257936ea717082c0e786af109e2134464890f124a224c11d82cd270e42ec38e90bd0d8e4eca988c0db00e94a3e94792f580d2083c1da9310a51f0bb417793a2895f3df40e7938b095e4e52923c6b1041608f444a88c9128724944a1928e90cf213c433937089ab4fb47be92470b4e135485881cf06121b5413592f520c617040d881cf21821ab427f93f51192213c9cc53f5839e430e49290c2a5eb073c27f819f2732073c27f884f1192249497a90c10d5a430e36d868121854bd62d384d521621b4497a5283909a243c45e932a89ab073c27f849d0d5e015c26481b109a90df695686db215a1a0485f837906f9491e94184a5039e0c2436a826b00da491a9f9c02f27e306ac03b50c3a17e1ef486153158daa09c2941c1cf1efa0c2436a90b10a1e4fb41358057039e13fc941904d035613549cd931521814a0e0e784ff27e24db4831806907524a0a9f8c057039e1abc24e84ff031a06dc26a906327df16b426453ed839e1b541848270a6731a0499c538184164e029f5c6b127394fa6033924ca7cf03bc03a53ab8d024cea98ac6cf25eb073c39f87392176430c85e91ef8dde4bd285cd315109d13560e784eb11be251c422939889a324f403b41cfa756073c26d90b90d8612948f784d121721efc85f87b921821d3c26a86bb041601742d783a10f2224fc495889104794f9608b819502e94f8e96f8070a78f16ec9e353e1912a197c464891aa7ab1b0c9e9c4db24d947be8f79062a79f019c97b53c9894a01ac2e084d689ab42e49d586c3094a073c26d84d521214d5602e9354a55318a42cf45b5a5520f42268d3c92122429c9d584a5039e136c85c8f7d00aa4f3c007806b20c60e5426890c10d7616bc27a93af26aa42b485f904d0d2e12fe2cc84be89a34f3c00e800f1efa42e49d586c3094a073c26d8e2f1c5a))) (q (ReplayFast.packedGroup 6 0x1b493a4853a8ee44dca3c8fdd28e244840728051108a214c03a9465201201fca49545fa8be417aa49d465291e4022a48c4f522b5523ea3c8263219a0a5404b54659fba5194a48915aa8f33f740188263219951de7ee9471224203948d09479201251dc019915b036a523c4228079292313ec295918ea91f3f7439594890a9e43bc8bb948d80da49f2a3bd4772341522635b8928a90f0d74a4354799fba468401694778a92153ca3c9477231d52067ee81b500e151e67ee94712242039402891a10a9e51e48bb908b11120674036807121de211435b872b125151e62a7948b22ed51c68d08fdd28f251c4804802d04ca096c89b90ef0d6e520426d9489207e036c16d823b11260efc038854f033a45dc845948b80d62222a44cfdd28b645dca3084fb231d520612d90ef1fba51c4804802d28f203b48d086b71fba01d4422872b290151863619460a8d71adc01680db28d5521e347821ca90b06c403b54838d224b22a40c71d047551fe8d487bb234951f628c86f6a8f71b0c1c65287a50e0f3aa3ccfdd00aa096c87754778a0a45daa3ac0e300e15086a108136a8e706c47ee547184ca44dca3791a104b643bc35b8fdd00aa09848668265226e51cc11d944d059a0b6c8459471207d51ce7ee803111260efc03b807109b650ec8bb8fdd0d860e34071903ea8e3018c9be5285a50a0862a37c1b51fb9518e3479462a8db1adc02a80e728d70b6ca34c07525be08eaa33c5452341519627a8fdca8c71efc8d254618a0a0e32a2fc1ab1fb951760da9136a7db4fb48d2545b89d23f72a2cc7c1235150ee7ee84e509c250eaa2bc1971fb951562a7903ea8a7072c0495451806e0a54960544f807a0d6c10e544d80ba0e549d14803900618eaa25c5f50b8d51260bc8122a88f11bc8de54458bfe1922a21c55b0a75510601f8691287e0d6c46e8837043950fe2c684b0a87b16140af543ba31e50e6295915aa86f1ce48cb54358e724482a11c739284550ce2d684e3099150c63a1918ea85f110c247942d882e0b1aa15d30d0ffd003642b800ca85319042f454278e6e463a419c83311c5509610e90cca8473df48d0542190c22212a0fc39506f950760a4941b8896506631891b0a82f2494890541590fe0872492c2f326f922ce01f84b1043a16144924355908e211493c872b043a4b0411d93a3086a0d5413a8461106222cc1d2454180aa4fca29dc53b0bf215029ddc72b279a47dc01093ba895b00f425653cd8d7a018439593cd0475504e17c86cb24bd50460d083d0a6cf017c9b3540f8ed219eaa06c3df091d0abe2148085855e1bc4042540b88da1242a04c7430e6e427aa03c341070550161a490c2a8070a1433d54018b5e1e42143c6f5010b021414353ff8f6a193a9fec6bf27652366344807f00720a6404b88d925914fee3189374895b163425653f9a4e2238a9b9d39b0b564dca9fbd2190f594fd602e85caa7df0de42cd53dda7ba234a9f5c6c924994f963db90a4a7971a0c36d53c9871e08f29e1d23b123e4ab29ddc38f030d4ede34086daa75f00e495953a18d1a12c29cac5af21454e2e0f281f115ae2c9c9bac44523614dce47192710bcd4dbe1a38122a6db18c40e9536b8ca64b229b4c6010c914d6e32085e6a6b316648ed53538a36022a99ece291c56184299cc05b27d54cd6358823aa18b1d0c39d90c4a66711cc1dc5319813600a297cc95d238e23ba951c825092d21f635f926290b301fc0e58035012a081443e8858a537189c0e952978c6e2064311864ca52b17fc2cf528f973a078c5b0520f8f76125a900c1e1181547c636884d6a3db1b0c26b40c5818a20b28e0c7cf238104868f88120a3d701549ad51e589d64da28f1c1c3267946ae0e191e4a0271f3c90744af8d6212ba45fc055117d256e274936c929f018494b47fd8ac21ff24a4c7dd2355251e21e91ec928b139c9d5493f80a24faa499c397275d24ae02a93ba925301549ce465780ba195a493c4a326e9246e03093ca923312749b5491780c24eda488c2092529243e31892008fd31f3c3f442198412086210ec209043912b624d84ac8967126c259490d878a478a11bc20b046d132624e84c88477082c11d4239841608e23ffc7d10ffd1fee3e887fa8ff31f443fc48ef8f9e47aa3f2c7cf0fc91f9e3e787e691a713cc809487791a621da460c9111181232648888ee909f23244274835921e20d2481c90f1205239648788e48ddb24cc37640819266020242dc93310b504664a28118915f25144574909929e242242ec94f10b920c64a788309187256c46148b192b622c2485c92b127d21f6495887c90ab252442a4829928e20a2376c9290dd9242649386ec8cbf246c32f49079232197a462c9170cbd17ce48585f29187241c2f948c1921a17ca42ec9090be51026461840890a3231420448319182102208cc85d023102064288080801b20c400648299052003241ac835001949de338870ea48f070c93b52458d924d5a8fbc06127410ece27483b2871b12941c651df841a4cd2861c7db25f1086e345821a89331f5c24c50c188de4a6a158c20d056121ae0e1886a82470714091475b8fb61d6a143c211050d20263ec8808901b1f64406480f8fb2203a0e8c1c303a1074e0e181d283b3070c0ec422f841a08ba37bc7dd0ded1fc63eb87f08fdf1f5c3f747ed8fae1fb226bc4a509ad) (q (ReplayFast.packedGroup 6 0x212614491bf08f6417c7ee9459226e06a440190ef005e40fc02880e700e22124454928522420b4418f5285865a46fe82f8fdd28b244dc0d4880321de00bc81f8051237e194c942918f01ce01c4423884524f21cac9ce823b22420b3419a828928a6519c86654539fba417c0179459226e40fc02881a901ce01c4423885505120acc804807f012d4a168df865320be3f74a2c91370352200c877802f207e0144a5b9121250a01dc8f58847059a215493c83350512519c86682b3201201fc06d9452a8cf0d6c10c5285a96e448482f8fdd28b244dc017903f28ce465ca408847108a098493c872b219a50941ad82cd250946fe82f8fdd28b244dc0d4802f207e0144a3a880321de46fc8cb86b120be3f74a2c9137035200bc81f8051108a0efc39589230b96422ca5e91e522ed52f642986c900d64f4c36d51bfa37e463ca5b912120be3f74a2c9137005e40fca408847108a49e439594bf059a5092a40cfdd00a2038ca405425900643bc7ee903f00a2509411d54b7a0be3f74a2c91370352200c877802f207e014407282d1296e01c48cb88450e564e74a12c2370d7a0e548bb908b0a0a522a8dfcfdd20be00bc40190ef28b244dc81f80510352039c03888450e56211c91d94bd232e509489082d1273a08dc35e917709f650fc8ad8503164e099c1e291bf043e2c32a12cfdd09f6516489b880321de3f7482f802f207e01440d480e700e22114395884724f252f48cb94bf059a08dc91d854722ee50fc8ad8503164e09841e29424a97f0cd4130828925824332a5ecfdd20be00bc40190ef28b244dc81f80510352039c03883bf12461ac427e86daa8b33f7482f9459232e52dc890880321de13fc2a086b129770efc49194baa96b52d481f54bb8db652e6342825f2199527e352949ea96f200c8778fdd005e40fc02880e52672224c1df81ab00e152d60718fdca96750fc8ad54af8d1e0d84038947391020872401c803232e51cc12e9136a8e73f740da947291671a444595473a966433481f94732242200ca579196a967200c12b91968eaf1d5c1a654b18082128c2cc802901460582a57cfdd006203940288071295b211c93c9427a90e51fa995d32b226d4fb69f6944f21994fb633e86a50d464fb48ad53bd90a61b2c9de8fdc900740fc7ee947322420394401917700da214c36593d300a2509c8ad803300ea1a0ca55c847295348ec9645427900645dca39912100da508ea1187430a02463a401c6af1fba13aca399121207e03940289427077e248c40192ad22b5200e7ee84eb207e0144a39912101ca509c1df8923100644dc12a90cd0d0a4cea401cfdd28e6448481f805101ca13aca1383bf124625148d286af108a4b1c2a3918f26ce422c26485a7109649c436a83c3036a09c48d488030b0a17a431e852b096a04242b8480380961a844298f2d1e524c8c2b485270a3a200c09054a78b7a4932a13cfdd00ea01e401881b5284e4332a52c68528a1526e2369202a8e751cc12d9196a8e7214c365903f1fba51cca4d93bd89b613ac9de9176a9373f740288253219a00c4a4d54a3806601daa39d47304a64332a39c8530d961a149e7917700da4f4c42982ef1fba1b2c3428031108e49e410e834f04b244dca4391a5279e45dc85c806d109650e693890bb90a63f74926872901aa169c3388663217606d42f2858510261e129e7c3bf12463f748d0c4eb2675214e4299439279e40247ee8923077e51ca429d1a12872214c8cb94a3219a1a1435586daa7234e44988c02d00a24c42a51cfdd234252948778055294621143958853232e1c7499a54a590a6465c8d0873904a64482a51d439279e40247ee947381da51cc03c54a181da01d2a4fc04b264552764229499a58e4d9a0b3c19700ed023e24e820900a600b448f891d124649e496383bf1222132403b807502ce023c416546789fe3f72a1ccfdd10a613fc8cb54358a3a18429e7c853232e3f7427f93cea843508410e53cf90a6465c8d094351fba4f3c028903f00aa43bc02782ed26f94f3ea398853232e4f3c866868528ce46843558fdd00ee4e461df9390a86f03e4890542784aa44da9e7d1a110a6465ca1b903f279e040ca1353cfa87245dca1b93cf207d50dea1b9499224150de8d08853286d52667ee805128ce5264a4dc0e300e952667ee805110a6465c8d088450e56094c87782db2669519e8d08853232e3f74019915b0a56509aa1cd1a12872153c2a2903f0206463aa2ac19100ed50e68d094551fba519c8c794392932020c7ee80572342214c8cb86ab03624d9c03b908b108a018c06893cd21de0bb4a1a5499a8ce463c7ee805711ce213ca428fdd287300cca1c54978b3225148d2547184be51bc89b48539fba51c489080f910a5524e348943e90a73f74429917709d2468442991770d6a3f7402b94712242524c8ad949721de0b4c2a2823b231e224c1df852b00ea00b48045497a926456c8d0885322ee3f7402b947104ae525c2a2918ea92f141c295900922423f74866803100ea211c93c829528a20864347825d234a44dc1ad905f292b01249ac5493a342214c8bb8fdd00ae51c4890803300ea211c422923b0e564e04877825729064332a3bd27d22b5519627d8fdca7031adc9c04853a8e244848d0885328c21cec8c74853a8e244848d08fdd207e214c395948921de15242a7918f22ee) (ReplayFast.packedGroup 6 0x515c12a945ca8af0a6c866947121de09bc8fb838f2762517aa1ccfdd033a05b489b91f704aa43baa1bc09500ca018c877908b02da47daa18cfdd00ea01dca3894368537465c04a80bd10a61c447ee8f2b042a00c4a1c917700ae13ac14d806521de09ac1849457286201daa2bc6850062211c42292790e56244410e9335086a09d4a2c5431812a018ca2b908a85373f748cb943922ee13ac357805700620254a189009291e5244877829b10fe221c39592c7077e47dc264946500ea169c0c6816d01b24eec84554919fba015c275948f2242096489b94750d0a4f3aa47c03101de4b6ca525431842a465c04a885301062494890826b05f203440819430a873085404a885300ce50e48048083124a5204135547f812a020c03388531fba51fc02a90ef29030be406b547fa90a3f72a3bcfdd00a6059aa1cd19710a61b2404a806727a63f74018821528720c2407794a504e209ac4439413077e0ea403a8053211550e642986c9012a019c9e98fdd00624484a1c8887077e5194a37913704b243bc02a94a0a873214c04a9121232e1b2403393d30d0a3f74018821d069e0a6c8778259226e521c8d29439109651d60da946581da01e2a1cc259226e0254429806728260bcc36493d328710a6e8cb8fdd00622444146829b0d0a08744298095017a1c44795805528b2224c1df94a0a8b31ac402a933527460ce4230945385c6509e4518850a82f025403388531fba03c407e94172011509601893ed80aa4ee6a558074a75f18dc40653a180ce3df249ec033036a1346268937e897f00bc9f9893d097d4e460218112a6c30644a4e8076a50b07040c351bf8b224e8281fc03323c9212606c80d2900723949b345a98d621b6a1b7d3610475025640190ef012a456c1b78fdd207e014401994b500ea0efc4918597232e211c91d937f28fd165e35892ac88fb169c9ab4409818e2ae21b7cfdd012a524216cc68500621ac40288847108a49e43958911043a24fc99a93a3067210d416b82d9018b1ae444b82a4812b0254804903f1fba14ac8c780e728ca03147ee8287836201e2062c80321de3f7481f8051108a0efc3958923018a465c35884ff127e0dbc9d1912129720a1c89b40c5909649c404a9009018a012481f88531fba1afc34b852b231e51942a391770a064c8c2c2888926ae01ac2d3908b033e17921b7c3bf1246200c8778fdd02331ac427f86da812b0314024880321de40fc7ee8095232e1ac408c9359234a1a0427f93908233200c8778fdd012a465c358903f09b64c44422872b00a24e8c1df8923050e046489b433d8cd64ee2143c80321de1ac40628049072a422c36d811b0cfa1a1434090cd234a0e042cc822f2366058208cc80321de3f7481f8095232e1ac498888450e5624a4a5d9120812b03147ee828722ee13a440190ef0d7a127481f80db00fe00b4092820b00a23cac9888847108a2154416872b258e025c04a823b23ee4d9c264843b05ae0b6419e85a902321022143c697018a214c35f80490a064c8c2ca82870c0222249ab806b0b8d0a1e06286970092140c991859710a61afc81f8fdd01b601fc016808d00a23cb4794853d252222249ab806b0c7218d484580d50ae2067c166832900e24484423884510aa1caca479425226d031640190ef1fba40fc028905f005e516489b81a9109203640388847018a48ec84582870ca61af43589177232e01aca3b82b1805e13d4a1f4287900643bc7ee9459226e417c017903f00a206a442480d900e22114395939d22420a1c8cb884724f20984a1390cc850f200c8779459226e3f7481f805120be00bc0d4884901b201c4422872b273a448442588bb108e49e495790cd237e456c02586a5250a463c14383d3069e514c11742879fba40fc82f9459226e200c877884900a200bc0d480d900e2211439593a3273a44844239279255e43348df915b250a463c27e86a500960e4411d82d905ae0b341df892310a61c447968f291e561b6c34091a928a6469411782b106de4ebc0468287085211f440288510d7220c444e894b12ba0a7c3f187ff0eee31a29d7d03f20be516489b880321de3f744248051005e06a406c8071108a1cac9ce912102164a167ee802f00a206a406c8071108e21540839009039601fc04a51bf9fba516489b905f005e40fc02881a91092036403883bf124652f2424d05f1fba516489b81a9100643bc017903f00a246fc23d88492902463c0738071108e211491d872b29664e748909475232e09b4942915b275e4fb480454759fba00bc02881a901ce01c442588bb04c251d486654b3a07e3f74028905f005e516489b81a92902463c0738071108e48ec32984fb296e52ca062c8450e56211c105944d072a045c32e80c5046d52de94291971fba417ca2c9137207e06a4a40918f01ce151c8bb850303822b02942cfdd20be00bca2c9137207e01440d49481231e039c038884b1176211c93c8849237e11ec9579285219952067ee903f01c652dc890905f109246fc23d8fdd28b244dc0d4880321de00bc81f805100e2212c1df88bb12465204866928522b609848cb86b1297b13dc9e5528580964a148ef5481909622ec7ee81a928eb0d6c1e953ed908e49e491d8fdd005e51d433e869927da13dc8cb54758086212c45d847b1fba06a41179285869e0f4a424d1bf1092463ca5b832d2241)))) (q (q (ReplayFast.packedGroup 6 0xd34030805f1ecd0d3615d8f8500ba3daa15dc05300aa015c832429b80aa13a435e807725aa1322149c69128a105c6a43835d250d059e02880e500e102560d4944f110201e2040c03f290e48d49bf407d90a6025403e834d274245dc04086bd21de096c12e9121117a38ba040c3552176429c7968853012a0d349d09177053601f405e8fdd1e560e4c84582bb22420aac717825d21de059c104849d108e211493c872b258e4b048fb84c905260a2c1cf839b02e221444168517010138be04a8fdd053642ec7968355214e422c15d912105564024041821510a6099c03294808577214c04a834d274245dc03e825b04ca0aec8779137108a1cac48b439386aa429c7968853012a0d349d09177053601f405e87111e56018c8c78847108a49e439592c1043a22f421a912104b6099449290ef226e40248fb823b06a20a341c99452917b214c04a834d274245dc8c788450e5622f403183552176429c796829b1fba0aac717435586aa417c853834d0d221a3c8ad94952349463e85d82bb231e448215dd0bb1e5a01f413282bb226d463e796829b1fba433607c807486ab429c7968853012a0d349d09177053601f47ee8f2b2176433489b825d21de1af48c7919706aa4fc28cbd0cd226e429ca31807ca31f214c04a834d274245dc03e90cd226e097487786bd21763cb414d93611fb9433685d90a71e5a0a6c03e8fdd035252b403b50bb90a602541a693a128b645da853d0cd10a602541a693a122ee01f412b90ef0d7a098c89b8f2d05363f7427481b52862253c8f5884521160b3439592c723ee13241c785a707993cb64298095069a4e848bb807d1fba00ac0188033005e00b4a3c90cd22b6417c8049137041a095c2518083287643bc4a7908b11e7018c8e748bd8536025442982cd05f243bc401c6bd0475172e4798592869b1b9c03e42bb85363f74a3780768557514407792da8537214c03e80951fba013c02a805721de45dc9d085050a0652048c78083288501f604a88531fba465c14d90cd00fa015402b90ef22ee095417c8253277a42e489b9121071e51bc85380d9250601e203ec07d22ee465c42986c9012a019c9e98fdd0556417c15d9121284612fc8ad42bb8536433403e9177232e214c364809500ce4f4c7ee82ab20be00bc15d83bf1246212c938924d0b4e4e8412f8253226e43bca3786b10db61a0c8ad85010bce19048c742bb869a3f72155c07d22ee214c364809500ce4f4c14d90cd1fba0aec804802d05560efc1a6c34d00ee51c489042aba32e0aac8ad86831fba01f48bb82bb201200b442986c9012a019c9e9829b219a248c45e86db0d6243bc17c825304aa42e48909137071e0d34a3783cf10960d3c93890bb0f910aae7ee807d22ee0aec804802d05560a6c8668047232e214c364809500ce4f4c9d08f2d1e5214048c7941700ea21143959423224246a4179825f04a61ca496e913721de1bcc2e5929121164a9c318853c8577465c429809500ce249489082bb2846456a15dc29b219a011c10684a5012a019c04180290236422c42991970d924f4c7ee80330d0651dc423884b077e48ec938892305764e9c8d2434d9fba01d4a3f80ef20110bee08e834c8557465c03e917710a61b2404a806727a63f740c682ab22b600cc3418077108e212c1df923b24e2248c9bf91a505770a6c8668381232e214c364809500ce4f4c36d86b121de0be412a90b9217644da155cfdd1e523cb442980950536433402380670556402436493d3031a51944259271274214048c7924d0b4e4d6a03ec29b219a465c7ee84c100fa00ac019802f005a456c82f90090d4a0aeca4b93230a56143a15dd1970d5e3f74275807d005600cc8ad802f20be00b480482fb09920aec166809501062474491872b077e50dc03c80d901a2018c401908a85f70a6c86686a51fba465c27586af11ce2394427892305f6097c1ba912128ae525ca1c54579fba06349cc42fb853643343529197012a214c7968f29276e46941c08599045e0acca1c826f00ca0aaa15dc0951fba01f40169009010600cc8ad84a3005e417c015919709d61abc14d90cd041a214c15d84c911c6239c9a88895109e4cd4877806504aa4cac0149137071e046c845819d26e10aee04a8fdd00fa00b4804808305364334019915b094600bc82f802b041a0bec014811b057550e611780b902b90bee04a8063057716b484542ab81061a94251820d0052047409e822f05760aac058842905f60342995c065282501f614d90cd1fba465c2759431108a4b1c357872b099250dc42588bb012a214c03e90ef00ca504c1298255071e4cac890407da32e1abc7ee84eb05364334a188845258e132403e872b279f05cc8fb407d812a465c3578fdd09d60a6c8669431108a4b1c26485a721161cac03e90ef23ee0e3c99a8865859a0f360318865031501f604a8063053643347ee919709d650c4422872b0d5e4b1c2649437077e248c42588bb108e2154429941305f2094c12a9121226e4f3c82f829b219a3f748cb84eb0d5e4edc8d286a3071e0254031847f079a0d3c07c807d1c5f402404180d680fb072c06b801100fa38bc11753cf853643347ee919709d61abc1df8923276e46943518253012a018c10680470702046c9e7822f0d06456c25194b10b324bcc163844f02c150de2d3829b219a3f74a1b94392116) (q (ReplayFast.packedGroup 6 0x466606a9198aa2b0cac901551384ea0c3c152551188a648f2a87c6ff2a01543631b88190c95542e22981d4aa1308bc35187c8a4a30fec0df81090382046c03180c924a1541e1f781c0aa0b18d43265503903e45daa80c45f29c153ae3f394eb1295241e1269326906b20d448347fb88be1feaa06c46d28194a8e1fc92a2a9ff0cc4a2c54fd88721d943f254fb88865324a3754b3843e0d0c1c14cb99042125a1b4ccb906d246cca5954f99296470ca7954b397f6078459394b319a953de03581bea9d302a4a7454ef8ab6188c32454b3a96633a421f861f29de1f9c4a591c329e633aca7ac63728bf188ca2f54f388d64812a59c625296550c6a18864ea9e3184c30d8c0702a215b4a22859ea9df1be42b68623016251e2a76c481119653ae8e19204a9d3027401454e7865e087c13354b38ada02c4386947886d307b40f1836915ae32e466a9443865e534aa1cc53d0a724a0e34e932294ff23044aa436983da078c53f8cb928720da46829442a43b47d43f24369889e07b40f8845d03c6296ca598ba7166e4c0c91281d124b217ec3098d0b024a05240a3813b1a061f3c2198cb70eca1f944a5895110da470c44f88af06d211fc1e28cd1065e042405e921d0d720d9c1399282a43b113c0e18405066e4874214847308ea323c68682dd0ff608c40ee878729cb05941de436988661f944ab884112a222bc661836909020cdc19c821506123344160921d882e4bcc0bd8247076d29fe65c9439078629fc90e81e303e207b4a728cd529662e9c2279259260648940e88d030c26342c0928149196e536619c94d8a9cb487465c83fb257e3414a1b54e38902210c3f354e18e322562a18c819240a303a90eca7f078632e4a1c8b9707e632ac19c921d28621d74a718ce90eca338c92c8bfb03c2538459354e388a2207c31287f0a9c30ce43b28ce30ada18842318649269e18dc6728ceb02e6537e3c683a529bb4c2c3fd54d38ada52860588112a8630f0c1f98cab06724874a188451089e33a45fd81e10c3e2c9c66181250266338c31094d2a8630f0c1f98cab06724874a188ce9103e5282a18c3c307e632ac19c921d2862338c92c862117f6078430f8b2719860494a69d4d30c42167c3de94db8ada193aa18c3392862186c661521d9956335490e925919d2338c30d943129b31d9466154d782a2167aa6ac62729a948762288cd519ce18cc429921ca9ab21ac8d88041014204ec0145431824a04cc5fd844f2362074431380ad19ce48760f78b26998710e490e87e494ff32e4a1c8a7f198650dc0f683e7163534162278d0494ff29fc5cb5423a386244a661ccb9198650c4a118a7ea9a717fca2fc56d0c91508e2279422998732e4a1c8cc31a0a4afca2f8a7ea9a318dc32454cb8af6048aa58c0cb05f9517e682942383c60f9c5f952058e32244a682c62710a5330e6618b9703e22e9a66ad42317f607c46054cc399860f9c6684cc383e229fe1f38cc294b7296c0f88a7e9973110ca2f94cb066232e423892049973532ca58945f197234341fc8331254532e6a688d0f0662110c0f28617181e07540568d0503a204940a48cb908721d943f28951115e534c247841708da0b0466a821506720d9aa69c3c307be0d9419c8cd4a9a30cc4a688d0d03ca52d460754d1904651baa67c4710c6e124c3d9880ca997517ca5894cb08862094a6784712981533ea58920b2366303aa66c3f5037d532ea5d94c788e2206ca6351c9a3921f82a63c44329830fe424954bb9a1a07bc59d54b1a96252eca6383312981480690081ef03ca2b5a900d201166d53269128633057248f2a60d4c929822cdaa64c1ef03ca510aa63d0c1298e323c0f291b317ad531e24b8821298211ac38d891312ba471ca6381e50886123c20b91b315ae30340588617285e1be43f3843923e62f92a63cb371a1646cc0588c0b285e531621f861f0df21f9aa61c149070d53060f081ef2366302aa5fc21f070952ee1fc945ea1df110c19190eea97315dc2e254b79a16079460654b5815a4892a59cc0b015a2cdaa58d45f295b2094a4b54a18c4a1c3491e549787f252461968496a8ff189482f5479a6d214f2a3bc151070d51c638d8958a8df0fe424b545fa87251bc1988ac103c2517aa37d4391c5e2e9c0f2945fa3662d6aa2bd1c1122550e60c681e903be07aca2b945f2871518e05882c6a8bf0cc48d98e2f1815517606381dca8734afca1c862719cd516e238945990361252a2bc1df03ce510e8d98ad692b3256448953f78d8e4fdaa1dc46d07c2123aa1cd431257e214ca1b8b9703ce2c9aa1bc1ed03d22b02a18c443089e4afe95f81e303be2e5aa11c1e503c6339aa0bc6ff11de4fc699f82a0a77b228c16f53618fa21e3419c942aa6b711b41f08492a243111c89052d58d9a4d5a953c8ed0aa14a1e4128494a5070854160521da43a0d928e7c91311da15528ddc41d058546a62bb859aa34b02340e6519782ae46c28c7d20d0fc945de3bb87f0a2b723044b151378eea1fc2890c32b21df11bc24a50bb8c4e4dd2853c78d0ff5422e4128fdca0cb17fc2cd505f8c6a192a804c13303993f76310864a9ecf0fd4796c333092d3cae1998e2f904a4c2245ec8a711e1214e056930290a311b41ea91ba905b0f84951451784820bf21cfc627246d0e4e313930286ab01ac937434d88da0f7c24942bb8576) (ReplayFast.packedGroup 6 0x534459d4bf386d20e741fd83af17e655ce59981ed0c4e54342b68b3aaa9f29fc3f34b398f56553a599c1ed073a0da4a188aeb16722ccaab3c0bd03b953c60a5859c9673156c0f683192a1e2ce440f955e96670da40f6943115d655bc586845d0c4e192432785ff103e2ce437f920512ba471c95a875d0eca4d2c5995439848242b417f54318ada2fce31386490c02189c0578bf325353cb62c388c2981f1bfc18c9500981b05f40df4c078d3208ba147c28f00f92fce0a3814b28710ebe79683af08ab207ca6d43af97f62f14217845d1e5a30343e786ff063250c43f187e70eba184c30d94f12a1a301c5f28455181e15b4a7987190c9225744b085ff0c061814ab389310b3e166c1a983c50e8e053c4188bf30daa477c13987c9075e09b2a18c94b12a6470c49894310ab61d2438892050e3a303c5eb95718c6e206423b880eaadf189c8f3556d82925582ab5c0af244955a640f864eaacf078c5e28be5181e10d418c9562aacb189431b88150c99558e22e94ecaac3114c8d8555f9e5a557622992250a5e1262a9fc71f05c5533e0a59201815e074a796cd0d17f607b456b4d0d83c2078c5934c0b8c4a54fa560c46f05fd0e76560836918160e749008445299e3cb40f78c591a160c6c1fa921f296e323c686953188ce09d405f91d18e364742a5dc3f9271720842494f2da99e48042228aeb167218cc912938b10423cb29c5d201166e18cc9c58149161a489404684452a62225c8e183f5243e52dc57e9553297554c621a951315fa487e237921ea99f4804a678b3715d6185c37f843d0fce254c44e953115fa482ca895531a99e2cdc30b8aeb087a1bfc3f3894b23860fe4900844508de124c40d94f32975533e1fc9201088a07bc62c86ff087a482ca678c8f08de124c40d8ca31a19533e18d843d0dfe53062338275017e544c44b889f2a61482e0469238873b0e74687c6232a1930a640e84470c4a533c3f8439d86d22b046058c29073a482c60784450c4e0e7c59d831b104a315c327846f0ab614bc64892f9017e1c7441c8d0e991b11b462b439d95820e7423694c11582302c1ce8c8d06d22b046058c292ab62b5ca7c88eeaab710f4a2bc6ff194711ac060856328ad32366668c8d1945333622388230699328e59c81e11819323623694c0873b11ac1b48ac1181630a41ce8b1b03c20c6c5f9844503aa189c1cf91b1199a02340928149194610d46468cd310464be437c8c5708de31e413a871b2a3b02fca8982e3113e225a646c4350dfe186c3b287e712a2254c457889d128e544c2028c7906ca11bc1e18c8c873b1c641ce551788de53062228c5787f220942494c0988de2cd61fc951c873b0da45608c0b18520e746048c5716694be6223923c98af30a4aa5895d238e030457e846f18ae2b5c222921e991b0c9c2474c5788de23bc59c84471046545a604c30925452cd65c78c0903c22cd431a8c571046552c97c8b389813302431a8623104a192a604cb8f191a3024222882518b711bca8b439d88d61f441b48ac1181630a4187827518b6031c5c782e3166a228445288a303c221d44b08c0903ba1ffc222862723620e740a48831086a32d262dc275061e11ac31a8c41017e315c411954b1672257437f843d238e25643f3855b0c26192262bc64b0c9e189c312855b15ae404c59c4c4188d64742614caeb03c22f1422286272ab2316c412834d298231042378c29017e1c6c5c7905f18ad2e3e235878d171d5566313881d2a91555e22083eb0925555613a80c705c5554e38d954aaa9f05fc1dd554b88d6244aaa4c6370c95551e15083510d7152de23888170925432e1ad90ca98170da4aa38ba51042206ca8c95492a96553ca79895d238e52dc37f87e711de185c60554578e32515aaa8c46f0656123aaa7c43d08763032aa6c14903a1552e62c81e51789552660781e51a19551e56088bd86664a8a2aac2e3117a1552a8ac46f2a2955161cf92a3104a550e083864eaa83031c80f553f904648f2a9ec309092954ee236848eaa7309d406247598eb2160a1b1c28b06c554de1d4806924b951c61879470a6174c2c3ff4b8f82e61ffc5add1c503b92b061b48b5b171e2084412881b158154d635c8897054154ce21e86172a5f1bfca75c46b29d52b06222952f16da2ea45d38bab087a185c37f81ef08d60fdc3f38ac112960ccc8e1848f122611bc38d8b78aa5f11140f381eb166e31646858d0d087a1bfc23583f70666123c2378c8f0e36244c4ae88fb238e544c3f3808d0c264c0a5c7cb5b088a0da49ad8b8f03ce07aca978ba5166e2c6c1fb8627073e417c2318497092602347968b3506120c9c20a847115fa2cec13a871b0f1a1ffc4ae88fb2a260a8c4a38435042a2ce45868777070954be62c8aeb015e0e7aa96c3ed09253cb637c86ff247a02bc59c4b8f96b60da45c78ba703de2b045d2c3f71e592e3e222935b171e118c5b6862720be2e940b983f7092e124c1848333064e11c45608b79175602fc13a871b2a5a0b8a5adcb5b104a4c24199952e96b754cc5ad81e5174d54ce0ef81eb181554c638e82e2aa5f54bc0f381df15ad54be5ad81e1158154b60ee952b90ea2292a94c62120bd549e12082feaa4b23bca91c94b238654862329204aa3f103c205840d04820bfc40083b8aa3b1114249551b8d461a7c3fa5519815e48e2a8bc3270929))) (q (ReplayFast.packedGroup 6 0xc0c0fd802b28d24f5c345873f0e6a1d047888d871dfe5184773805709d20aaaa87c3a926bd4f5e39a8e3893ff07eca34873513fd469e029819127ad27fe71c8d870056086c44383bf13fe01246a88ddf0c1e18142fe860b038e068c0b380d724f507eea3481faa29f56048a78d8283f7543c0fd841108460b1c30781c5083217f40e3853f094600a410782ff2abe55844fc9581234e360aac0c295053238d2ab0d56105aa0b4473055618c1e18142fe860b1b3e0b4c93d555f838e035aa87c1fb0822108c163860f038a10642fe81c71d0a35bc7448e1b053a14fc2518029041e0bfc72389f905b6035c6d041fb8c1e07142fe81c703f63a146b794691c3614fc2518029041e19bc723950f043639e443f86bd00c21cac11d82cd01ae031c6d054698c1e07142fe81c7257f4a0429f51a79ad635846b482d1052e27e20fdd2bf234e07140e381fb052e0a646b4820d28d200a2aa7c7411af951a614c84a51af2071c0e282971ad24a046ba8d6b28d2544603086bd1a3a00cc2709358a8d319cc336842308324ae29acc1c701ae489c16680d928d1280e96f807483f707ec4ffc5fd0c1e14fa0fdd1a70c1e07142fe81c7250254442088423058e071c0e284a3005219bc95f91a70c1e17f44ff926d0a7a4d640fd8d790986280c33a866f0c0a182c39295478f36170a9acc1c3038e07142518029138a4a0470b9359244e15b40f28a04a6b3071c0e284a300524a0420c8bab1b360b444fc41fb838e071425180290436220c45481c3138a19d4337842308321ca416682fd244e03642b6831f03f6281295fc41108460b1c8d381c50c0a10640e38d831cba4d64014820d0cde19d471a8295286e3b1ca878ee32a8e27fc26192bf1406223493c94a528a23c343478f250e4a1e6caa6c7bb1019551e106860f0bfa544629e850704d5543e93694b18a0609aaa1bc60f0bfa50d6255853ea57f071c35e8061257d4d668d38d831cba129477180610d7a128c7638039038e353407784e100ea211439592bfa73a474611d939f1b65469e30781c50bfa071c1078029094614fa8c6c73f1afd27e60e281c713f227dc014514f852e35a2796c0d9244d34360e3807902ce03640678d60906716ac419939a9a1709041f1826e99d712a425285c499cb1f7437986109757084410782fc975348940208a56974707ec1008ab496f315dc2ce4b6d870255fa3c0c4a3094e14da3b7c76f0f0219ea593c27501862c9a599c5110a121b0c9264b27861a29f623491d08b0f1a84a4a9323016a0762153c6070c02171a151c2a707fe0a8a1d7c1e515a90e760f889b886d318b45bc415586d20e741d792bf14fa161c3138b2708ba07a4a1b8b6d085e2ccca868bab063248144ae896511f6471c420848102aa2ea45bcc81f0eea323a0aacb6d0632189c38c842f0fbe1bfca8787e30ab61d74057864907264a6c2ff8601089605542cd853d170a12ec8ef835d0e1e0a843778275213e0ca45bc4b33875e2c9c1ce92bf166650dc53e8587015e4a6a599cb2703d20ebc5d19437073a4afc53e8587166602bc91283931752112c30d8b8529fa252c8e18b2703d211741ce83af14fa161c40c920517552cce59383af286e0e7495f8a7d1666161a5cbc7cf2a9d2cce313856d015e19343008ce4964f0e741d78a7d0b0e2e5c0f38b270ada2ccc3274ce58a7a14e4024928296670e741d78b9714fa161c95f862703ce2c9c2b6934d19ca05ac057881919d611ac599896310ea077405e810a9a070ca40884cd58c4e192a647c4530fe12e9e187871b223d2d6e2358b5a94fb07ac0f88b968b0f339c0f48ba6875f0e741b483af0b0d296e319951094af18ccab045878b0e07c40f68b3718b2335452d80af14ae4894685842f0632117437f92471a06186c3f38957108212044a9889d12961f3c53e954704ea323c194925099c70fec194957c995710bc1858d0c9893103c20582432961295e5f98cb68b0f335452d8c4919ce07bc5938cab0c6202bc0e99225248e051c09d814919d2553452b8cd519ce07bc59380af0c62074c9128ce92a9a185c3e793030826102c9238ce3028e049465581c30dfe1f9c4a5895112a6470c47b89311e5a4a0c2c3855b0b9e53cc6728ceb0c721e6c40887110e8a0fec36a87c88b0f14e428985611186161c8a74f2d99d2339c30b87cf234e209c79684ab0b2615cc2ba864119ca463431c94349e5b14fc8ac85131e59295e674861719c6295c62493590dfe1fa44a591c30ce214fc30386010a3600a42e794f319ca33ac0be955e8ce31a6c38786710f0955fe351822e995710f421a8ce9195655b6319956caafb090c133557b87c6091c133557982fa0c12abbc4772ae71e6c31c880c860b0fec0df4301860a105c18052478296491aaafc79b0b8d55360a4814b19c61d946554bf3889655321d7c39d06d20ebc3118bf29a1b09d41524bf383c634342b68bf32ad233a2a67c08d02152fce0f18d0d0ada3124477894b23862cce324863729e633aa1d7c3fb073a0da41d786272ade2ccc5f9956b19d2533caaf9572aaeb23044aa94fcaae733a46558ce30eca312421a87e51296470ca79950d19d5557e0a581c0a99f186ca678ce297e72c9c5f9881f2abe193a5f9c6272a1a33ac624956f195610d4a2b8ce8967709041de4b3386d20e741fd83af0c4e07b4599957317e6) (q (ReplayFast.packedGroup 6 0x362c077807500ae51940cf818d038a071c10782551c16374c026954c9c17070c7054d8b8386358c6c5837902ba06340db807700a6359a705d53702ba0de47055589838a070c023815aab0f3a3468e8d392b0e1ac469882551a5a529444388db1285561e01c8683038a070c36d84d5123e349491d927909624dfc14985851aaa34b41bc804702c13a3634181c503863a3436d84d5123e248c91d9279077e544468e8d2500720a4c258937f1a5a16146aa8047273f0e040b04e8d8d521aac3569587108e4e7ca888e8cab0f48ec4a1554d894a00a2a88c033036a5194686539f9aa251d46c349438d5a1aac354868312863544746cd5923de35724a1c0332591213637792e283f7024c6b781fb1d02250c7388d35005a13fc0da9465108e0efc91d92791246213425184a51cea39e446ac6af2559213646a8e750d064dfc2cb92ad146e3a3472386a90d563a4434d8753041e213474448d5838a071c94088d51c3600a4342820f0db61ac472352af841a083c134495b89461294286494387f607ec7408093038a256c0c18181071e0ea41d68e4712865444957823d00aa34d24a1c60b0c0a170c2528e910d62169c0e281c72a9a00a41068e1b0d0a08f44a1805b112a36849cf823892b707140e38ded12b6562425195870052083c7235589838a17f430581c71cea4fbc6e3859d0b1a06544d989af00514fbe0e281c30bfa182c0ad93ef02b1561e0fd8231038a071caa7d28104d5553627984f9296339d42948e7c92b737b40fd8e811ade256c72394b12a2313fc69a54b18d624abc6b786db12460efc69a9437833e51924adc95b1cf21b44740802b1bda18143058d3509fe067ca1b8e752962171c92654b1a8ca211c91d937f0f663a32a1bc05309fe4abc015804b0092386c6e393f3108e0efc93c8923043a0d847468a370f663a424adcded0c0a182c26085c51a6a256c25c850ca55f1a0c3428e750096386a51bc6ad0db5235602580491c364abc6e341fb9ade071c0e281fb146e00a42518e750072129473c84dd286e386c34892c911aa2374963884f1a6a0ecca558e910f7239c2a55c05727bd50de2528e79094639d401c84dd04ae098c7238e711a6a01849eb93de946f35bc1068e1b006e083c0fd8093146e136ca558e7d258a52c473c8d3500ae50dc078884500e952ae26d820d1c36141c2828e751cf21a44a1b88d5259128de1078e47041a386c2088423058219d434981c5038610642fe841f29561c3c2948a370fe21efc3d887750eee39c41dc8e9102c20e5c6e3835b145928de73a820d1c3610442fe841f0c161eec3e08e8d0b3639c41c2858b06ba28daa55c20f1c8e083470d841108460b0433a8693083217f420f870f258a4c8c3ba8e8d0fe21f043da8e7107720e14748835d072e28b2a34c1e314cd50de1078e4700c21af40e2872b258e4d9c2648ded0b4e062c1c791f6a7a307140e393d0a86b03b403953d789ea211c422923b258e4e9c1d98e8d0f623a4295fc7932a9a1d6a8c6cda10a9e3a220fdc1fb1cea34d427a802b1ade46340238e1b0d2252ac8e8c1b128c946360fd8e751a6a13d46b78dc7035651948a7c847247612b2775ce790a8a39f20fdc093097207ea4ffc5ab053507ee69a85291cfa049e27d8154812707ec0498e851ade50dc73a8d3513fe136c27484ff024d30de440807093ff34d40248dc70356012c70d8c370435049e74088891cf1024e0fd860f0bfa024c093853e898b071c35e892923a1049e6c1802b009601248a78e351a9a377409384c48323014c0c88070898b06aca32816709d213ec27f8db31dc63beca308f0c824f360c423927925825294a33868f1e1a3a9c3df8f248127024c4ff81fb1a3a131414c802b038e50dc9eb821b1106215c2638d21024e033a263c07f01be025a262c09328d2183c2fe94351a7a141c39f8d48824f3df46a081550212557c16682f9098e1314698823b0e5a086a049c093231a024c0938d7924ea553a093c09313fe07ec0938d6109d200ac072805700ea211c91d9279257e35a43458eeaa57f07140e39281008e35d46b1868905613bae8a792c11ad1236602b81c701ae0be46b5838b8d7a4d62093cf2d00ae00acaaf82cd05f235ac35e823b2a22224c6ba83bf009201c40d18d62812727fc0fd802b071651a4775805701261cfc6d7955f059a0be472c86bd04764d6444684e124f23b0c10d804b1c61024e02b849d01de0a64015807f0e7e2364761804b009238c46ec8209043621fc44188871052215c1df8093024e01c246cc0ef09c22362775ceeb0e7e3b7a775c60f0bfa1b2493685010a7d30de44383bf28c90e2e30785fd0a7a4afc3459451110e0efc4ff81fb0056071c93a838b05564c4402b80551b565204728438bab0e13a4208829908460b1c7758215082217f420f860b09ea3aec024838b1ba6167c1b0858f186d561e3459451110e0efc441885701de0a640158097000e01fc155807109b61efc27481b51d3a4e846d2558589d213ec76d55818f763b5a95fc60f038a17f40e39581257e56126f1c7650266378aac2c2670f82390aac0c9ff04ae5604ac1c1c729015606ac080ef053207ec0158d9b00fe560c4238855012d560e01581b502cd38f672187bb1c79560612b825d1c3d51a630785fd0a7927fe4ff87351aa14f5e69e804b1a5927fe211841913fe) (ReplayFast.packedGroup 6 0x49ae0268d4503f6498639d8d50a29f1a4c20f860b0dde19ec3df87b90eb53ace03a92df2701358e0248dd49aab37540d48ea0987739542788e4c984701549f19380946b3bfc2788eca85ab013430785fd05aa14e23afc7690eb61ed43f844b3835601e216ad27d009a001c0fd81c5038e35fc6a48ef71cb20b54aa78ec285ab0154077802d09e201d4423884524761cac9648653125208ec7598dae809b001c0fd804d096635fc7888d49005a03bc3af82d51846396402a9381111a224c93c83bf00ea136c9358daf146a4f4402480471d860a4c7184c23894a03bc0e281c7041e1b440148049008e3b0c7188293110e0efc51a8daf24d6136c1434a35a7a64c4216ac75f000e12cc6a481fb1afe03bc0268f11084607142088419038e28d493583031b5e0b546119281058238c414a810915c5308e00384b31a921d7c0268a3524d635fc6d78f111d86308c9308e589847014427a946a946b37640fd8d7f09b6140476181ab01de453c03c475f800e12cc04985291dbe352476184e125ad12ce02684230822106425982c10ebe354451a8d4104ae0bfc2a7955f1a412a167308e5112ef153c6cf475f809a1d7c0fd8d630846106418181c7038a104425982c1041a088412b80292ac225da51ac20d038a071c51a4977821225da50bc2ff2abd1d7e208842309660b0402684192abe095c17f4591805a00cc6ba44b3812607ec29484b301f20134049852909661b9c21184190ebe164418149f9989e07945e1475f8ebe104420c93008ebf557c0fd81090dd31ba4189830f15d11ba6571831915f5168e34882aa8b2351846868154896707ec02680930d2634744fc870f0dd2071c0e286750ce600a425987bb1ab912ce69e8d51084610642c884b31a420c0c16a85a2896751846a086b504ba095c69c8d550d1a00e424d8411083e34b41c28209052a0d74a288c3b10fe221c41588db0ebe12ca2d1cd550822107c12b825d1a5a34e41c2829506ba308a2c8cd3d1aaa1a346a88423082210642fe841f0c1634c417f82d32abe348402d8a17008e098c69285a3070e164469c4a179a6234b4a28872d270127e669e8d5108461064542825705fe098c12b8d3105a635743f58d39041a34f420885fd0c1635543f889f9008e089469285a30b2316441af8c6e93f307140e3802913f20c644108a16950b34b43488a8528a143763e087bf0fe12a1634882950072220c443885711b6131c9648d2128c213746a0404d81261bbc02690dd1509499e018802d1ad14376349870f0d7e104430284190bfa1c9440987f10f622032542c093009a14a400381fb1afe3524761802d01de2a1471882930d22221c1df90dd05564c4402a8daf2b06396286ec4db09c23df476f4a859a924f6c54286a90d921b2c86e8e5900ea21149ac8de2950b1bbc542926700a2560c6d752678a523b0c03a884724764b243468f1516da12b46ec4b6d808e2db2542ca8502a9378e39589291b5d0136049800703f6108c20882c1290201346bf86ef0d3e4f6c0e381c5250203bc016820d1bc6499c96bc50d02a9499e36384a5249a19ec3d287249bc7071c0e2820d1e32277476f8a35894a499a4eec05725ae0eca026c6bf01261bbc208842305824f6c3028419146a013430586bf038e0714208842305824a04049869f041a1bbc2fe841f0f76166c3ad867b0e4a005c3dd8423102647cc4ee4a85884610640e3856b0e52033c17e4a358d7e024c377841108460b0434f93db038e0714940820d0bfa107c30587b50f721ec42cd87f1277e00a44ee83872b121c940df879b0f3a062a4eec1c5038605843738a75150a28d46f189dca77f1afc1068017277d5206003841108460b049ed8d490dce0552a1bc7b51ab94f6e0e381c52502136c7be8d0d1a82137469e4d0d89ea13a475d40078126001c68693db0a52136c7be84ff1a82137c69e53db800e4f6c27c8d44a7b713fc0034d0d800e13fc686526b884610640e380d724d60e328e8c54f1b4d3cce06b81089daf1ce47734eb3859a557a732c7430e723bfa705c0fd01de35f26b1c0e501de3582686cd510e7207ea32ac6c723dd01364068724800f07ec0e281c7009a001c68e8d3d250234b4a52873924f2354448f81c7038a4a04696868526761d0c6a08e0b1a89001e0fd8093000e35d468687391d963b5c37791d1108a4b1c49c8d631d761b2492691ef0e4a169c76987f70d5a195451b4d638766251476987af1d9d3436077802d123e248c93c83bf294a519403a8e25036a015474c82551c99001e0fd8093038a070c0e39281000e35a434280311cca247c4919279077e0874686834f031a067c0d58d671ac63a3602493429ccb071c0e292811ad21a1439c933b0e86361c6bc8d7d1c1714047be4007800e071c0e292810e8614a40e7400781de00b414a94a5291e220c0038857012d01360fd804d0125362e6c586cb0d8e39a26c5cf330d9e39824a1c057099101360268847077e48ec491894325590136ac38e8d0d06013491d891f0e724ab451b933b0d521ac46c58e0b1af23b9c7778e5126220eac9958daa9c17071c7058e691e66363ca4093111b71382e26c8e0b23de361ca1b8e069c17384ca1b8d929b173ab475991ef1d6d013601986830956234c258937f0b0a01348e88d72809b362c077946500ea06340268055038639949ed8dc2809b))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac49708ea704be1d0c7424c799c0636cc72e84230832107c281826104c63a1417e8ea7076e0b441ca8c78a94b5294032806d0cbb19746d955118a8e36caa52c1c70ab617f430781c5291f4a0429b4f218a8a3c82a40c4fb1a99519e2818ee30d7a47dca1984c904760e3c70185a710c9514602a80749053156c30785fd011a14f232ec5471dc505be105872b047608dc32e816f105150de00780d6a827019406b53e383be2b729edce7d1dfe4e0472a53d39dce4b5e7038d551cc149f630f843f0fcd49ae6b18c2c9e073c0c4e98999040227a2781cf0321bb077c4d24f0383ea0e72705c89d119d358e2a48d1d8a8e3b9a616c60f0c0a17f43058dad24f615146d54c259b3e39842a48e54863f001c6168d2100ca34c40318d291c16358c1318d39072a347469a831f1a9a0a642088423058e107c20c83b718aa2b9c0658c250626123c61f4d63800e30b469080651c160c7c6a68d1d00ce350469880631a5234b4133821b10fe1cac8fb83a10f72356218fce0b000e30b4690806700ca34c40318d350846106418f8d5105fe0b4ca1b8d62863f382c0038c2d1a423154781831e915347bc0b1431f8dde1afc34980651a6a1ca413390dd0512018c69480671a8201946988d39122e223c4548395083e10641db81c3059a032c18f914f83c62b4a86ec01f003a1bbc33d800f082217f420f860b0e1e08bc3b787f123de1d6a781c01d003e1afc8a74e0b800e30b469080651a6234d478182d31aa20b346a480631a52019c705873f1a99382e6a08e0b0dde246c39486c71ab13c0e69080651a6235240338d410d7a018c694804f0476224c47293671c17139c6a04d639a5234c46a086050832107c3058d59078217342d883a118f530b60038c2d1a8201ac6b14d758d924eca6b4c529058d30b60038d6300d230b46984d6383b634a2616c0bd000e08c420c842305fa34d416886bd009e4e74449854f11ca3544616939b1ab203544008d5c985b130468e8d3508461044302860b09ce130c6a486bf01aa4ecc1638d4d0532551c6164d55833e16b414d4c5598aa35bc0768d3498ab03e40798d1c95d738e42a78d9a942f208424a48d98e72361a3afc3e702fe168e3d183ba8717079453542199b5e0b4472c420990261fc20fdc5471b3504b62118419142d01362718154801b151c6d34007884610640e3804d001a04b476d838b1dfe001c17f80d70a9e36b2003c04d025a35140068edb00ae08640fd8e0b1afa001c10481c5038e083c3af81cf052a09747508aeb11b200a42518ebf09c2168a46cc05711b201242708ebe95d73a846ea8d55186e519a46cc29500ea0aac423869124f23afca338d628ebf07ec0268007001a095c104438b91b2024c37781fb000e013400682090d7e1ca40968d451db6015c10c842308321d7c17e838b1ca91d7e04981fb000e01340068209084610443af825705811d7e37786930e1e1d7c96248d9809a003409695851a890b5675d80570a8a151c7658da70dde1afc39482f90716393210cc1c5038e499c9408590825b013430781c50bfa071c096821925ae34b210cc41108460854160812d03f6024c003804d001a082434982191a8215146a842198dde1c3c962875f082217f486e8266825b0134006958503f601347058007001a08240968d79038a071c10c8d69250216442a28d870a8e23646b0421980ae024c34984230822085401882c100ea211c91d94831aea15146c386ef0e1e1d7c6b585470d7a4d646b0412d809a183c2fe853905aa3c0c25184110846085416081fb009a382c0e281c7025a00a40898970825b10442118215058207ec016804d1c1600340e18049097212f45758bc518aa04349358dd3025a04cc03c8881043149ae01681c700ae151415580750ca6211c93c821901ae4d640998dc31bbe0904a094f0383f60134003800d0412024c3078423082218142fe860b24d60b0499e802d0d26151471c86ef0e1e4b143af8f02a4d701349354f0380ae49f216ac1fb052a0a24016804d0126001c00682090d260b54781854524d638e4377870f258a1d7c93ece170a8e1af49ac8d9a8ebf128c20885fd083e182c3af92e2a4d7183c0e285fd038e4b5a781c2950c1e07142fe81c725ae38a24b9c2571ca10b560fd804d000e0034104805700aa394412b8e288413183c0e285fd038e35fc104829505a908266bf8d491dee3b7c705860f038a17f40e3820905ab4b5c718420980ae139401681c70a8a01d41558f11108e194c42a84c71b5e4d6406b82f91cb10036026800703f63c0c77b800d0e763c42006c04d0c1e17f4006853882571da43f8400d800e3c0c6bf81c7038a129416a820f005201340fd842308224a041608e3104120a540248dd91a92382c6bf802b038612e425e93a1021a36bc5768acd12e6014403f84c702560032781c1c7038a129416a820f0052013404984230822107c30586931e061bbc971825705821c3c96284b923e21e543b4875a9e070b5412e93d51e053cde27a84fb1d7d3c0e0fd804d1e063c2439d8f369e0749ac93e81c7038a129416a820f005200ac02681fb27a63afc7509511108e48ec9bf87bb1e054f4e0fd926b24fa071c0e284a505aa083c01493d30e763b2a9e9c02b03f61cec7569511108e48eca4184ad1c72011c6ef53d1836a3a629dfc1a906b62e1296bd2810a71) (q (ReplayFast.packedGroup 6 0xb42748075108a1cac0378dff00d2396435e892880df36bc003821902ca3bec0374f0d8dde20043934efb811e153c7888ee38d961bbc95b41fb83f60942763c4e91dbe3ab627e84f71db614a475d4ea7a31a39e271ac6b7270208ec16d8da0843310640038067084601b417e806b009e315404782191aea14a471a8e891cea391c6d08e811ade13dca354e359c6a3a9c6da87391b5d3a9e6a688450e56397449f94891e21397672c87391cc138d6047852909fe377627a8ec28433001c62a8ddd043213fc27d8ef68433019c035806d009e38d46bf8dff1b5e396410c95369c6b013c036806b00ce1d0c701cdad1bfa35f472a8d4d005a01fc16895109a9b01e49888d4c9bbb10640038067084601b417e806b011e391c6d08e811ade37b473e802d09fa51b49888e89108a1bbc364872b26c63a4439388011d2936ce3e08e949ac7151c6904c7998f23ab26a6c1971acd31e62a78da493db1b049e049d7985a358c2a78efe87170e2c0f181f113d90e2e1c589d691a7371c2c68e749067070c4c6882983c227a23c0c4e702a9131697d92bb156912fe0e281c70ce619d401442d98d8e1ca2049c4dd02a9023e6a6808f1d8e1e0426d82d9108e48ec42292c701263b8c25f850c85b30b6406c80931dc6015c0478ec7098a38d401f878109b606c403942d981263b8c02b808f1d8e131471a803f0f02136c16c8e03033e01dc3c08093011e14347718ec709b6211c422923b258e12fe9d383b3291d0b663c08093011e143477180571d8e131471a8691007e136c16c942500ea3c8472e8847051201a491d825b1052001a16cc0e31b66018c9134093811e3b1c2628e35007e1e0426d8093290a12fc6ee84c51c6a0b6477d87810a0a3c340478ec70d2200fc26d81c3108e0efc91d927912464e9c258821d146e3c942c2834f1e52057426c87b3037d024e25f8ddd094a0b6477d804f00aa014472e8db325b6489c0208105012512fe2628e3505b23bec3c085051e1a023c7638691007e136c0d5943f097e23740278051109e36cc7968078898b023c763878109b60b6477d84c5008e35346ee88331dc6141478681ab11a631e4742c8dd1b07213c03c4c79898a353400780431b06036406d9466906713146a68057008e37740218d8300561e0426d81ab286a13143c084c1011e143476380471bba16346a681ab00ae00ac26d8847247646fc4198f24898b023c763878109b60b6477d8c791e1a14146a68ee30066015c1318ea704c2095c0da80771d0a397442294a50e561312419c7b1106601f263ccd4d011e3b1c341820d0f02136c0e281c3038e00cc63c8ee3094a00a4027806b097e380c6ee819f00ee211c91d84b1274e16149cf8f2498f3023c36a8781098214320adc2cd2a99023e16c8efb011e14ac6c1408f85b23bec3c08d4d02b637740d5808f1c6a071c0e29281005a140477180570a0e3c3435784db00ee211439592c712864d9c2d38e0300c601a46d98e5d267247dc742838f04be07040c2415b811e38d402582d91df61e046a6802d0a023b8c02b85071e1a136c0e281c302b601dc1df8923128a3c942cc939e82b7012c6a681c5038606340da815906ea3a9a047cd4d005a31e46ee804905b23bec3c08d4d005a31e46ee85071e1a1a142808ee30d5e136c0e1815b1e4a251448f808f23ca49e4701818d212208720adcc791bba0b6477d87811a9a141c78686850a023b8c0e281c30b32056c0c691e498f30b6477d87811a9a141c78686850a023b8c0d591e48f0331e40aa954f1b66019c3c054218d1e0d84a10554f82aa31e40ed8e0300d61e063c08ee2aa9b1cac11d5537805a4c4403f951182de2112a52c04f0d7a355470180631b6603945018928a5bf0b440ce839502ce4b7c11b548189e60552a33d2271b6531e663c8f0d1a9a346e27f81548e5b1cb49604c7985b23bec93a8ee30f020552414c2d91df614ac76386910386071c05d8041056237723c0c4e91a991976270815485b320a46c1954d008a128c3c08db318f238d468d8d4d0062039c028865d25b63974a338ea7290201d4423884505b249e43958f0d290e01eca47cf250f623ca2a33cd4d09f6553425188291b06011432e92db1cba3534a3387811b6601440738c791c6a00c468d807505b20994786465d8f021972a33c78118f220a46c1855b084610441618111291d4b6e0e281c7041e01b40144f218d2200fc96d92c08f03519c3c08e851052360c08093931e423b8aa33c8291b06156c3c08e850202523c0e38067064203323c0c55b0c1e17f46a687810a6e13ec0aa85032a9d1e0663c8e351052360c2ad842308220c24161948f1a9a03643c081c5038e3b8c272815528ce39741078065005201140208ec70a163774348809504ba3a9aa33c8291b06156c2118c7908220c24161948f1a9a13940aa8e350062036430785fd00c201d4422872b258e519c29b548f8c1e070c2fe81c70176011429b47818bfa1e0263cc55b0c1e07142fe81c7291e31e477194a52a6e380aa52cc791dc654444148d830086070c0e394a51d0a040415980baa94b3534a4080fd2abe52940aa555f832e01e2a52d4a51cba5204aa6804f108a1cac9639467a8ce553e3a18f0caa9b156c30785fd0a6d54de031951098f3156c30785fd0a6e01ac0338d4d009e36cc0738e032902529472e8c791e1a) (ReplayFast.packedGroup 6 0x39403a88450e564e0468e93da82b7003c003806f02b608c410c80550d86010c0208045005600540078017011e1a4c79b82b1096637046ea80fd0ea7142c03a44b3808a3cdc02a802b27e6211c422923b0e564e049648043011e194c348823b1c720b3400a80170d2610442fe86ef0cf61c9c6c580b7816e1c3a158cf3700aa023c6e78e251d7e06ac07e93f3184652bc4228ecb1d9e1cac377867b0ea63b4c35d892926b2369a0adc06f001e49d40ad806f001e001c0218041008a0ac407e84b30f823c22158c06f001e001c021815b0562011401588d904ba06ac03c8847247649e46b38e992926387a6b3c00f000e0114021802b1ace38948df8e3c9acf24fca4395811d9d24fe348944e91b301bc007800702b60ac402088d904ba372a46cc00f000e010c0208dc1008a373c01581b500f2142e423923b290512ce75f8dd5039e510475042b182b601bc007800700860104022802b1c9a370c70b86910432395407e8d6709650866007800700860714302860b251a099c1fd87b907ca06042e3415b801e4f54037c15b09fe056c037808f0a6a37720adc06f02b63a0441b8ec300660ac472c850b1dbe236407c86bd00aa01d410c8de3108923660ad82b11cb201540378e81106e3b0c019808f11b224fc03a8e31108e1a7c15f822f247609bc1ba83771bb246fc78a450b82b60ac472c805500de3a0441b8ec30066023c285806711b236bc03a8847108a48ec395936b2739142e252815b00de07140e3850b1c62083402180288a1701bc158815b1cb23a0402a893e8563056c0378e81106e3b0c28584a525b601b402080431bb238c43488db9012a35d475180531bfe543c0c68079108e48ec1584db981b203949138dae9aeb056c03788371d86142c25292db008638c434880411aea3762285c837011e14bc2854d75806601d46b3c847247650fa49fc8371d861a44019808f2772236607e852f1ded20de29a808e82b701bc047883702b600cc707415b906e056c037808f1b72236402780670a5e39f449f8e5491b336e441b815b00de023c6b388d91caa015472e48d9884610646ba88d905f939763588e5c927f36b40728a03127d39760478423083235d49ac82fc9acf36e441b806f1ace3ab473e4d679cca55846b380511cba039403a4e5d908a1cac99a8e5c9ccb02f46b3c7391acd36e641b815b00de39946dc80d900da489c0718da09b733b1c03680e51b713b1e03695831d5a39f4759c0e51b593ab6297808e9d4f371c0728d969ccb01bc0ad84a525b6010441b808f1cca14bc6ea4e6580de20dc0478ec7096536e66dc8d670e7236826dcc0bd1ace1ce446c8e7c9acf183c30285fd0c1649ec46c8efe906f20dc03780450ab635862888154906f01bc41b8db902b6129496d8d671ac136e604781c3038e036407e80bb1b7248d47324d619ac201d26b3c08f108e48ec3a18e649ac301546b3483780de023c3a18d4c82b701bc047815b1ac220dc0198ea70ab614d42854ea79c1e023a41bc08f0386071c75387431d5a036429780bb1d660a2415f88dd106e0942756c743011e3ab402b80751d8f211c91d8eb39df6383a756c08f0a5e3b6a285c50b02a93a9e047800f01563a9c91d8efb0e86383a753cea7108e4332753c1c700ae01540288e511b560be40664d61811e39e402b8d611a9a01d4423923b1ccb14bc29a8e7d256639d26dcc08f05120afc4888e1a906f20dc4884d61811e14bc2b18e7c82b701bc047815b1ac23a242978eea9ac3023c07e87390a5e3bfa0adc06f02b636e476b808f00ae01d4423923b0e723bec6b04e0f8a5e14d475f4db9811e00cc39c8d609aff14d475d4d618a6a3b2a0adc15b00de3a2475380651dd62366081922682b701bc211841905fe056c73c8e890a9e23646d04d4d806614d473a48d99dd6040c069421980aa003c015935882b701bc047852f1cc901be003806f00ca056c10c8e5d1c8d0866003806f00ca056c04782191d8e35346b0802d11b235ba6b0c007009e315403a88450e564cd438e800700ca018c9e94d4d800e013c62a8e811afe3964788802d1d65056e10c808f1d8e01bc04786ef000e018c0328219009e31540ad8d4d1af239446fc802d00ea2114395933526c60b3416c8eee9a9b3154003804f043201bc0328063011e1bbc0ad8d611a9a1b1c6b5d1ef1b25358604786ef005a01d4422872b258e35846f49335059a0b644ee8e0e82b73b7c6bf8e591bfe00b435e891b00ea3c64422815b05b1359e3a18e469a9b35fc6b38d6b1b1e13ac48d406f843201bc6a68ede9b171fac78681628fd7181420c841f0c161d6c3f5880c9a9b36ac73c8d79011e3ab498888450e564ce472880071dc63b5a037c219000e013c62a806f09d6362c0348d4d005a01d442292c71b7201a46b08d989b73001c034808f0a9e35847718e069ac31abc9b34d4d8d5e13ac6b08d67293a35326c5c6af09d6001c027808f0846106417e8d8b005a35bc6b08d6b127e153c4498d8711ca1bbc26482d90b56363a6c5c41908460bf400384eb009e3154047860f0c0a17f43058075108a1cac6c58da11b3e4e0493d86ef13ba0b646dc4d8b89d6001c0278c5500ea2114395841908460bf4047854f1b163a2437782d913ba3a426c5c4eb011e4ce454286ef0e5227746c54efb8d064b22037c007009e31547408d7f1b5e))) (q (ReplayFast.packedGroup 6 0x23c00f80d901fa03942978dad00ce489a00fc00d011e14d4037801f28c23cda00fc08f094a025496d806f0846106417e8251001a136c047853500de07eca45801e83f7023c019812d1d7e369c2a48eca803f129404a92db016e003404785351d5a30ec51a8c23003e13c42a48da6803f065c6fe400d80de007c006850502a90036047806f003e04b4294800d016e3aec756800718aa013c03a8847108a48ec39581fb00ca39449c08ee70dde1afc39482cd26d608ea0fdc605001a17f4307860b011e01bc00f85291d763ab46bc80b7025a3154003804f00ea211c93c8293267a211439587eb1dce38d44b9401f83f60034047801f1afe12ac49441fb803e025404781c5038618142fe81c7094a4b6c29a82b1005208340fd922701b212cc10c82d51d7d086625292db038e0714014820d043200cc03a884724764dac9ac44b3841a070c30285fd00aa395416ac649036219044dc89e904ce078c1fa8a6683f7129404a92db03f601540288d9e83f71064252809525b6108c17e80b7038e07141588029041a12fc00f806f011e14d4361872903f50ac600f806f011e14d4252809525b602dc2118419009e01ac03382d505fa0944ab081fb04c60ac40198075108e211491d872b25924f6c329823b1b3e152473042b19bea39347658e990d6e4b82128c6c3276507ee16a81fb0e763afc9ed8033140507ee71c81fb1d95086670b8e4d03f700c43a9401f801a02dc04a800718aa07ec027801f1db64b6c03580671c0507ee003801d003e315405b8095011e01bc3498423083208640fd86c325b6019c17e810d15fa55843778727096619ea0fdc007009e315400680b700de023c6bc850b005a01d4422872b03f508669628007009e315400680b700de023c2818d79005a01d4422872b03f61afc3f5806500c639446fc8ef323de4e9477741fb809e3b9c9c08e5100ca49aa006c06f011e015c006802d025a07ec62a92671afa098c6b981b500f22114963939b1b1e1b042a28d6b1b0d07ee047800d025a1304469412d8a5214bc2c8400d811e1ad4297800d098202dc04a812d13ae01940e381c5041e00a425184c1125104b602b842308320bfc41b81fb025a034c03180d900ea211439592c727b613242a28e61279e381a0fdc4c1185a49ac10c8e54801b1ad405b808f00de1a4c37786bf03f61c3c2978289057e094404785350a5e1afc37780570e520b3415882f905aa3c840068ebe85ab03f475942b1811e14d42978057056203f472a8e0f100647eca4142b180ae01d479088451c9a1cac401425180ae094407e8075108a1cac2a387291b360b3417c88031c2d07ee03786bf011e1bbc35a805709820254349842308320ac445480d900ea211c91d8729127e0bf497182570a5e0b54a4181fa85ab128c04786930dde1afc33b84c105aa3afa49fc08f012a22a408188d382aa14d428448a98386071c38680ba8cef007c97642b18d7e1bbc33b867905611ad6003808f00de1ad43f5806300ca007434986bf003e1bbc33d805718aa01d442292c70e561ca439282cd100637a448c87931cd11fae35f86ef0846106495c8007003a1a4c35f801f0dde19ec20f860b0fd61d6c3b4825725ca1c3a3f5c01d0d261afc00f93c08d6b015c62a8075108a1cac00380b700de22a43f5806911a6194c35a8d870556095c57548d380ae01d442292c70992234c2d68e0691a7153c2d68d989153015c62a8075108a4b1c395800700ca018c41b84c911524e042d68de89153001c032806325ad20de35a86bd1cc11fae2608a852ac2200a285c01d003e1a4c37786bf0cf61c94259c6050832107c30592be816f023c05b84b282b74b2491a92c0816f142c73e808f016e39e40ad806f0d2614242518837000e31546b7801d005a15144ee8e8913da3a42285c08f016e39e40ad806f0a5239d429780331cf2015c62a93d700e912ce05b8e7902aa056e27084e5296102de04780b709f613d4a5840b7816e019c6d08419094a025496d842305fa391c02a806f0d86023c2598d6f28d6056a259c0b700d637b40cf8419094a025496d842300ce0bf4723805500de1b0c0478d4d00ee21143958e3502b74ecc74440b7894a025496d8e4700aa023c0e281c7000e00a46a68535041a39d470d84f51d5a02dc6f6819f0a1601da05bc20d04ce39f430285fd0c1602dc0db859d11a619243208a8e816f07142fe818327de2de46e388d3035626ba04ac00f000e011404a8e7509ea003c0038041012a371c0218e1b008a39d40378db3288239c200bc6c3001e001c00a80170d261bbc2594095801e001c0218041008a00ac037815b0fd602dc454897704ba025402b8c791a3a359c49f8aea9acf47447654d1d801e001c0208ddf0a9e365a49fc93f03524d9444340959d76374c7148dab1d3a1a44072809492ef003c003804502b622a497b8103125314240aa48d983ca2d62454c00f000e011468640b780de1fac362800f000e005c04786930dde02dc97147eb9152056c0078007002a005c047806f0d261fac0078e511cc204b44bb48a982b6003c003804500de023c11880551a1a22a4096956111b22114395938104761af477348d9801e001c020802b00ea01dc0d58ea69153003c0038015002e1a4c3f5c6ef0d7e12ce33d80b7816e1bbc00a8017056310442fe872511521faa10cc0550462) (q (ReplayFast.packedGroup 6 0xc8c2484f298672509a792c7790cf53c8630085389e3312a4251859a9e2b11348bb4f11889a0fb49c54f0d88de34c277fc45f24093bee21782a09b371c846cd42a5885e0a9277bc0d9019e030480d4ef386060bfc03292f69ddf1c6455744cb8996143a775c28301464d4a773c5670e993b8e18e831b189d3b7e37f8e909db712d49294ed78d361c3a769c9310e8d3b3e99f87e29757033c5d54ecb8d3e1c3a122c24506013b1e3c687fe9d871c642b189589d7f15dc75dc629096a166a759c6690e1d3ab68e1954a841318bc22687770411391e314927e81c3038472380db01ce3fe2753c77710262a12751c57f0c213a8611883b69d3b1c6c79141578efa18b40ab4ded8eba37b274cc75d0f993a4621e82a5267e1fa20abc15723993a263ae87e90c361df46494d259a4a1054aab4e8184620ee273ec69f244120d62349422846708d411988349cf3018c0c04e7588d254fa738c46108d2337a734c3910d71399602a93a29cc304940e04e5d82f6241a72cc66d0ce61c9272ac6cb0e4d39462be87950eda36ca726c94b238631e2723cf4f1fce03c480e40e19e9e3d140708f929c6b0e4471a4e3d883a0b0271ccdbd1aba036c6c94df99bf23ffa1b6c36d085138d6230839705ae50aa718c3410f3a0ee2714c6e704d908b611685fc9c4b0cb48de4e1fa38a554a70bc4db0db5383e97487669c0f10cc3f24e038f5620426ffc431085e2f2a6fec77d02a20e226fcc0db1f4d37d639192988313204c3ce81890fe137b610a83849bd309041dc413982fa13342e441358272000c09a4de38bee181c29f4dd384ea374a6efc39b05b9377637f8275054102e605c81d09bb302fc5ee4dd58aee4d2a6e9c3370d71373e0e2834323d11b8e371877b0f91054e0a08153005136863148da09b9705940de48638cc2218a6d5c41d081e108c6d54dc7848609b26e1c1731761370620e840f070936e628785290a1933665c8816b19b136ce1a2875a91bf1e6c46f4daf868600a26bcc70b045a1b8c3bd8d788f8b1dec3e24dad8c5212d46bf859a9b5747fca0184289b4f1d743f14da58cee19ec01280d09b4312d429b436b86d610a26cfc61b0dfe1f9a6cdc7230cf5366625a923e9b2f0a04a3e4d8f8ac61d226c5c44f01720b1a6c3c72128f9246622589189aff181c29b4d7d82a216826bcc4b70d4d35d625a85a09ae71b9c3e64d6f86da0b223d0c7970f4219ea6b5c44b2361359e10f82709ac711a4a384d59887e505a42cc0dd10b1354626f831e9a9b015496f4d4980aa4f7a6a2c4e92955277627489dc9a7313cc9ee437d89e60df249fc62d127d07ee0f381fa9a6b1a0451b415b8d1e056a59cc475167134c622394ba9a5b15dca784d298196340a5d1c2031745064601781909a4b112ca614d2188a2532268ec449297d150627f8540991f016c9ce46ed8faa1bb2484c7d5121127b619089ec98f3119485346b5889a1ad262ac03f2905200e030880298930ca46244c3b8c3653f2616c447296d309627a93a6807b00f48df4c0b8d92529a429c44f10a52466316919680bf017c48c4b79a3ea4ad2487c1c3121d12ce22281d486e31a7c259411d86e20472575c4a525b52a3e2238c0a950b18cc6474a3580da47c2501c04b23bd27b623b8723048a486a4ebc56129c125de120932692e718dc23a880c8b0f18c42c3493f82ae1df42cf4929889e5352469c0ad17e522ce057924691531e741dd4837882e102c19782c28a2f11cc28b47eb88be1c6c18989588eaf17d42ff87538efa535a35ac7770fdd194e20e840d043e0b0a2fec4490bf9183e22483f1043e17f68dd94be8b231e6c3e34549907616ca285c70d093112fe3cc92d08967010c15f822e883f1a6c426431f80661a0c8f286af0d064cec019891f123a48ec96384b10ba6250a16ac0310d0a479208ec11d0ead0ac602a9334852748ec93c88b284a31bbc10cc6c90e4907ee0ef81eb15b9056e1b0821c825b003c936410d896a1442081c7250f364b5205bc395047901be031818a802f018c06b400d811e108c20c800d002e34840378d45020604346a086c3016e0bf42a493b31aa102de006806f1a8a040c18f808f021a350429a8d3d09da129405b410d801a01bc6a280171ac5040e006806f1a8a35243a18d3480df0034756831e802f003418f808f0a5e003400b80671a82018c69480651a621af4027808f1a8a138c2a29433123635444738d59112a1b1c40182cd1e1a357200bc00d063e4bdc006831f011e18142fe81031a8a1924320806f1a7a13b40aa85090a22129400b80b7a5b6095c12e80411a5a34e4a208d24802f129432081c50386071c00b802913d2077c0f180b71371005e69a801724c102de1068a67012b0fd4133406f838a070c0e384a3008a4a04014820f13d2099c0f181df14ce0fd44dc401f8d2200fc0ad400d811e003400f8d0d0a52561200fc00d09b602dc04a806f011e108c30284190c16129436192db003e001c035806705fa0944ab0812d26ae30942e3810d09f63bfa086c10d0832108c17e8c55083e1ee41db8af903f615246fe83951d4107ee6cc83951b4904b6252809525b6023c0068529025a13d4726412d80de02dc00684a5012a4b6c00f8c55000e01ac033808f0832108c17e82510a5204b436184db0c0a182c0fd87b90b8e4d5a0fdc4f51d964f44611401f816e) (ReplayFast.packedGroup 6 0xbbc8f7821306921f2c3728d9b1ce307b45354df981b2370c2678dd9a3660cd26e1c4cf018a111423892e09a4b05a46e14d21a4c232f20a3c0b3028e0742604cdf9204d133e267940e97534af47a380f31f25133e26780c508e2110c7f384928fdf036496f47098e121dcc3f744cf899e503a44dc22f008e0702267c4cf018a11c46988650899f133ca07469b87de089413344cf8ca203142389557282e133c0f08c1c899f3b1c32883f5092e0c9c9ee8275018a11c4249840d061210e43e7957303c2376460b8467099e509c19c817326d621bc0ee44cf88ce1e7474083bb02ca0772062c69b0a1603145d480c518ce1a6c267831b03ce2ee4ab68cbf086a48940468a57024a296c37c8a850eba114c1a68cdf06724e2c90f8c9f04ea544c05f8897113621b444f88af03ba0b741ca83648d37031434d8ba983da33f234dcba9292e1a6a5d4c4cf018a3464633831b0dfe1a6c2598d110c362ea469082751812327a5d4c3f91751348668c920b1d212ea62598d110eba1d946928cbe8d3703140f38bb8899f0314171c1e1183d0316171850b05c6348452d86f9099e117c0628ee31d85133e78682e31a42296c9128a8514ae40240628cc70142299c5358ba91ce204ec01487030d3618cc095867b0e32030495b817d099d45de23c8428899f133c3cf85c8a0133c3469082e3244a02840628a6714d62ea452b8e71027600a452d8703150a1a6c319824f82f60f9c09587a10cf6093c1de4a21886e2882786c0c505c634849128a571ce204ec5428b6d1752299c53583fb26b139c606293049a430314a074a218c3a4022062cd21292e0b8c6908f0d1a420fe417184471a420d348bb956d14b61be4912808d1ce2125c18493db14ae04ec5d48a852afe28849f780c5147e28ec9ac53ef94ae04ec5d4956d150a55fc9128a09140a4d62510c2e322ee2a14690956d244a295c09d8ba92afe288450e9358818b1f4438d80c4a7b7310c63e8ca50e3609d421a951ca2ef0b8c6908f0d088e3b1c8bb834d284e11943e893dd0e360c5406294170eee445631787f0818b09d419c843528a603740624ec783c22f2a690c2e307ee111c3e8849709260c2422b846d08de4f6c3288ec7150a296c69092250df2445404694330eee4fbaa19c275285710d4773c33901890b8e1718ee703da33ea773cee705c646cca0754258d361e12773c2e303da3b9a0e9c631028e074a80ec17720393b9e771846b1dcd503e0f681e1180123464688c789dcf313c37f8ec285c73b9c17191b31fcf0fe43284ee7a9220b8a41ac77d28ed0b8e7f383f91fce125c184883518ca07842358c1d088a124c2378c9d0e3609d405f82e3114a21d40ee8e8982ca06fa41acfe7106a07845e584450966124c62e846f185e554c4ae91c71876507461c48359fce3b9c41a846f2aae124c2229416906b1bfc21e8497061250942228493082a20d4638814917e634941c1808d1d120854a07542783c22fd2773c6ff087a125c1848fe7064e50942598835192630ec4a58953238624c49048787245a1f2c7738154a84b10f441a93dca82f07845f5540fa67e0a8a9f0c95d2aa54f760f08bdc9fcf44549ee93e107c23b1c88a8fe727b9500e0b98f44a7df079c5c453e1887a19442228493092e11bc184883527b54f760f38bb6a7b7079c5be4ec783ce2e4241ac71b0dfe20d444b892d2a2603d43a440b9889e02e2201c4651d8d0a3621a828d06ba0d4420153d78f46060a9eac5350b414f4e2239136a7a310b41b253cf881a4c0a9e0c6b10d6e1d1a0e9c0b503a508e610593e104710ae615c8334a77331c41e28c7ca74f232c8e18efea73f10cc3f3539d8f2a15f42e152d38d9a4b4a9c5c46308d6337a9b5c275086a20c23f4c4390fd14d961f28976a6b3114c051849900521b7c125826ca66b18ec308531181aa1b4a985d57f04d93b9e36a8ee6a5db471c3f1835791f620c41ab82a0a44f48843779226a5cb09d421e87cf11f620c41a88ddc9d0321bc439883111460cdc74082dca5c30fdc249450b88a2142a095c45102552eae011801d17554b7e2b18571222d4b4604486290a7e4b4429e40cd804600740664ea1880a0cdc75082dc81a3008400d80d0a5b71e6c9bb52d78f3a2042968c4b50ae14b16221832d28b54afe0bd83b6a5771eac9bb52b986920ee295bcb8f19e9486e190824108e6486a2c0c5810eb54ace232930b074d4a363ed834b085149fe33786750e4904be3b2861b025e330a3fcc7110ff149ee1968cb987ee32e2935c71b171d499e1f28443065a54ea74cce99217d49861e28cdca47f1e8c3e551378c5644da80dc405066e406a91ac7190e3a327a913c6610e4d05b60b68f44a3f70d1c1dd51f18ac615428f7c3e5077147a627486bd23d51fb631787eca3bf1dd43e351d1aa961c4418351c584620bf23f6c7070ee61fb2701c4751c05126631784990fe21c04383940ea37f1b0c33d51bb881a0eea8cbc7750fd946368e19552a2ef1be424c4e719ce231f42328c9ea19b1b9c1375091a122145a853c231017a0bf2848c41d12ed40761a3897685170a2c35c501b877208c416f429f880a0d4414f4ff984ea251a7f3c4651e9f1bfc18d8ec29e8b1194a6f4403918e255c3f142e98ed6430a172c2e921590b86172840305c13cde3c387ca8ef31de43b58d9a9e5b1a543c2449188de)))) (q (q (ReplayFast.packedGroup 6 0x4d5a0ded13d0092012c1c481bd20a642a41b08b84a85316142c793230092414a155d4a50f721ed415591310a0642f2155d4a50f721ec43da913d0dca0aac432c5850b1e414c02486e726450aae3da87b900ae52941558905109e06c4a1a8fff0a5644cc320c0fb00f10aae3da87b900ae0aac32090d2855752943dc87b10f6a44f412d825721fe42a4347803105563ffc295853522661d0489c4641a94a1ee43da94bb108e211493c872b258e19047ff852b226606c4a144641a5d6169c35e87b90f6a190487f8c8f23ee200c813838f10c91906a5287b50f72200c1668641204e153c89d93fd04c244e410d90a88c8306c42f4863d0c8244cc28381050ae152ee02b94baa7cf00b49f354bb836217a432091330a563ffca1ac02d286952963dc87b51f4e52ec87f80f9294952fe0cf85ad0bc952963da87b922561ec489e8fa7184a23744278033294a01d402b8053226241cc37390bca9771ed43dc912b0f6244f47d38c2511ba213c01994a504b6434ca5cc05529094bae35e92eaa94b1ee43da94a5225552de8a884dd22d5196e3b3865b28994ba6974821ca0a30d8482854b183363da2894d12909ea3e7aa57d1c724f952ae311905ea94f21a40e654a589ea3e9aa49cf8f09ba3e427d9cf9d09ba3e7a7bdcfb306ba3e727bccf7909ba3deaa48c32b092d034622280d08c0f181c2fc859aa91f18d4a5c54898bfe191aa41c6290b35410e3b280c7208551dea3b81b509ea44aaa3bcfb71f4e13740d08fc5217a3dcaa38c5db02a951b60588331058951ae22092ef0925519e310859b0bfe192a5bcc42d06321bfc5bc47f190461fc2a2dc011001e2eaa0b6c33902d9125622388230929513e19684432819512641092f8a6171ddc985544186321202930c3af0c32185456c93d324c150fe12091eea8670f1424053d390424f4aa13c47710154eee3619356a7131c04a3e530d8fa209d49869552a03b11ac0ee4e3187b638c26fec62d29e135160188d449b0f10c46fe470988a21c22692c4631a49302e1f1901c8b030a146c3415b8076056a211c34b0b0110460358c0a801b108c00686f908220b1a0b7c0632775016602c816e972f10cc5cb536188ca4d82946c46518ed43e60e2928c845b1a541164c8188be116c22c8c80a0130e14a4a83829dc707c47714f4382fe4e221c5c63d071537f621d90f8951b07c4804434387e637f2075c5d50bb62a32072c13d0685037e07080e501be03ac7a340f781fa03dc7a1541780d6135a9f7c019001e02ea9edc6d10cf54e4e67885cf19ed4d664668480a61711343fa4317861a314a188c311062e30c2977c41508160e1296fc14903814af631987f4a56f110497752618c2e186456f50f9887e31423b8c63d21f10d161a28770868715fc1a1522b8d2a1a641c251978d2e4c8a888c46529ba0e9a87cc65103f6079455a50c383d62b2a3b7c44d0ede1fd2470c20d11c1408e1f791dc9e1b08347865017815600a21a1c34328911dc63b890c2a01307944e94fe78c2e186430a8c129e4b102c4084f0d841e099a46cc1f103d623623d3c4750f4e4ae21b9c431085e10cc5e6436b86e60daa5d1c63d174607cc56a81f7157d194e32983ef1a390ebe0f781f1075d3bee2178433141536be22581c323fe36bc2144ef7815e075a771c1eb13493a9e0778c229d0318f498281eb03e22afa6e1c42f08662bca6d2cc27087a3222124c3e70dbe0922696c01b001e0582692c17303b91dae3b58f249133544c44c955299b318ac8cb4cd188b61f4418c842d04ea554c4ae896511f64dac4208efb06a2120265bced312c12eae92a81c094a3077c5b84a3fa41a1f9a4adc71d203d133e19c936a849b05ec12683bc804b00946e184cf23663b8a124c24904dd1fbe6928cd88f271a4c91042ed8c5a34b2068c62d260503160668da4804b133c06280d901a20bb4740847717561e4c7538a850ee61da43f7880b0e421c8c6cd8677260a00945358a3f07f63bdc06783c51ce229423f7c4cf0f262a140628ea71d0211dcab980d105da1e743cc87b30f621fbc4ad8fe68fdf03642b8856326ae43e4885911109ce334467383c5196d1e4e06284cf01a20bb43c9930507f648ac3f74e7187ca090485685169753018c0c14793818a3a0426780d105da1e4c3cc93051ce22ea43f783fb1ae60704138941d02963bce35187849753036423b8bab0fb21b9c37285710ac6366c6d58ef317513b1e34f822e9d03034406c80d3018240826fcc06924bd0bb6222945a81a3031406c8dc31d0237e423b930507f6034440582ef05e63c3417686e70ae2158c76380e31f9d0bb61fd87ca81a339c498281e7018a11dcab982cd099e03643c98fe72046507417680c1099e0314190863107f611dc06c903b2012034480b8d7281a303642b880d0a0130fec8228737207215c48048d7285db18c4190847727260bb49308601101d3f9e3cc84770fb23f9a930d1e707f6074c930930b1ae549860e991e707f615c41368537940608bc34f85369d8f03642b885631d8d408e062879901b21b9c12d826126ae15c42b190e7039e45ac7e7803123d1405e177826d0d4608346cd5009901e41142ff8731208219c429494f09fcf070c22991ff09313b1e81b8ec7204503462b1903880df03440374f0d83da331a763c397202d3a066e180c508ea1e7494983e51bf2) (q (ReplayFast.packedGroup 6 0x395a0e5c7391dd106f63a18f0082cf3b8476284e11a9504de34186811da104d62b4949e825b111c3f840998b161a343b34035889a1894a81400b80661a2425840038016136c3dc87b528ee1ed40058523037a000c02887b1013200d412d84f51f15040e0de85951f8900d63da87b100a2002c00181bd0a46026427a81371fc63e6c7c0803f006902668b090d91f6e452c12b825b28c242bc884902b0062059c440948680071ed43d887b900a2002c26d810322c2000c13081bd28ee3edc857914b006242f40968170800702648a884db221204d4815805b05a206f4a3b8fb7229642f483b83951a9a08dc001889126a205d42d392d4826b51840de914a825b0e5483b41038f6a136c27a84dd020642f47e241038f6a014400587b909ba13d426d812d0206098429194771ee63f147cd9461072a01747ad82d1046e224445d83d108fe3e6a096c7b50f6213d47f141038f6a01442c584f5025a0d740818f72825b1ed47c040998ab6148a005c7b5001602640968135181104de12b8f8a826b13eca468f8a825b439ca468c088133002c3da80991811040e0d081368133002c3da80991e1213ec6ae40998f6a1ec400580990396040c26d90bd026a014437286c10342086c27d81cf041a527c2c2813706be41649ab84a30259086e04c87b50f62002c0e5810309b642f409a84a300a21b943608f81041a527c2c2813706be3d949ab812d8f2a16ec096867a826f0e541e788b7026e1cac32b41cba32213ec7f1410380a21ed400584db217a04d41ca86e506ba1a3c08193230b0a04dc0d083ce826f22e445b89350e56196a09ad08309f63dca096c5192521040e015804910ca05c204cc00b0f6a3c2c27d8d5e8017128c26d86e50d821ed4295800b28c204d404c841b08261f6c21287dd1b7e040c33d8f39041a083c29482c91c8a39bc1838f2f053a0b6c4fb4099826a002ca3084db217a01443d887b501323cf47098dbd034252347368d5d072a00b46a681711d2a0984721409989b6002c04c800b09b61b040964135801614ac3da8135291a3fda09ac52b0f6a014426d800b217a3fbc0d08d930f6240346ca8395013200ac02581711fe9026603f86e50f621b0499185270a3a4a44829407f8b764b5201ac35d290e221445d813480171ed43d88051043614ac6c18295006a01fc02a8099005a002c446889324f20efc0e5400b806a1ed429580990f62014414a821b00fe015409b800b071e1e748fb93a3046e1adc16680d522f904de016807f00aa360c26d949f0bca521c04bc887077e0a62005c0350f6a14ac04c802d0f621b940288295043601fc294851d00aa360c36084bd001603b40388847109649e445d94870bca098404b8135069e08bc00684e900aa3bd46119291100e48643d680d50b7e0b3483d8395046d002e2c287b50f62360c028800b026d072e038948701de072c2f2400b805a0154274917900160a66076807080170d7c0168847109649e445d948707a6179400581cb84c2025a09bc4e920ad04d623f83d2813313a4800409789d2443a03fc4e921c500d614a87b50f62360c3728051043614ac26d87b91e9a3e2c7e2803504c217941ae868f006e3adc10e838f072a21fc44188851ee61cac42b88611176200c1e980370a523f7c14e813500fe025c0fc8098826b14741668d5d1abe3d6c09a8f6500924c8c94885bf079904d62c781cb026900d67c586bd1e9a136c1338f9b0a52527c7ef85850a4e147414c8ea71ee616d47b292a9239a00d41af857b1d6e0e3c09b8f5b00c64a1209bcc8f098e215c447400b806a0a6442a885f026e0c7400580969d6f4aac8fb45b59aba357c2da92909d4f16b448b8395112222ec938941103e2178a2dacf9b023616fc24b847f1d4e018c0c5838f0b6a47da753cf4d1f3603cc08484c316550a560d98050843714ac12b825b0bca360c29481b3043600c4a438883110e215c1df84e90062443c80080ef052a4b0c038421b9f363d347ef821b052a00dc441817110ae0e3c2638f5b26561cd47f04d839fc613a48bf4c23a21e438c8008ea722f9302660484e909f645aa604cfcf09c63f12432c1b5035a3d922f2cf8109d242da02cc05922d613b48a5459589ea452a291c5231f6e13b47e7452389f613d48a842ab805a308a0dec4dd09d23eda02cc4c109c652da028c1bd294a1ee43da84db1f4e13ec2749133226214ac2949461217a52347ff85952272409c83990d3005a014403f819f00e2211c422927900b2086c1688522837b1ee43da8fa70f6a1ee41559073033e30247ff94650f6a1ee41559073037a44c42d6819f294a1ec489e86e5109649c443285e4981330243da87b9294a0aac83981bd2262067c3d8913d0dca1b9ca1494bf1b062412604c7b50f72529429580fb226506f63da87b9294a1b0428181bd0b2a14ac89980e7071a409a2cacfff181203c4a309132837b1ed43dc94a5055641cc0cf8053037a44cc295852928c23ffc89c9027005a01fc039884710aa025c14e82990a4742a413090fe837b1ed436087b10f721b94a5282ab0a0641cc0cf81bd0ab650d49918eb71d72165429194c325211656a5286e50a061ed43d887b9055641cc0cf81bd26461b04a1a85950c523adc75c94bb1116530e2dd9356a9771b94360853d25aa222428c87950ced50d6839819f037a4c8c3149053a39a) (ReplayFast.packedGroup 6 0x131c611805f1ca63b9402a867f0e623ba436386e11de1017e26386a509461f7430684270c0617ec10692d30d92017c79a873100f9017e26386c900be3c8c731867f00aa1b8627f84ae80bf12ac398873700be3bf4978852b112636141df802d08fb13fc6a442bb85763a6c26386e11d3e1b0c364826f08fa3a92370c2bb1d36131c37086df1d491b8615d8e9b098e34ec72580550daa13ac13786a90fb2308c75587311d5e4e1c48e836f8e560dba15dc2bb1d3e1b847528d511a751b8669d82bb1d3e1384725842508361f6410682610d3239cc37586e10d7e0bfc75782d30e323242375ce731c961f7421287db08361f6433d84d305fe3abc16987191455134e3ec8e5887a7109420d871105a60bfc3738a1a85771f743ed820d094a0aec7528699237d0aee725820d005634ec02a82bb1d6a129436a826f07a61b2423eceaf0e62308c75543d38d061aec69d849b00aa082c3ee87db0fb2083433d869f0d463aac75894bd0e9e247c48e89150e561bac11d83d31d5d0aee25287dd0c1a1f6c21386030bf61f6485e85c10d9a4b4c26d87ad0cfa1b941c7823d1d4900ae4428261005634ec7258ea51be6015435882bb1d6a11f42698e9b2796248c1df819f122d134e69d82611d4a11f435887dd0c1a109c30185fb041a128c35292d31d3e3024301820d094617ec3ee860d084e1a949698e9f1a760984752847d0d62251475884d3056a4e1c75544d38c06083425185fb0fba183421386a525a63a7c5b68dcd005e355223ec4f709d63a6c74f86cd098d0aee0158d3b1c9601546f9888504c23a949b188930e560efc48e82bb09fe34d47588b6d1b9a00bca2a42bb910a09840158ea51a760ad4755847d09d60aec74f447d8f0e24d415dc2190e623aba015c88504c20aec4a7802b1cb6380402a86bb25e2067444983bf19b63b14019807709b6059c45f834f09a6323cabf822f1e2e198423e893289a7003c0238ddb09a64d5266dc2611cb64bc444983bf033a323c501834f117d323e1308e5b00aa0acc190832f1b0200b403880db01a636c2015c885057600ac6118c8f0e62397a647cc23129e01549788893077e1cc4702819d117e0d3c64789171d91323e6118a0305663614016829880bf395c72785291cbd00ae15d8885129e1ab4611802b1cbe37ac731867f19b61b6c48e92c700be323a66dc4eb191f0864729402b98461ab402a807b0e5624740158e091c0a4e1c27582191bf5308e3ee87d7184500ae02a807b0e56247444983bf0d5a067445f834f09fe12bc03b9465270e19f4015822f056a0acc6c242198fba1f6410c494f84c2352c6998d2b129e31ec6a986c91a86139c48d4c7b8fba1f5c3988d4f18470ad4765494fa6c61cac48e87dd0fb61f6410684c71a7e23546a184a50cf61a7c6a7873109a31c946a942bb910a098415d84d11a9634cc6958d5b0d624fd4366872b098e24749568d3e89a312943ee860d084e180c2fd820d09a2396c6f58e6b00a6067436692d3098e1a8c7278e6718f6245a268c05509a21aa43668f1b1c224fd40ce88930e560efc48e84ff129d245e27b94a289a3015425287dd0fb60834263867b0cfa1a8c48b84d10d62015405b86db1bee3834611891e89a3245c7008ec51e2e067401984d098f7211c611d23b1849245e27f83cf89ea3b1215dc88504c2108420d83b7079e131c45b82bb18f6245c6a58d33283e34fa48bcc7b122e308a63dc7db0fb238047088dfb1bee0a543d685a709924e0c46a4917872a067463d891727ea3b8263dc7db0fb222444499351077e4dc403b85a700661eb476a4c239cb637ac7298e4f033a1a0c81f43cf8576221413086a9079e396c6998deb1ca613aca4e819d09d6519403b8d6d005e0acc6e28b6d1cce4edc604d49912390f3e35482bb110a09841e786c71e36356c7088ef109d64fd40ce88930e560efc48e894fa8ca01dc9db8d91005e3cec1598b6d1bc90f3e35482bb110a0984210841b076e1b4c1e783951bf63824604891d0e561c7440143cf8c0618242e286a927461cac48e88911176198413087dd0fae323c604894f059a0c8438783cf18f6352c6a987311a9d0f3e35483cf1a964e1c6a743cf8cc21aa40ce91eb18460f3a647c6a91dc2323c9db8ef50f5e3bb2647c4ff1a85253e35493a30e562474130894f181131ee0ce84eb079e059c1a78a0298470d3c015822e981334ac70084eb276e38543d78e0c929f302426d894e981330246118d531e2613ac0aa4c238fb21c6c2d68cda981316b463d488584de1b7c44248b99db213846af4885841a108420d83b704de1a6444287dd0fb6131c45c867a926b392c6f98e9f12363ad245cc4a5116e1b9c3018609094a1734210841b076e1f645248a7b15121e3475a8e6b072a384245bc88f1a7e13a475e488f89ba13d46a148858fba1f6c30187d90d821eb4675867a91070ebca078b2d03c62b72432c8d9251e21860f481df1801217e39c8f0090af1e7c2e1485589ce13cc75e48078e723ce23f8c7351e1d1f861e98f128d1b1d3ca00465b8d9a17043d646578e72398a2f2c75d0df21f822dfc6c90e5d16ee39b8e7e8b6b1cdc73d86c91d1516563ee87db041a131c33d8ec50d4600f478b45238d8e1cba263c7dd0fb6083425186a50cf50f4e166872e87a33c8c2948f0085a31cfc72f42958d5e1ac4729421b8e86))) (q (q (ReplayFast.packedGroup 6 0xae3ee842508361f6436493a105fa1cba005c00104c6396c6a5825f07e200ac700805f02de3b14501800b053313a4770416f89ea352a02fc3f104c6352c02a825f1d061f743ed820d01f2017c762803300ea211c422923b0e564e047898d551dc21294364867b0cfa1a8c9da858b1e2d017e501800b1dc2246c02f8f1a805700041f283f107f6098c72d8d4b04be3a0c0158ec5006605bc27a829901f2514214cc4a51a9601543ee87db041a211c422923b0e564e0478986c90cf6165433e82291bb64ed408d943c82df352c76280331cb63a0c770816702de1af401980550fb203e4a2888450e564b1c11d92eb059a169c9c2829587663c6a0b7ce5b00aa3a0c212841b05fe3c4c9c0854f112636c41df806327ce01d49ec8d808057280c015805f8f6e3c7a015ce5b00163b842638e831e361b4c0158d81005a03bc4ee402b80163b8426386a90096128c106852b00aa3a0c3ec8ef901fa13942a38db100c6020c014811b1bb600bc03a836f1089002e2638e830d923c4c0058d81057e1fc2005c4c70d923c4c74184250826023416385290e763be2000c02b0576000402f829504de396c0058f1b095a012c14c847d02de376a14ccf1b25e2224c1df80550566360401681b5053112b6005860d0bf63b1425682b5056614fa256c0331e364bc444983bf00aa11f46ed81a909ea01da23ecb6d0f9105be0d4892b117e3c5c1a7957e8017180c005820d0bf61f74306842708fa3b1425192d31dc213a423e8ec5098e1b1c7898603001608342fd87dd0c1a109c25192d31dc21e7c3d0816f0a9e36c4031811b2502061c041818d1b0200b438e91e882df153c6d880551bb64fcc42285451df20704082816e88fb12ac01984d108fa3524423923b095a3c3c34484ae895b0ad45b684ad1bb511f6255847d09a3136c85e816688fb3c5c0198c2500aa11f2257c03300aa4b2423ec8dd109e4f7a005c0550fb61f64330869f0d4608a435282271e1e3c5c762803308fa3b840b386bd00164e8c1c787ad0b4e06d414d447d9d8a3c5c02a87dd0fb61f6485e85c109b61eb41c7800b274608dc35b87e0801700cc446889324760efc01e800b00ee376c2c2818d26350f4e77084e900e90a5636f820d0d3200e4130805f05761f743ed84c70cf60a5475e8033116e0f4c3da8ef487a7394c77882d3a5e2224c1df8d48852b180c20d87d90842182414a84e107a60ee416986e7151229243c685c314f50b4e7358e93084a106c37384d305fe3cd41698a1a87a70a5427085fb0c121ed43d886e70b3629d42c58f3e852b0a5476a87b51db10a5672792f1112623941d9405f800208346a582610d321b7c2638d3f00721f743ed867b1a6e34cc3ee87d9111e0f4c26840398fba1f6c25291be80030aec01586d504de017c14a8d331a7e1a0c01c8d4308fa000402d8d2309b2356c1cb84af0b52136c63d93a11aa512be6ad86830d621f6c3eb891f123a48ec49c84af0b4e1e443a784f309aa355c2588d270d46235a257c06b0dd6493223ec0391a861ac43ed87d90b2e2474395807b2746356c1c7865a8073235434184df00c212bc6ad86b10fb2247c48e923b0e564b1c11d93a309920b341c785a7270a354c2a78d2300c64df468f803925910a5602f86d504de0aec015829508fa00cc341892488fb13ac3578e4f08fa3b5437084eb00ae1abc3ec891d12461cac96383bf04764e8c26482cd071e169c9c28ecd0a9e36a4031937d28ea35da23ed2f125b2221214ac05f0daa09bc15d802b041a0a54727805508fa4bc4395891d09fe221635886e1a70e308c764447d9d7a1f6c3ec8ed50dc2170436690bd0cfa1eb426d93c8852b0aec015868309ee11f449a88852476247c36d85a9052a13647354885857611f427b8683129e0efc49185a91109253e15d847d110a01540d78916926b13dc34186ad0db6247c48e923b0e564bc4442cc251ccd11f627b8683006611f435686db2952247a23ec6a309ee1a0c3ee860d0fb6109c30185fb0fae083423e84a50cf64b4c35486db123e248c91d83bf276a221446bc58507021e1223ec4f70d0600cc72985a912460efc23e48859cd6379402a81a9122d1b863ee860d084e180c2fd8ed51d7a1294969405f85761b54137805f0dc2221446b89350cfe1a046118f26926b00b4492c1b523c922164428599129d235e15d86e1124a06bc46b49258cfe1a04490cd8d0a6a3c9a46bc2bb0daa09bc02f86e1110a24d427580570982131c354802b095e16a448e89230e560efc11d8079059a030c06c89250d8e235c15a82b31b0a1cc46c448d78b52248445d8a03069e235a492c6d31b2236ec0318924926b131c49a802d1ada0acc5b68e67128a247496383b31cd61b1c73185450a56395a49ac1b5126a479415a868116da399a442c8851b8a00bc6118934910b06d427584c70d521f644428a2b09d600bc6eb93211bca1b1c2a28de0910b06d426386a9181214ac4424c0989d61f64515d1e523d619fc38e82cd01aa308c791494f89d6015c26084c70d521a9436a87db0fae527c3c2850f069e087c1c0852b0a5215ac4428935036a01dc8f5884b059a22ec46bc8d7066924d672f81b50cfe4792442c02d005e3592370c05f0daa09bc15d8d33098e139c9908d5b0d8e1b8202fc4c70daa09bc02f8d430dd71b24370cc7b1aa5017e15d86d504de) (ReplayFast.packedGroup 6 0xf4e25184a5116e0b441e984dd09d234f425344ad89e63eea1e9c2d10946129445b83d31a82129a1e9c2d10946129445b8d0d09ea0f4c8a544a782060f4e25384a90c86191430842d185a2129425183d31f52138c7d543d389da13747dc42d189ea0b421e8c4a509463eca1bbc9310e890dd625284a92a8d0dbe3148f18863f129425186e70a190b4625284a309f613a489f40998d1e00fc97480988577014c018819d00ed0ace21e86ff0c2e1f9a158c0c714390a6601f84b0825b189409642958162043a143c649104d097e3988ee884ab4f0c9bf421b9d821d0c76241f383de2b220e5c7dd0fb20bbc72a41bd8e3204de3a58ead1259046608c8d4309f63b7208cc4e909c6351a07ec2991a9500f6328877127c62b1a015ce81260a2b1c0f48b2c801707cc5d18ac7165a07d456e4001800200ac26d93790056002c00082571a8613fc770402b8002095c005803d1dc2094c73d802b039500f601e800104a6095c10686d100ea1a7c07e81bd02321f743ec8136837b03e474140fd841a000403a869f0da2094c12b80fd1d06046674387dd0fb21cc43928e8a81fb000412b8255007a083403a869f0d4603f4368811882df1cfc77e41198fba1f6408c81378e7e1ce43928f22823300cc7528f17036a3a149bf40fd81fa002c000825304ae083475e8ec51cee01d434f873f1d9103f6005800104a6095c3ee87db041a128c35292e300ea3ba477087391cf501d63ee87db094a4f6a005c00b007b000412b8d4b04a634dc3ee87d90e7238b46a9400b89d20004129825700163a0c12a8ea500ae130403a811911ce213c01e802d1b0206d403c80fd0a563be208cc00b0002095c03a84c70d9e0a5203ac4c100ae002c00082571d8a00cc01e8845258e211c91d8c2507663c5c78d87af1e3d00f6000825304ae3a0c07c83d280571f743ec8e2c8017000412987dd0fb61abc275800b09461a94971802b270e00f403a873907a101d674385291cfd00f63a187371d1500ae01580010016131c3678253123a4b1c15984eb12460efc0da93988057000400587dd0fb61a9425192e304aa094c73987391d5d002e275831f00163b44351800104a639dc3ed87d90e7e3b2439c8ecd1cb22132005c4eb0d5e000412a8253001639dc9db8923077e4e640d78e9a8017000412a84eb00ae094c01993ab12460efc48b8075035e03e473940018002097c005802b1c9234cc01e8e4f023235447294119894a1f7430684270c0617ec10681191cd64b4c34f82d0823313dc34180330fb61f5c3568a3709aa247c6e2923b06ea05bc9bf85851de6399a01ec02b0002097c724800b007a394c26386c90cad00f6015800104be3924005821b005634cc01e802d0a5635b201ec02b0002097c7248d3301f200ac000800b04be392469984c713ba39ac3638656805700f4015891d0e56000412f8d370232350c03093811aa60dbc4014119807a002c015891d0e561ac43ee87db041a129408c81370d921394263867b059a34fc351823b24e6162c6ab4137807a354c000825f1a6e1ce40054119807a000412f800b07e2109420984f309f234fc6a3852b1ad2280a015c03d005634fc000825f1a6e002c3a1873f1a8e017e2948d4e8057000412f803d1a6e002c358868311aa1b6c6a184db0e7200ac6a9403d8016000401e888d24760464143800b023204dc005803d0e5624748d0805e8233002c02f84eb007a1cac48e8893077e000412f8119037a4eac74741bd8002002c01e8893077e1cac48e805f09d6046402a93e70e7e25146c684ad06e23c9a08cc6a50fb61f5c1bb87850b321ef4158405f807a1cac48e8893077e223491d800b0002097c02f81bd02310ac62a08de6837b06f4263405f80be0466143813702310a1e3ed87d706ee1a8c3c285850f7a3b640b7c68309ee4ed202fc05f05761ef40b7405f8a52017c14385011cf50a1e02f85010e7e3b9202fc425082617ec304949f0a56167c163805e837b06f43a185b4837b39fc76e86c910bd00f600584ff007905be40382191de900f6005800102de00f43de8ed9006606f201ec00b02de0a1c26880550002097c005816f007a248c1df93e7123a4b1c9c093390d624e8c1c782b1059a3b346d48d770106134c9b18df700c6139475e92eb279a169c06c93b100ea00bc6e844e58fba1f642df44d39d9a1f743ec85231da91346000825f001605bc01e828712460efc1588033095f0c54a284287826e16a201ec6b100aa39dc0198683037a3a3c36d8683123e248c91d83bf276a00f448b85851b920634023837502be046c0cb8df0837b1a0c3ed87d706ee1a8c3c28585096248a42d4416f80160004131825f0fba183421386030bf6083425186a5037a0a1c0b792d31d2634d474787bd1d2d05be14384c705620b3473d93ab1d1e1ecc0b742bb8d4a1f6c3eb83770f0a16642a08dc8850f131c48e92c7050e3a2c36486c71cf60ace1d98e92850f16ec49183bf050e14ac0768d70837b0154005938105660aec0de44ad86ee248215dc4ad00150ace005805527020acc49183bf27ce0aec256c2b106df0b3498e42bb8a563622159c0552702131c35284a30016000413187dd0c1a109c30185fb041a0acc36392d31dd225143d98f3085671cfc02a9381098e0aec36482b2857714a479142b3898e0ac4166816f8fb24c4202fc3751405)) (q (ReplayFast.packedGroup 6 0x1ec1e186030fae18247a085c30b56341c3e1877b0eba1dac3508cb51a023b642c4858d19860ce41f28cce847b139c0008e450d0a018411e8f41146e4e0c9cd423d80c2000472284e70d5e1a142d4823d123a0e3c9638916816f02dc7a086030836108430482971db20a4c70a85c70b5e28d473783c10742333c27a8d5e85270a5c05b8f410526522c78f42938002391476c8691007e01ec3ed87d70d5a13cc12a84d5255a3cfc6f3891f06f2046c0db923b05260a640208585284a237214bc2970d863c7c15d80b7052e1b443618e6f05de357a14bc0b71e820a5c78f80011c8a1a1416a8a37123e49e403d8d5f006224441778e6f041e01d412c869d0da50bbe0008e451e823c7c3428a370062248c1df94b885ab0a5c78f82bb89fe357a14bc7dd0fb61a5c0d4c67724d902de0aa80b71e3e1b3482687dd0fb619dc6af869709ea3b6205bcd5f217a38540cf80011c8a00c427f805300ee0efc49186850b524de4737407b8002391475c8d5f00f60a5c1be8f1f0d0a06a416a8ef5217a385427f8053057602dc1df8e6f12464c4c36d82710d560bbc79c42d580020ecc72241a9800239141be8f1f0d0a0a5c03d8eb91abe3d04356852326f23bd427582d5267606340ce81a9123a38546f392c702361e3c4a1452386fa0ede000826c86fb0df43e3809906fa3d046af8eb9036a000472280310fba1f6c34a83b70cf600e43628ef513fe39ba1dbc37d1e82357c75c81b5052e0004722820f1cde0e5c45f8a4706b613d46f394951db10df604c8eb9000239143ee87db0826108436086e50f62000c33d8f3f070a0d745194297876e0df414b8ef5146a106c21085a3217a1f2a1dbc37d041e0a5c77a80751d7200047228d5f00621a5434b8f3f1db2521c44388db18490a5e04c837d041e3ae40008e450fba10943ed841308420edc78f86c50cf61a5434b86932456096c79f88b91e5e3a5c161835d052e30d21dbc0011c8a357c75c83b3835e0b521bec38f1d7200047228d5f0836108473783b9076e42f41d9407b9d7200047228d5f0836108403d838f06fa39bc1db806b07673bd48fb83b311250df6123807b9d72357c3ee87db0c06182403d806d00d23bd470a819d06fa3d042e683990b62333c12588b909d619dc34b8f1e86fb01b477a8d5f000239143ee87db0d9e19dc37282d51e3d01ee04c804f003a3ae43ee860d084e180c2fd8e6f00f63d042918ef500d64b4c70a86e50f9a1a841ca8f1f06fa3b62291c07b1e8239bc75c87dd0fb21af44728893100651341668e1500c636fc16d85231e71239675c80011c8a357c1d9c3bf1a8901ee737804f1d7201ec44988e5123601ac1d98ef492373ae40008e451abe00c4737804f00f6224c47283bf1c2a067403883b31dea019c0608dbe87670ecc6af49178d8e1f6c3ec87ad0b4e132427380031e3d237630685fb0a7d235e20e840f0705221644289f903c62f2a46ac099013e405a454c099014e4c62447c01326b922160f281f11785217e0f281eb16a1213631b8808900f10fc0e647f1904251ba3f0c443243d1c9605682c08d6b208435a46eb864e1a2218fc4692619026618f80988dc31114a0646d39e5e0a5c74b46a3884a1a8a0ecc6330eea057c0ec45b5888216d235bc22f04e11a9651f954a8d470004161416790aa059a34fc82126b51a26222848e8cfb0f9459d467388e2206c59a466d818240b232dc4c30aa1195e3bb8821150919463be8d7c8c1f112c77b45c184ea0c3c6ac45bf8c6202bc0ec45bb88a607622dac3d52815165e31892008b2b0d0423a88a88a830fe40e044e588664872269c43923ea30ea268c46d076d131e8e38c3a896311d471844a9818e4112253c7271d39037606e8f4b01c63fb206ec0ed01ba3d5a079c0f301da03e47fd40f39f2e03cc7a444a581ba038c7a444a39eaa03b47f543d3864648ca1e8d1b30e1d0e2e2358ec286eb402c06e904081d703048e7409982aa128c252809906de0f4c27484f5071644a408180030f7645248a383d101d619cc33684a509460dd4777872522890f463a784f509d2129425185d50bb624cc86a8257215600c4347948706ba383a1c5c4a3094a02641b787c102050dbe27484ff09ea4502176c4dd09ce3eb204cc09905da128c25284dd09e60f447dd42d1865e183a04cc3d3013203ae1b780ea8133129417684dd09e63eec7e084a3095202642cd85f50006170a04cc4a505da13742c583d3152617844d983fb1e863e7c525809905a2297a04cc4a509ba13cc7dd84a3078a000c7e1874f072e02647c282571ef10b4617684db0b160f4c54982d10ae254640f289e285db0f4c25184db05a20bb41c58f8f066615c2075c0eb153e1744549438b894612947d484e71f5a0e2c1e8c7bb02050e2e184866d094612947d484e71f5a0bb41fb83d30ce60f442e885db153e129c31c838b155d129e25284a9271e170a1e8c30905da0fdc24b881b06de128c339866d15360e2e39287191f610bb625184a51f52139c7d683d307163e3c08180030f763ed42d584a70bc20bb4251838b1f1e12940818fa909ce3eb43e0847f07a1129e25284a914d62a7c18c85c3141218e4858882686eb18e41ba438b894612947d484e71f5a09847bc825b1f0609947ce81b30206000c3dd8fb51ef60e5c75b42ed894629ac4d485d50bb6299452f82ed0715) (ReplayFast.packedGroup 6 0xfec3d248098ef215bc3d0c4c302a91e3e3c787a08f4b19bc00a801d004e19e40c587ad0376477c0b047a1903e193c698856d0ef11e3e1e1881f002a009c205913702c207023bcc77903c607b44b6477993a607844bf45a582fe16923b7c52f26051dae4b192048e5b207ca3f46eb8eea473236dc1e913a51b4e31c92da8d9f15a432746cda4fe0c1a360c1c30fae114c8ff46ab8dfe2902351c1c30d451aa69eb83b88d4f1bfc4de46a388da11148ff4091811a48e44cc8091133903de110826681df1b0c9f440e184824a2a06fc0e101be03dc7a980ef1fd11a861768fa88d2b0d04483468586820f641c3467b8e1a362a33bc7cf0c3621722e6c55f0b63130c2ab4285850a4e222d4c13b0b05168e18592cc8b1b206420d45898c6a207c325454f88de0c9c8de452380be30ea277c0c7207913561fb86ea897f1ea43d28074895f0d5c3f4449987e606ea246c637103a11c440644218b3e3a342cd441f8c722022040c6370c4a2034040880e8837189caa444138062015439693a2879f18dc06a43c1804a26321dbc03309e24fb21d9c08300820262040c6c7247a1bbc04043ad8f3a25ca1d5c06724dd0e0e37786c900e90df631a909886f3188c2b6864c85df111c50b42d5a52a3f72169c17702f6235204cc09911e50aee04c945a853702643b7429981322eaa14bc0991b5d054e04c8152852702643b5424f8132093a143c099093109ae04c8d9a84bf02643bc423b813236aa10cc099097d072e04c841e83530264494419d81321e820c3c09924a9058e04c925682330264a7440fd8132494205bc09925e5025e04c92e2810302640b14075813219ea014c0990051018631c879b1011017e8c6894a807f055401f805f00c2017c01f84e709f24de476e85291dca097c0e5873f1cf501869bc8854807f017c36a803f076d017e02f806101fa00fc040825b00ea1eec6ab40759a6600046978d3b0fba1f6c209841b08421d741ae838500ea1ed46ad407581321e1c1cb83b9145a01d2040c05f01fa018401f825b0002020405b8119012e38fa05bc0011c32388c212841b084213ec27a84e9039e389c715946104321a5c3da80391b3a0c1c71d83b91c820b6c1cb8a12812f000470c80551c46183430185fb0c1224f47138697012e4cf499087b51c81025e0008e191c46106c21087b500720ee47208397148d020602f80fd00c200fc12d8031012e04643da81a901023ad40ce8e6a810300c40c387b503521b0c000842108260e1405b81b501020d7445f41a99d62399c1698f3a8103399c1ae80811466393c34b8038816f00c47588e4b00aa02dc4239484816f026434787dd0fb61f5c91d927926fe4b0474d82890d2e02dc33d8eab0dfe2a020c3c031030e3a7c72581b1053616ac3da8eb4830f00c40c38eed1ca60676a4388811a91061e01880571a8a211c4229279258e521c9cd87b51e75046602f87bb00c1025e02f80fd00c200fc12d8187116e046429587bb006213a47768e9f1ca635eca4381b500aa025a0c3c05f0dca1f6c36187dd0351059e27a815481fb017c3ed803f0fba02647868074816f1a4c38740758dbe4ea202fc001007e018413681551a96017c07e83cf041e01d47528e01033a014c0008e3300621a8478b9487110e0efc038826b09f63be202fc20f1a96017c85e807502aa13d476286a10f91017e0008e331a9600c47528ee100ae03f402f818d00ee211c4229279258e521c78b87af27363c6a02fc0fd1a96017c0008e331d4a104c21080b7292a0e1478b835d035e2e1205bc0011c663a94209842107064efc6ed405f82ce055201fc061016e00fc02f8d4b000238cc3eb87d90062061c741848d104e1ef43db863d1e2e3c6c0d8868f04aa3b8410c8f130d66055427a8ec504d6096472d805500e2211c42292790e564b0411d8289059a0b6c19a81051b6109ae076852b1b01095602b84e926e5061e0c387b71e364de477080011c6600c407c89dc847b13a40aa421b90be29445e5418786120004135405f807e055427f84e709e6350c69f82191aa61cc402f403f82aa018405b803f0436061c741421b80c200fc0c384f91cfd061e30185fb0fae1f64246828682df0304571403f816e00fc0c3816f1df21d04787416f830e1d0c0b741878612061c3ee87d70d3a1c3a0c3c001084a104c16085350d4500fe05b803f1d8a3be40adc4ed02a900fe01f80610e863b0400081cf0fba1f5c6a384f702b60a2476b8f0518aa48ec48f8d350f6e3c1a0adc4f70002007c0e7403f816e086c05b8061007e1cfc3a08ef8807f3bf478784ef0f7a026478780010fba1f6c3538f27007e1aa4358867b041e397a01fc0011c6e00fc12a40b78f82018203dc71d0e32326a030c0b71dea01842748d5e80c3056c78f80b71dea01ec03087b90b563d02030c15b1e3e02dc77a807b0002391412e82651cde357c74b86bd00c24bac01888e7112a213c257823a82b702dc77a86030fb21824273823d1e72056c7a085c30b561c64684415b847a3ce405b8ef500f6139c35780011c8a1a143d986db1e7e247c48e9279258e056c9b3854f1bce38546df81b702360eb403181870b4e250c6af423d816e3bd427386af00f61f6c3ec823d1cde1b2c14983ab0f661eb46af8f3f0b4e250c9c18944852702643ed87dd016e3bd411e8e6f25c61b2c10784e70daa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b5437388ab0bbe27dc50e8a190c2e133a455caab1486243450645dfa55e1c6c89387bb2249133e2b286ff23910d962448471099e2ac404a848908e211bc5138a0d04ea290c21a86ab061e11c42368a5513820f1c0b48027003a060419c84571bde1ae4455836503be049452b89f2899f122423784cf14461fc4237899f03d6177c50e44cfa7c21f4426748dd8e3e031c5c744cf891211b422b809112222374a3788211416133c52948dd91e6133c46e49118122290451d88211235237646e8a0491e729340f589a28d571224237846d08e223cc3558a0b156229045298a23120f10d448846ab920e122423886ab122e51bc0f589c0922f1aac4838489122e51bc237891d83d6267a48bd5530d56241c48b891ba8de07ac4d0491783de1f3c244846d122e25f4a3789a32a3207dc4e7491792ba122422b833926d651bc46ec1eb13391aae24489070c2e23cc23784710d5628344fd89f70872554c4ae91c70fce07bc4b8951903ca13ba355c6750cce23cc387866f09124bfc483846f08e223745218a110d562e9a46ec48908de11b4238845711ba2432488c339063d243621e87cf14aa289c19c82b304ea4b3a46ec6750cce1c3c337848925fe11bc236890d11ba2e9c509490daa460aca483c8f301221224237846d08e228145558a4d143a28ec553833908720c7a479c75d0912102c410911491cf21d40ee48e587d24aba46ec6ff14a51226984930109123c3204ac20f041a025246dcaa70dfe281245cca8d28d227a245bc3c506723d12268ca8d13d1081e103820103ee274a103c9e903ea299a048c2070db6177c2688825116e26844de89af0eca186c1fb8f0d174a0c24193832d12d2267c4ce82750d4e024474848b7840e1b6c2688015004e057c1fb81a7834e06c40d98f5e8f5b0f840c044d18db62094103866f0cf21884a94950d116e0fdc91684d10f5922de45b8207004e007436d88252a52060c00a88b902b222f44b481e1133122f60d381b103363d7245cc01d0db6055441295290cde4934327839f0a56040a45bcf2b0db5215605882c08db7221c0f486db0c4e221c42a85df0cea199c4bf8a6d1a0a27f438786ff2a1a29c493f871903623f6236dc88703be1b6a443c855040e25a44d288b710322704443845f040e177c4de89a10cea199c00a80270cf208343138d05133a1c3c353831911721e140af89af0eca134c865905c9173303c2ad855d0c9226ac3008da0916f081c2ef89bd116e34144ce8cd50c6e2704327855b181d22de103888783c6266242ac2072651203e08181549013030482244a58c4651e2103c4a503da081a3eac20f04264cca252c4a5040e03643ea91b30ef11f562ef8a6d145e10e410389fd0dfe1f4c313950d194629c23e9c0d90ef11cbe0f084ef93de1bfc4e244a587f62094107801d004e084c47081bf03821b9c277905f031611b40aa80030771128e25284a2840f177c33a866f0cce081c26b83fb038213bca86872f132a25fc41292a3292e0c9c4b8870f12ea1c9c37f871b23451cbe10383fb038213bca8685df09ae15b49878a2f1e1a29c4a798309065e0ca4235872f12ba27f49728a1489df005401387d289af29b445e8990840f177c2778207132108d61fd81c0840f177c52086750cde199c1078015003a009c1fd8f0d037e07044708309065e0ca43738a0b0e1e288c5408275040e169455084d7046a1f4e310862702c108d651186750cde0074011950d15621c9c06b871b0986031c817420782ca11742168967003a009c529818b078a169c8ec83c5067211742168207041a22c435c890d07461f443e987d51d52388411a868b127513be23d8211003a008c22e81e3101e11fc42a84ef132a25e43bc83c512fa221c4ae91c7187626148d98809019e25c428b92e512e9221e10782132412554c3c3897508e647ba404c20f0422007401181d524b2102c19a80cf0d9913be0f1885508fe19bc00e88870c4e34142778a43101227ec4b086ff0e32303c498855b0aba1d1c9a68a330daa493428744ef83c62154443927f0cea199c2ef8d050e1e0f0c00e8023116e283478686ff0652289c06b871d09dd22de0f18855110e49fc1e18d050bbe199c00e867900463c340e088e10652052c37380d70f0a05544498a0113ee1c6482148938aba303a443c3c3139a27cc7868329065e27244e286ff19a1215640c83ad083627341e289ce901f078c22e8855110e53d421984811196470c40484d31dfe203a443c30911030fec786485588ba10cc23d87790c4e54344ca93a709020c64423d1b312e1203e4f988b3152d202677f8a428f4b18d4a2f46a98c425432268c20f003a009c109846d0d52083c10984d08f1f0f0c993476f87ca1b9c3e445df903e18942ef845314b61dbc32745df802a009c3c781590f4a20242ef81df135d177e2ef81df03c225a22efc81f0c4a203c2ef85d320be193c2b78a76901f207c312905f0c9e26d42b785d11355202601380150f1e05643d2881f0c4a2664404896d101e277a3d2c81f0c4a1dd42cf87a52911203e2ef85d313b227942b7950490131e3c0f389988f4b207c66c87750a521682397ca710cea19bc00e8023142a1cbc06b871f018e40923c7c625103e1e3c3d283e7199a203c00e905f0cde493432788092261203e40f862520be27940f18a608f4b207c312905f2a1a) (q (ReplayFast.packedGroup 6 0x2a9a067c0bb090603340f381e1137a246c4f740c58ad24c3a05dc0bb09061f4c24180bb121a0244ab79328817703340678443088a122c24183270cce19d43878015004602ec3378679018a1cbc1ba40cf9066121406686670cea0c8c3878483003a008c4238725019e083c10886cc908f070c397808e9067121424186750cde199c33c80c5108e02fc0f78833110e20746de8724910f19d43378727017e078444391ff038623cc6da48878e3a36da419c0bf0cf2199c33a866f018a20cc39291ff0e4e2aac38d8db6908f211c0f78a1c908f209424981ef12e20092242c6790cce19d4337846f018a11c4423848509060334196870f110e289caad89f6910f02fc82290410e361bfc50644a7817e121e38d90448907221c48e897f0906121c253497187da024248ec88707860334184845d132210cc23d8481119a471c48e8991236625c437f82b3273e263430d898512320242443c0cd12ea221c48e497592f2122c24284a7819a264433a866f0cce0c9c19689750e1e25c437f808f0e4a47fc253899492f303344c887cf0cea19bc333820f0cf225e42208493108e11b4238846f12fa265406289750e3643cc822913b046610f4196897092f303344c887cf0cea199c106897908720c9c19689750e1e25c413a86ff012226341599139219e252c1a884670d7125b60f2896c910f25fc48681e9110e55bc4b442c9889e0b224d5c293135318b40b191cc8feb18bc3fa49a38a0652524d0c68f006235141ae9472822f045ca1043498f2e0d241dd499f8f8e000c3e6499988a64af2278c4f10c81064e08b8399032605d24b9c32f2941259e31c879b102611dc406494f8c72253a26ac46f09a90bb627482ec82db0f1c0b6494f82fe4aea49dc30f12751bae31095048b4b0f9c2d2462b8c561baa248c443092116561ed85948477105c11d43ad90320eb24a1c7051b2d0d5e0008e1c85b710d41ab424f803a093a146c29d051908ce16d8e348417082c119440188023a8249ec40120350ff618792e481fb0ca407e429f87fa0a7a49dc43d1bb908b6349822c86d700041b5493983de503a41ac3f3106910961f3923e8477109411d49358eea3752499c813226d24a6238881b2ae524961a38177264d020640a8080924311443869462923b0a3c4bf491baade0242392c21104261f6423884288d83110c36044cf889e1c92218cefb086255b426748478cea19bc23892fc8d8308441068854886310bc21889c48d23151c90a43b78d220eda1cbc6c103c60e5a360d0dd13a51a8e77b80cd819a1a8c4b6891103ca2632351c0cd12361a8c488898c8d47033448e80cd0d8211bc4ba8471132a554c4ae87d10fae1a8c4be84572ada25e419c936b108d24760f589689237244448640cd819a244406c890c922f0f1419c93d087831ddc85840cd9222245c36081ef01b211bc06686750cde11c43938a1d07822aac05f8485062a1c6c80f4917922220a60f7882883b34c2c0ec4911806a0242486c90d03e207bc4bf490d94ce07b44c648f393921c6c4f948e5942a299c063871d0ac240d2470ccb72a95197e3b187610cbd1f560468a208db709d438e932d11dd03861eb80e08a5b083c108830906ca49fc17f44e58c3e083443491c70fca49f43ae86f9071204940e6808d09a315b4252428f83c60a3c1cbc1e913310e46058844905910a3e14787d5139e27bc1c880030a590e46470839113be0fcc3d987b7121a2732147c28f072308341a1847b0db623ca147c6670cf213443c283f3072227bc14789f30faa273c21989df0c3613443ae87e50cce19e43c283f3042208343e583970612239422482c109ca14b637389d889cb252c8e18c7913ca176c4f4864f0a5a417a1cbc9ef0faa273c21989df0c361d743f2894b0cce19e43c283f308b20e5c27244d193de277c3ea89cf09a224344e683f30f8d24361e2876507f644f2268c3fb051e11ec26888ab8db6209a268c9ef051e27cc4ef861b042608341c2844909de53e49cf428f93de277c23d828f0eba1d944e683f30f8e2064268428f93de277c30d86670cf20a3c3c283f3051e1f544e7845913de10cc3f2894b072222ac1f983978faa273c22c89ef08661f3c33a8667041e07b44b68f0d06520cbc4e489c50e1e13bc13a8e6921e10e463dd88e0851f0fec3ea89cf08b227bc21987cf0cea199c10782130fca252c45583c5139a34744e2828f0e1e13bc876428f8cea199c1068391072e434435c870f051d22ae27283091e191f564f7843308f6083422e81f113d21b6c3ea83431156277a3eac20f07ce16944f28213041a1b6c22484b106860e144f989df0eba186c3f2894b10da470c90487870b5e1f540ee80c7139122ae4f7861b115623ce0f889e891cb0c241ce48ab841e0f9c23d86db096227cc455894b238648243c387d52aa62722455c9ef09de4e7a355d3410c4241921cec8810739177e3dd87bd255d0e761ce83f11e190e7604a86db03d20e72097c339025d16ee0f489b8899f10b421789fa891318cc2dd41d9802a009c0ec436586ca27dc18c8a1486cb0c3c18989fc812b084c1068489081602541f68385241e239204ac4cf06ca1aac244846f08da11c422b80911156025418789fb140a10e4aa98617231d0256244846f143a025448e44cf86ca1aac244846f08da11c422b86750cde02441fb8727255e) (ReplayFast.packedGroup 6 0x143fc85df0ef2276a2efc45f0fa6187c2ef47f983c627d23d5c1e90f551f4e3bc8a828f571cbc2b68623000a26b4a68855d0a5a270a3bcc55d0a591db601f86108ed7207c285452d893a127c296472f800a1cbc0f689828e5f127424f81ed0c4654344cb855d0a591c963e884a1093e456c63c45df8fa2128424f85de8d9b189c227886b052646c2333d20511da199a360c34107b22ce2351c48511d6199e24e849f0e3247c2002c005103e1b3a320c7190ac6473a296c52d1dfd16eea79852d8e324a9a272c9a714ba542c4ea400988de315a002c5690c9e0014004882503d229ba004c825000a20640f481df13aa29cc31381e7130215bc324860109ca128424f86770012297227ec8750ccd13964ae94f281d7189c32440058ad24c3c075800509ae18dc3e784a1093e269c539846b240a257433b848514ba187c2dd4005800a1b3a26bc62324b500160f181ed103203ac250849f000a27d44cb8d05141e1bfc5cb861b09c900160f181ed01d6128424f800509ae266c4b586010c863bfc4ae86771362002605792a4800b078c0f680eb0f9e136c31e849b00120014250849d093e1c6477f895d12c219dc242883d0bd214b43098559120a15bc05e884f0c92042c0398601015e1a8c25a8da1016214443c98fb089cb270c4fa84fd153103ae2728637156603aca798961107a19044c986c1017a031c088832914491b06a798961107a127424f87190ab1190624e849f0182158c2a940eb88d6127c2ad856f13261c6407545fd8fa2128424f85fc89cb128424f86c109ca193c3208a6f08ba206455987d10bbd1b0630984e50c911a9e3d585c889cb127c2ad849d0ade264c0608553107a258427286a714de2074a798ab28d4f193c325856f0c4e264c0f089f08c83128424f881d0c811a8e250849f13c219dc4ae8eff13ea206436746758e22237a337c5690c464d3226bc1ed03c625ac26b899a8ccf258ca79464195661f442fec46b0bbf23043b545bb8ad24d2425a930f0bfe37f44ea452d92de261c27ec14b269217fc76d44e583c607b44f8899309af189c2b78648810311d404044bf818e127424f88eb0aa612a62ad864e8917110497342e584820f942398e7105ca0c1a209c3a10825047e28e811f2511121624f84a110b9120e239943888632c640f78cc68767019c8f6439d8276097a1cbc3210a2d08b636f821f236e08b42fe82810eda01721c8c42f28810e0e236832712ee2cec120841d0f0e1fe417f437786ee254a1bac81910990d96a11892c86c3240c4a042d3a40a158c90942c98dba055215dc4fd0c810ac61b0829b9c1e087200ac01513550a6600a89a8852700541d9428f802a0b4a143c015070509ae00a84be81030054040425f802a22a210cc01511a9026600a80988427005415d4039802a00e2108c0150535083600a829882a700540a941d9802a0a4a0d4c015050d067600a826a830f005412f4163802a086208cc0150339045e00a818681fb00540b140cd802a046204ac01501f9024600a81a880eb0054493405d802a01d2014c0150051009e02e93a480471efc850401d8b1e00ec08b40158122005401380230ada024400e80230c4e5342011c015012202540114027812a009a00ac0151101009e994897f03d225a200ec091012a0054109820d09160074455844b07e2177c1c2401d8cce19d400a80912366122c3878095003a009c1ce89fd14da1bfc89183650a5a220423989a5030229140b4908c817715ac0894095802a46cc04a409181221de41fb80910ef2005424b8825105225b44c64091802a024444083968123005436080948047121477185ba802b02ec19980cd056202440ec86750cde007401180150e52285406b8819051d033648882b0802b024405d832513fa076423b82b10c6e1f641848015042200740118a6d05921c4406689d329de404a164c1d92ae20ac605d8329012202ec45c91b313fa299c2b083090cea19bc00e80230e52285406b80c70e3a239441c8107244a29b2103c6ff040d0a5e2298932851f1c74254409181221c94147848b11710a3e45c8091017619d433391b308621c3c14b848306520c2433a866f003a008c394837501ae1c7481e82b1040f158430b91ca812307a4103809109160e5a048c0bb01220a3a103cee31371076605d83090d46135c0ec845f040e46cc164899d07221b344eb956b0d4d0e4604880ba8593076405d820704021b34048c60f0121081e0ec84d71e06244414741d989ae1a8c05d8309134a1c64a79895d12c2471c498839114ce15843a482070df20b244fe86ff14da114c3198999015e07621c8c911012229b41c8860f13a50e46108820d24fa23bc37c839113f9135e35180bb0e5e53cc4ae84e509ae299a272c6a30e5e11ac05d8309151a275c8d989fd0dfe55ac53644d781b2244404884d707e655bc4e9843f09c91cbe397872511711cbe39281f10d9b02ec8d986a324fe1c64ab586750cce1c3c41388db23451a8e53886cd0d461c9648880912ade0a3a366ca7103d22702351c1f1155519e606384ef84ea39d2245c4530d450b26108820d015a0b22242cee314cd0a5e46d8485052e07944fe95191389121646d86ff09060794536951909dd120e0f88aa686eb07c450e429783e22812107c6ff2395033e19c8830819b0a5c04840bb8176033424180cf03de))) (q (ReplayFast.packedGroup 6 0x20949ad449d8c3e074c56d449b89722cca0ffc4e500b900160ff81e5000908060e583bc82671e7c3ca805c800b0014266800502662a4424e800509522ab424d87d103fe128424f861f040223044a589632aa654844778a1f149e281c19584432875126e0028133152207fc4c7849b0c3e12769e98aa8893700142548aad0fa21a8a099c1ff000a04cc31f4201800a12a42ef8aac826707fc002849d147a04cc30e84a9155a1f44250849f040223043b288a51552208424d449d800a0fe40ff861d09522ab43e884a1093e11040f088c1131e258caa8849c8953001425f8a6908e207fc2548aa91a6218fe0ef89ba8bfb0ca468545cb896a15ac28844e58afa36ca254c0050952133653484bf83c607fa254c1ff0c3e1f3c250849f10362304452849b83fe00140ef81e11376263ca37830906560cc450f8a0706e31c7423395548403126c25085df0b9507fe00281ff13d6128424f83711522080455487cf0c3612a454e85d31376230c4a584bf155a1c9461d8a4f147a0f9c96f44bf800a07fc4f58371152212a454e85d3137619cc534849f09420804554861b0f9e230c4a58c3b273e28f437f81490172281a254c00503fe12a44dd84bf155a24a40f48a68897f07fc002837115220804554861b0bf912a600281ff06e22a441008aa90c3627ac2548aad0bbe252c61d8838895300140ff837115220804554861b0f9e128424f892914d212a4aba8a3c895300140ff89eb124e07b44c7449daaa6287a100c1ff000a27acab5898f004a204c1008aac890b05ec05a437186e207fc00289eb090a165c4c7448583fe00144f581e70fa626ea1b8c1ff000a27ac0a589bb06e212a400281ff015e27aa1b8c00503fe27ac3168371246e29a2203c81b00490dc60ff800513d6052c46a4203a74e0e420ffc63f03fe158410188ab11d60dc44fa84851396101c0f889d4880f07fc23884a1093e119c063885d0f9e101c4f88555102e111ca9e448583fe080c45588eb06e227d4250849f03e227540f7885d12de1f3c4f8881722410dc63e88484840707fc38887190e3a27d44e581f113aa080c4f887cf0ac207fc250849f10ba2304475895511520acc05e92a1138d080e0ff81f113aa205c89081ef12dd07fe10181ff040311ac33341ff83fe08044c9951911010806101820106e213341ce84bf093913364c385dd12d5127652e85dd134d0e764108ba486e308042668a57244a0dc448e891b073a20841fc94f709390dc62668633040248948f384e5130e26042ed94491a6220841fc898306e211b4237849d217238a2272d22514ae55e41ce44cd897e080e10081ff09ca080c54c85dd0bb6173c4e18a87154a133424e81f1117113362668a57244a04ec05a420383fe0804272884d0406236e40980610d92236a101c1f10406246a46dc453102606a2426c8130939080e101884c893b296c24d849d244a14d48a5458788a623b42c388e50911175e0be9225016b028c05a802889cb2acc54a85cf03e2236a100c1ff09ca080455985d7137e12cc44045d78bae07a446d420188a624cc9e98a732a160802272c58503fe23cc9e9890d097e1392486c5d70bc2114c94f877527a618b491289411d7e24324a0c535235229e229cc4b50ad6181c29c48f391e612cc25f8a6e909b21342ee85d7153224a4545484d938626c449485cf136d14b61e284d28407246c3398aa50b9e2a620ffc52d03fe173c2eb820303de24744b584b31099080ea8c80af03e2297492389a683ff25040ff898b2a3207c453141ff83fe080c4db8a63096650745458c3b1471250630b87cf0942127c53f491d9316173c4c3491b94c6173c52e452d8a5a185c3e784a1093e246c0ea8dd508561d7453f87e4923714b448d891d283a185c3e784a1093e55d40f7897a923b546448e8927829203945f981b902fa097a48ec6170f9e128424f88c3129630ec0f88a30923707c452e81ef2a32261a296c1eb0a59244613a8c408a5b07bc4b595190a59243625f8a6291e707ac4df48ed80925254941899891cb14d44cc48db954624a453748d583d226ea45cc821102629ca100c201138522ae24e849f0ac21542454c49d093e154a443c17702f6097a440c1f114dd21360f889809073507451e47d3896607b453445bb90420092296c1f1134d12fe2b0852c8953079c4c7441b904e0092002c0050fa612fc2dd8aa518522a8c3f987110952106c250849d093e19dc4758550800b106c00285f38ba20552254c4bf104a12a22efc4a1093e1f4446144bf88361f4c2ef8a63000a174452c441b8836177c2dd8a730d52297220dc5bb083620e442689f5261e22044e1855b0942127424f882527a64a8c55987cf0c3e17cc242883d097e154c51480c10656265a440c005150e1f4c2ec8aa4909b18dc84548398b762a6440e86370c46192a20dc5bb1072106caac8a988837209425980050836270c2ec8a86907316ec3e99559154916ee2dd85df000a20e452c45bb904a193c2ad849d093e16ea423c8230a1520e624e849f0aba16ea419c82519a920a61d09062902b15443fcc55d02a91f4e31a86230c9619242b685df0fa620944c047d38c6a188c32586490ab6177c24e849f104a03042a9883d12c253cc40c8a728f57559440a955c8ef318d49bb472f822e00a425e859c8bbf1cbc00287ab286253d42b6864f103e) (q (ReplayFast.packedGroup 6 0x24360f291b303de243456f863d007a220c4109496921b18f48d98883007a07bc0f2890d15a20fac5678ae124c2554c4ae91c7065a46f410f841725de17948db490d83ca07bc8d98acf15c2498431e803d110610e4aa9895d238e1f943f38c3b0eba1be456c83f90c5215dc2cf814f027e0cb4a1780a5005223ce0be94cc91db15dc314875291d700a409c87b7117123960bc802891b707ac55c48d582f204ec0dd48c1904253ea45ccc0d005122a63cd88db0b9104be1e3812e90f707bc012483980122084366479980121b343199449246e14bc41081f703de193c01245258a4a4cd20afc01b001e057a366c1f7118200241b288a88ccb1c648e740e381c63e6232fc24107c64ae2266c94300b912760b19426816702cc01440e988a6204c54287ed03521da40ce8799284d01ee38e9336801307dc004807b01d20c6c63140e9917201ee0048309099a07dc24e807b254603a207cc4732a4d03a618d865e80f712740048309099a4a8c03d849d001213340fb831d07f60c240f080e901f22ffcab79259012232b467682430eca09bc0df86cd1eb61eec7ac407b83ee01ec004449d893a00240fb866506363182332c49d03ee13343328009062a1f8464b4665801207dc18e88388cbf0c74626407b862a0c74642400980f607dc43d807b0cca235463184cd03ee197caac84451a2e54c40048c9891ab01ec45cc1f7236621ee0f08c188cbf01ec32f8cf68ccb01ec24e8d128923199493b44078c46190c2b4876c80f721ec20384cd117207dc03d862308de0fe44128c572a1a124459a842b1836515c5e4407b880e01ec45c48c58e3604da03dc62303ee2094a86807a9173133420388c503ee197c67c88b92ade46cc6568c4d0872515a462c1f70b1a23060f688b983c22ffa43dc1e103ed101e26681f7115211ec43d849d1172305c2b184071a2a1c641fc90132182318245cc49d115211ec43d84cd03ee19cc68a83f92182556c63048ab8e32081a454c1f703da20e20a3c44f028d21ee0fb8839093a21ec0f08c1691034cfc4a3487b992e13340fb91b318c209d405f867314fa345242ec0b5247121369068c3a907307dc0f78cf490571be4404c61b273d1d9e3b3893710111336266865f83da07da002c0050cbd08e60028238841700141054817800a2452404c005118919e6002882a899b1acc2668b9b03ee135440444cd8d6613345cd8b7b03ee19e4404c1e116bd19e6aac80bf176a0c5438d8c4104ea19e23f4cff3030501ee06980d500f620223c5c61b0eca1fa2392c43d1b3d1ace0f381f681871c74061932e85b7471c3e782db2595081e21e82068cf346cc5b7463f8c323062266c49d03ee079c5d8449d83de07da10bc471103654b20fbc21703ee2cac0f88b4503c62b6c1b2c81f2aba193a0fbc1f7065a2bbc10b844706ca07dc184882107f234c49ad8c2d08ae11bc58f8b49160212743e88275168a079456d956d244a296c588808d0df250aa24ec21706ca0fe46168b490fa234c42378b0108c607dc184803516220ce49b588a10cf1085e5a382171692127459581f103c62d142c68ada893b2d1c10b8b4906ca19cc56d81e51a1e2d1210bc36503ee0c2423584cd042e2cac0f88b452ade2c4424e925901222cf426983c3078a474c58f449d86ca133410b8b2b03e22d14ab78b11086611ac0fb8309093a2c7c1e294ec893b2bbc1b284cd042e2cac0fb83350dfe11cc1f18c0b048218fc2069365077205940bd8787241225744b191c710ea4e7c80e849d017a3bac014463f86ca133410b8b2b03e22d14ab78b1108e61bfc31381f7061207541c991b1167a023430d8765187618fc748894b052609cc8e191d0842f13341b281f709662cf440b8b452ade2c4461d894b2386085c57783230e49085e0028365099a12cc59e8817168a55bc5888c3b1296470caa592090d66254445789570eca10e485d81250392063423d820510f6111423587cf1312323458f83390f16231c1b38277042e245240bc4cd23662bbc23581f706121bfc4eb4725aaa62c02266cadb03c62cac0fb832d15b6078c59581e5168a4c3c2ad81f70612484457744bf8e3e24421b2cac503d22cac0ef8adb088a07ac5a2882526b62c7c0c2816907ee20940d9907283ef0d942668b2b03c62b6c91281f7103e296c297864e86cb133459581f70e4a205cab78b1106ca2d2441c83c5097d20e640b91b3099a2cac22e883886cb1c940fb88172ade2c442668b2b109a0f0c23f83c5163e0d944218aee86cb2d1c39281f7102e55bc58884cd16561bfc6688b01168e1bfc2668b2b08be1c9438c83650e8e1b54685484d899a2cac22f8817236620e639283fb1071210e8e9809090732d1c39281f7102e55bc58884cd16562bbc18c86ff16f2134c87d875d167a491c0a593d4902f133459581e315b51f4e477884307211c962668b2b03d22b12351c45f0405177e37f8898899b38bc0fbcb450bbe133423881f715b61114a2c41f7899a2d140fb8ac50cf7206ca3744cd968a13342ef46678eca2de231fcc3b1296470c3fd87870cf913362668b01168a13540f28ada899b2d1426685df83e22caa266cb49168a079456d955312ba471c2668b47056646cc57744cd968a2084a3784cc89cb11b41ee8688899b07ac56244bf875a2c7a25cc82521dd12a613e83210cf512861919446893f) (ReplayFast.packedGroup 6 0x21824d3c30f2a71259e199943a850b0ca41fd862f0482342c12482670dca280c11780ab12660a1437786f30a7d24ce4e7805c922315ac6d6480b8c5e270a3f6c6df00b9000e001956b08f62212383c56b021516c626c87c8850f15742d8420b8ad612d4599418990261fb4499877519b21034205929d0e02058c02e880b0d7e1f0a001c62f063255ac6ff845d03120a1c0f18c1f00063bfc4b2884109020f0c105930b1ca21ddc380870700ba04cc36f87c884170f0c23d886503c62fac1e293c517e9000eab581e3183e18bc60b800326161c04383820b17ea05cc63c896310ea407405e867d9a0614bc4fb420b82320382001c47b10ca283c10580bd29e6258c43a901d02ca26d4194867d02aa000c685420b88f621944fb828f04150a1e0c4956b03c6307c4ee8bdc831355ac0c48967050d239e75f8914850f078c22e831917ba031c5ee88130f36269c3f6833d2ae61c442059337050e22940b288e68eff1dfc4884189aad6078c60b818917ea286c0d48bdc9437117418c849d818e1c74692952b266d06260d4956b03c611ec432845d06322f7423a862f10261e7494983e70e22031c99b88a510ea07740b291bb031101ce26d8072835311dc40987ed093a06a42068a1b033a0a1402e4a1b90261da494e449d8cd21c8c24e4201827e045c10c9352831311d4409879d03120d2494982012479084638382108bcb10bc2f2448988a618cca8d8488943355ec13f88e4942f10cc1e282db26b1082e194820a89df0fec23f913a84f70fbc13d41d1889e051c05681d113ee04ec4db427b84f604f42774a15813a284e05981be880711a40b9878d08064acc4b0840527791f562018b8f12ba02f443487d513ed28463e8857522b6100a468c45f11a1221e1f38886941f078c5fa8beb182e283619c83c52805282e151874d042a4c52443c887037d282638d8313224d281e9328d24940b0494a534a01a48e052c44381ba93ff227c49e86b893f70fcc19789fa81ef0c941208c0b06460f8c07b49fd88ea4b5a4fdc22d1acd175e0f18c1c84530f9c3ce824d065239c41208c0b04ce175c24180c9045200a207bc0cb019203dc01449f983c6307a13dc32504fa09ea143c5c912d60a1c91e49f7865204224d2cdcb11cb04f40a6802884f723944d2420b87c64242094c43f0f9e0ce4094876106be1d8c41883a304f6082a4fac71b062a04da4f9c635106527c60608d2493df1c640608b8e93d72b240f08b6293d307845b249e5887e10f45a849e3887210fc5aa422b845600a24f0c7110d4907e65a881f9156d277e13a830b14f9277613a830b106d17962f2951293b71c6c35249d983da2b224ebc313061e2daa4d7c275106f1c7c4d745e59c16168a1cdc39b20390fa610f83e91c4a20dc2f292ee93ab02f408849d38df22a3a4e7c47304820f9408c92b886030c049ab425f84be4c0a4e6c32523f9145e194851693970c6418e8ab69393453427a8fc686030eac18049bb82661722350c36f0d410c0636493790601235e46b8b77063a2ae246bc313062a2afa384c439019d0ac634782b08dd311049ad43d78e121ba2114c2290339091e14189ba82a702b419783d7043e47cc46b827f02a6091ca73429f853e4daa4e3c4470d3d271619984e49387208478a49c1aa4230fa1c1c3dd070526fea998b6a937b090413649bb88e64b9a4dcc27d099d26de06480cb005126d61f28329048243324cec71d133926ce13a871b13630c3c4d7c0c71881236e0f788da935b07945aa49ab83de2ada4d4c1e516c5266e22183312875265e19991bc8b8b17142e149698e321c745c047358182265a29cc6290a7108b61f8822c8e130c744cd437b8e821cd21b6c37b06d9197e22489688baf11cc32f44ef889252ca245c30f09dd0e5e0bc85d686d711b424542178882085a191c27d072d038623980e0801b430413e846f06460034221836a8db70c3c36d424f8e12093a146c7cf051908ce3e8823285ab188416a49a7902601822d1c42f0b45269606691f2933b0c3c103499b862a0c6c6134317862e322a3bdce510ef60172244c22f008e010c24445c78f6e171a4cbc0c7160d2656aa98b2488271aec20947278dde1afc393435d86ba41424c9c3f504dd0dae1b582c0932317d49c64979a76625e24c7c6391c0525e64bc87288b8b4bd42e2498d8d8609ba42bc6c910ad262e88184f51f252626a4585c2930f17d4300853e930b444c39a91830e72462a39ac7350e7e46124c1d2b11e59260685c87b50d8a37e42e4497f89fe13cc7d5441f8bee35fa135c26b083d1e0e3c1891092fb15dc2e1806b26ed0846317821092f7186430a8bfc922b171c2e1817d1ef91e7e3cf8914838b0714751490d921a0294014497985020b1a4bac6610f0a1f2205bc2c7058a011c05b4971a00a3f3406d903692df3f1c7e587311f9116967a193790b4925b65948b2f18762c2a4b5c5f7289525a620e8d6e8e171c2c382805c921b243401449418c2e18545a043878f5e1edc1c3436d80020db249bc45f08d24a3248dc91b172a0f145c5491da0e6067c7d3457d8afa171a48dc3c9079632a248ac57703b204cc488c4bb2905243605b93528eb715f43ad48e587de0c8410f957c816705f447240a1814202ca35ac63d2366220c494863d2366220c01e87e112190ad61f58f110eee1ad43f882b525dd)))) (q (q (ReplayFast.packedGroup 6 0x26ee37f86a48f07082446d8a4703ca54640f58a4916ba15dc4948b652aa6258c43a89611146119c06a80c7145625fc3fe885f02ca13044a1878313752926a8c892903d607945b2955312c621d44b088a308ce03540638a2b12fe1ff42ed885f02ca13040aa8d79128626ea523c20911b61ad449481eb03de2adc4d98aca948b07042b580bb0222290e14981be910309d418788810565171685c85c485cf554c4ae896112c6228c43a82e6943b020c01449fb83e227ea104c20903e2287231fc6170c7d28761e089fb83ca2ffa4fcc3f313f6539c6b386c50e150f0630783c0841307c410488da87833a04a0e83ae841307bc0f289f90c1e15841048a2503ca183c31e8a3711da2ff4a38856b12e508262268777078208243fa8bc3143a30124fcc6b51d020ebc1eb956d13f1276e37f843d13b529062ed8a3f8ad60552162c0b10589236e41a81f118da07bc57b81e52a322f4241ac8db1486290446981e5147e11041989203082a20d45ec80b1017651c2520ca3f042e07945208617283a2ef45f0843d2a5d290ea0e8a3a948329040f2941d17bd290651f8657073a28ea51fc1f103ca50745ea4a3d960a4f4c57f42c985921f2251dc1e503de2b3a51cc8e50381236e51c81eb11b60794a8c8b52947307ac0f88b76946f183c4324a3386322d9a518c319177928be0608afa945b31e457c4a2b861e01ea514c40f28f9289e5a8899d16c52896601899d1785288e56f899d159927e659789f915d128862b5850e943f2b7c1598acc943b1be46b1457b97d2173c5f3427f84fe4d4a0a2c77d0af6051495449f98e3a081a4d2c04102111e9e21a84670519120e12083e50f3a1e9c241819d0dca09ba473c1d30b2e3bdc09d840d1cba2692391c63911be1e6c391897d0029061e31c88df0f36061c47349c982e61e34888489b87ea264c13386e5113525fe233945c847708ec17f494d83822db43e6472f8c521cba082c3330209240638e890092434ecc330922092031bfc13a9337050b0a144504105865e0ca40828309190e119c627800319f632bc37f8275095f12bc47bc4390f9e4bb2453c8f110ee229c17047d388ea1e741f3853b82ee47ea257c8a106a10a1621c87cf238e12ba0e4c4b503924a92082c105050a078c4e18bea86a7186ca754285865204140018cbd1872078c5f586ff08ba10cc1848c71050a165c5c4814b1976186c3f3894d06a106be0f18bea820b06bc1a98003065e31941948c9d04ea0f2c5db83c519ba0f0c1848105106e3462082c003065e11d43ce81e3183a02bc31888b303a625fc77b817702f61034207802923de146c9a9825b020a1f24338853c86a7000c0d78921061210b400181af08ba1204465889f06a60ca464e4353800631941848351818e01ea0e4c5190a763b5c29c41af86120cbc19481af1dee165c206840b024a0d4c1e283cb06a2310c5b888b30ebe31746308c3b0eca186c2ba895111ee07242c98c5909561f4a1a8c597024a3bdc205840d06521174216830906a20a3461d895111ee186c3b283cb27722df43af8c970aea164c2e884ab02aa1f4e2b5923086a311742168351051b09d437f87cf05190d4e0d7845d085a134c24088cd06a2240437f827505b50d4664981e9139106be22e87cf085a22140d786ff03c62f7413a828d86a60d4414689a6835f11742168481119a1bfc3e981af05b527264598b7c85c31c7406382e103ba08c4a7249c38c62214a4d2c02901923baa480cc5d03d224024bfc3e70776103477b492183c646cc60e43538f9e54d41a98ecf054124064598b7091330b6c46644df9f7e3f4c26f8fb08027004c007818a89db13b44bf89c889db13b427c84fb1f59018e0318901002d21867e384e71f71060e03581828fab1e6c3e5433d867a218c3c24773802250da0e4cc610ba23172001c00324f607220acc00f02b1072643081c8849705ec125476982ee4782125c177019907260e4800321621dcc3b4845101621c344e687f701aa250c02e850b0f761ef4197826f0496000c197892104fe1144058870d139a3cca33ec31305bd156603481be839315640e48003177233f4317c3310fe115660e480030fbe4904285439b866250320e4c39b039211ec001850b102615621cdc0030736307c409850a873752d400142e788d61f4413a871f018e20c41cd82e68ab327e467e42af823a0aba27ec347027e532a1b1c435115a0d8c418428583d232ba0d7c27517b9066614281af03323dc2142cfa5032e41c2001c39d09fa0a144e1862f0006082467e930b0e32082467e954b12c621d41f7867d017a032406589a5203913f60018c870e3a000c6278c87050a55ac600843b0c5e082467e930b0df209d41878c41017a358c50e8898850b156400189c3143e33f4142871907f613f40df81c1029e1f5406480988fab0fec0e0813f13ee19f410c8c49253d13f61fd8caf198e11acab58c0119de1f5467a81bf02ca05e40be821913ee02f427e81dc943f06a42ac4a1d8ab6533a4d8c0c728a515660018c870ab233f438d8c4f04ea26c2507c3e7278915660018c8708ce313c13a830f195e55ac600843b141e331c19c849d0e3a031c67a933728a622942f88875119215640ee8a1b898205943cd85c8941f000c6438467189e0c3c4e1871d018e4cdc452887503ba273e0b291e09387000c5ce8861aad6) (q (ReplayFast.packedGroup 6 0x16c494839d1fce079460a952f1825167619e805b02660fe4a3881c1037e05e40b08047066618fa19ec57b00b604cc2aa85f103ca0fe433882b3129616748e194f3067a3052338c3f90b9e30ec4a5859d2386298419ec81b0f3a51bc94987c706560cf22f8c1e51826173c60c457b80b604cc2f8857b1252079421e86172a5e2fba2bdc13303ca15ea2f8c1330aaa17c2332d21f17a518ae1fc95508be307945f645b190363d9a2cec3f9038234b40df811b031515561ce805a8a7b1164a19443187ce28021a8c3e3137901ee23b879d1bd1016e03d805b03e207bc574428b8a56167202dc1f1026601ec0f78b0b00b6074c1a88b2f056626744a58afb238653cc598828b014608d40a5813b1652176c2e781550d9a23acabb428b83de267457d82b31296470ca798b3108ee254445787cf086a18c431e924726da4c0c5948125081a1d942e786cd11be1d7c3888431040e118c19c828b06cd0d4603d81f103de04cc585843500b618f452b9225091204ec05a853d07ae0cd40698afb2af6119c13a80c708620d446d18f288a7b489452b813b016a14f40aa86e707f6371a29ec1ef2a16176c594407b80b6074c2cb813b015e22cc0f8807b189655ac6288a41021626dc29e407b8b62016cab588b303e23bdc205840d026618ac05e807b0a7b016c45981f10cca29042ed815507f614f203dccb119120c3c2b0846704ea1c7403d93930aaa22843af85f126d60ce4664462b8b6207c402d956b015e22cc38381550c56176c332c97b190518ae2ed8cf08b63016c2cb813b03a602bc4db89f68a7b016c0e98597027626dc057956b116618c409981bf002e146c29e86710b610ebe23584671915016e0f2805a837b046c0b041878652302c331405b875e07c40998be3178610d44e88187017a15840de8bd5061e119c13a805b06a21c7460288a1114a155443a88c90be225fc2ab936b02ca13042d6833913f61a9c5f8454388d619920dec1f1037a25744fc854308c608a45f84543837a21bc0c380bd0a2f07741b1c165060906f60f88bc3238e145c0de846b14b906f60f88bc3238e145c0c3813317c602f40de81a9180a27e43e8896310ea07740b291e1037e06e45f883c3024a0ce41b141bd83e22f0c8e38517030e02f40d48c050ffa06f426086d509ce28840aa44fd82ee13f20c3c187075d0cee14781be8313150c461418783e207940c38bd5147e0cec60281891449061e099863d110a07940f88a3f011629540aa85d513f615dc0c389f912ba471c28b87750c561dfc4e08117045e338a19dc63d110a07c40f289b280b709d438d84692aa60c7c6b18c4112c20ce419d86fd0df6228c49882df0e96016c3588817111a4e8a527c1c7149d2986a798c1a94bf15dc0c34a5d8352301251fc1e5147e18f444281f114ba26ce4d98bd494bb07c452e4a3f83e2079452f8bd5180a2ff45128561018e204c2ed8a3f2071297e0f881e514bb2ff42ed8a5502a92966187837094ab15ac6814a53a40a2fba528c1f103ca2f8a527c6290c22146c39744bf863612fa524c6e704da42e42864a31a10216b48b449c1829e12f42d047f5885a1fd24bdc99d189522ae41393168feb0f1446842b5862628c2099c1330c2a1fd415a89190c1e20d60f581ef15850ad63fa863d10ca0d3c3c18441056a1dc23fac1330c26479c3fa81ef24c11fd60f890230266184c8f38fe7073a25ea2f0c5e10baa2e6a3bbc9c118a50f060a681c0856b0fb4aa8420f887a083a099c1e503d607c43bb813307822d62099c777078207c40f2877720462ff41f982b50bb6055409986e30b9e2ffa099c1f103ca1ddc0998a2510691dde10b82b48e03094c85642b5856a0f040f881e5056a18f44428133180610f4a978c04856b04cc0f581ef069e11041f682b50f06554495b8ac921862adc18488aa856b5074220834f07da0ad43c195510ee10ad609981e50e0254548118835056a2f1c60a89db18250ad61a787012a2a173c15a4701826607940f7869b95c253e450f413390160f0431e880b10ca07c40f2902317fa173c0f881e517fa18f443283f317fe176c09941bd8ac206f228bc2b3180511360b98ad285930ca41f783410482302c72e869b005203241418516842333dc0b98cc8826739443bb844d04221fd4380805d02660b22371ce510f36237c371819c8c33185c30c8bcc86ff0d0472e88e5048f071c12342cb86fe0b2a2d8c6e7037e16c46dc4a4788d6118c5ca49f9a9e63012045c2830192146c04f808a8d4315ac331c1110226032c10c44ad8ad64a92108c6610cc608421b7c82f17510bb6350836f05da12b2469c1110a5e04223c1c8db11a627e41ce81e5042e07ac5238b652aa625748e3878316c60acc1f48b50948f234ca8c89f983de085c0f587712186195c56487712aa625748e382b323662ada469c63d146e3a02204c0c108111e0e30b861916c518fe3738270856b1e0c10488db03d607940f781f713f20cc452388d3240611c460d955312ba471c15a863f07d230624fcc1eb03ca07bc0fb8a4713f229245e4899d183129261f592de93f307bc4fc4a47aa322d7a4fcc39d03ed1e0e10488db0f0624a45238e5114920cc44fc4a49a83a07941f58a49179e554c526c96310ea292e744897e9493507452481e5136626746104a49873a291ea0e81ef03ca1ad457089b31599) (ReplayFast.packedGroup 6 0x55ac2df81f70d6a271c26a956b026607ac3038abb1572241c55e45bf87b255ac2e793d310691076ab5869a87a707bc103841d07a6107410482072ad607ac5b2441d840e2d3c5708b3121860f66460805a87a733fca8c8c2086ff02c41e9435d86ba073a1a4c44f1399091eab58aca845711241ec824706fe0d04a038e5d0455081e10383490c7a21941048882867b030420e429784fe020c968420783e21a9c14b8207002b1e6c31c81c30fb215dc72385c30a32146c4be801501fa1b2479285be840f0a5c3cd86390d4e02bc10483490c7a0eecab591b308161adc408871103d6082419e8b6b0bb6081c0aa830901750a5e35380af04120d243698297236607242f081548da71a9c104834903d60cf42e78b9a8d6f07ac5cf46a786921a6e33e8e80877b03041de467da366016a317c31d06322bb21a4c81b174a0d2230cc1eb13590d261a4881b21de016c26a87708c0f016c4d544ad864e0f74a8f943a86930d241fb8c2c869307ac1a491b3095a0d24221847129fe1dc2256d4c7069107262b581c883e7016ca8c81f303de2adc905888088f307bc55c4349903611c41a4844525c10d2602d81e5069110760638b04877b031c57d42af88f20aba1ddcef710c90d265138b52837b07ac4d44013802606f2161c4d90a1d072e1de83490776072c206841d24d20b0a0ecc4ad096a14640ec86068ac317bc2a8400d81620032273c2d313590cf60f88b98864b471c434843f24fa073437c808d285d08260f2820885db24dc645846119950b06400891484174de4176420984125464160832500b608241cd833107f219ec19e820b17f22fdc38d80b10c2e10e4a1786f90d49082e02d820905820cf4273861708720cc41fc80b1285e1be43f3894b299a21b410544e780b6082419283f908860cc433d833d091e115c61085610e3a031ca9080b10ffa258405d942f1262055437c84e70e890cf602d820906620fe433d82c1067a0c945ef8be10c2e10e4058942f09bb1be4a7542c1867a236c233805b0412110c19883f90cf6123c06a8417016202ec16382c1043e25cc0848bef17ca14a405e871d0ffa13a426e8fb08acb281c143433d80b61f84104432580b618bc104420b82ca25fa054c9f707f602a450a4209864a159402d91b3067a02c40f8856117aa1c7410486190c2a27ec2ea8bfb0ad6082c25a870700ce1422338c28702a918660638bfd1876252c2e7886d11d22ffc4bf8a1b0aad082602d91b303e20c945f1820907e6173c8ee8bfc8c2b1f6431c85770da605e40be85b1949e1cba192c56500b646cc0588325017605540f885db17fa297c2ea89fa8acb18f402d91b3067a1f7c41381f113f225748e3832f00b646cc30b80b1017605542ea85db17fe2ff44768a5108721f943ae83fb133d0dfe1ec837e8aab116c33e43178c365362188c311062d01ee1f2807a8a7b10b429e44838652120a293c3ef29cd0ebe22e83ae8737110c1cd450b864a26e2244c8db18e10b4e1a7878284ff029413f411f8a4e047a14dc68f05350ac638c82d2807700ec15844518e3a2f8219ec1e5067a016c38680b103e211444e68bd50a1642c440987bd149a27e219ec1f11805080640d8ba480b70794100805b067a12cc30a84890b622f3a244c20100b60cf4259861507f204cc5df8489179a10e430c94f30e3225744b186a5238e21d437c87e50eba24444e08bc50baa2f242aa8bbd06c70d8c4bf45558116284a100c1e503de016c2aa881b28de016c19e84b304024f4c5118327159d155619e805b27a60804259869a84030cf402d93d304020fe40df81c1027e0ace2b584b5039214240358218840307940aa82b30fbe080402d833d096607bc50f85d5129600248e1892929e62b82159c05b067a080425993d30d4d080602d85b103ca0cf402d83f5091204cc199889b060a01a410682350aaa103c0aa82b304e21b5436f808b24be283c2598565040219c418788c48ce317545ed42b3940611f412b90bd05d908061828165046a308415985d51296306c4368a0f17f2118c0ee80bd040118ae8e9802888fb095c23e45f1a42e08ba2bdc2ed02a915563158f6706660fd44b3889b060a08d4034814f027e062c92f89810cc21ada244c05b27a60cf619e84890aaa07bc576455580b6546419e848903ca2f1a244c4890af60cf42aa81ef00b619cc2f886710d3e2bca338c1ef15e915ee2bd85548be304cc2bd81ef15c9155619e861503ca016c3a58929067a15542f881330ce22f323a5c33d0aaa17c40f28bcf179a1a7ea7c8c3a8aab0cf42aa861583de079456645f1826607945df433d83de1a7c2f8805b0c2a0cf40998b0f168225043398b430dfb10d4a97469f80b6185433984450be20cf409987df1042489469887f10d3e296c046845708de0c2437c81ef161e2d0c51e8b1d086a1f4413a8ee68c2b07bc2f8833d03ca2b622f8c5f1067a07bc02d83f90b9e07dc46a81d32472028c45c45f183de122419e805b0be224a42e780088be304cc19e84890be210d430a86a703ca1bfca758ae0891351c402d8133091220841fc84471a621a7c237922d0dce07044a6826d1a5a4c4a244c82107f2111c2449225166a296c34f846f0a6a292237dcdd307751a9e0f781e515bd173606085cc8be307bc0f28ad08b3b290c0e0457baa32016a19ec05b2a32167419e857b086a))) (q (ReplayFast.packedGroup 6 0x2142228c5708da07c466088dd194d021610481470b1a189cab780190142113c435829f2362094c227862703861f5c40f812b14b6021409940a1842608240a3956f0032094c313881f14b61be41eb8335014206f214fc3e71085094e0f68cb0842708240a3858d2ade00640f68cb28413051cab7801906ca2c52103c8dd1611051e00c8147283a12220f5d1e70bf60fcc0a4844b03860d04a0384e506d60e1c38041478032051c0f58673283a00345898ca5197e02fc93541ef9c9a1f920a3c01907ce07ac22289c70ce64d6c23686e1028e05241a09407070e094c8f74147801a12cc65f8cbb197a186c4ed814683d70064a0e800d012302446574147a36630e2048c00d03da2c4a03bcc7718f2322a02dcc3b167d007e26d80768033007c0f6801f08f60064048925907ae163402d8b070fea020457c4091801a016c103801e80b7006402d801f0122496423d83d703da163422e808103d62774104408182964a6c1f38080812307b4006831324b2491c578808d0f4e1bfc2f24019803e07b402d81ef00322c1c34f8afe8033084c0f7801f00322d0c8d989dd15d9006602d8c3b1296470c00f845d08f600641eb84d32aa61e9c57a401998762544457894b23861d94313845d089e02440a391b10032006c0928917053e0f0c3158994853f0c4c2694213801a07bc02d8b3f1606148c5a641ef801a007c02d858d167e2c0c006858d08ba10e43e78c3b129621b41fd80c712fe34940b28b21236611d43ce86fb15e1033e8e980b4810313f424281ba803f007c0678081042607ba14bc86f10e219dc41d854b0b65084ea5695590966016c21c882504260a5ca2b8c2a852f30ec4a585d12386055490487872459084e64a86cf0ba232420f7c01f010216340f98c8a803f033c040805b017e07bc22284b3073e42ecaac808d024a4a8c419882506120f3c1a680d32366119c243801f18be127466b401f8eca186c1098c470e3a34942b2886f06720adc45684390aea1d9430d8593003e0d9a109c2751dbd07be06780810b1a46cc19a83d7017e07ba067c08100b6033c57d84450966556457f8b07187620944a5834d238628b2067c08100b610e423380cf088a0e7caac808d25462094184834d236607ac2ef8208819f02040f980ce8103003402d8081190e12cc33983f91926327c61d894b238631e49048c7d0f0e11b429d91d510b90206006808100b6084c2599259052d084e0068081017e016c21c91b3053e19cc1fc82131876252c43691c31a4a0abcaa98cde855f11b43708309055d084e00682131a210abe00684670f9e252c4ab886d2386227c0ee81650802231c13a955318cd0a7e00682978186313a040c00d00b610e45968b03096619cc59f8b4d0eca186c8c7955280b7016c040829703da2c1214bc29703da016a14bc05b01020a5c189858d169e1c6caa587f512c22c8c45183e723a60244579833d09150a5e006824f83da2d2a040c05b01020d94006820783da2c0a050c7eb1412156c1e7864c8103016c0508453072611ec0f68081103e296c15c8cd5079e2822040ca5708a60e4c3eb847b0386020440f8a8514b61634157408188a60e4c046842d01020c4c40f8a5b0df2081c57a9513112e227c1b8420794b618cc0488703049d028602d8297001a1f4422d842d03da0c4caa987f512ba25949128a5716422104046813b259a081c57891d501410a5e02d800d03da0c4c5a6847b244a204c52d82b901a6031c810420991ba2b9a02dc209088a016c14f81f105a60a5c58242d380b6082414f81f123661114169834d01a61c7c3fb80d508d20cf45c78b23188a4c7c5158569114a334c464828685a70824412829f801a08248d9805b053e2d2c64e8b2718c90a7e3189375027648e425987f70b4e20843eb81c3150a296c29287550b050a5e412834d13de31fa109c00d097e3172104c1f300b5081e47d829e83e746cc1eb8335037b1fdc06980d50e32407c06087f701aa2bec38c954082670bec8bb405b826611148d98673037a016c6348ca108ce0c340f9834d093a33820f9c00d104a34620dec1bd03e3208caae930e83d72bd4583849d164904ce006813303d646cc5988311191602fc19a81ef81a603544ad41eb801a1eac92081e5801a009459641bd801a16ec5a6413399f6163467f40cf8b1a2cc202dc00d169e55645a5400d83e207940de805b03de07cc067877103d61864006813283d707ac1038b650872185c104820716ca10e406787710c2e13741bf4209aa5e2d42067c1eb05a62d4c273877113c6081c5b284690c2e1f3caa9871b13b62574352885f0df202c41988443285e0b1c1f08273019e2d5a0f9c1ef00b623620f7c1f309aa07ac02d91b303de26fc0de41f380b606f410481eb2a321f7c23c91b303e508268d9805b03de06f430b81eb16ee276c5b541ef840e07ac5d0405b837a0e7433e805b0fc207bc1048a3b0412081c57087df00b61ad400486170c7a0fe4aa9895d238e173c2ea8ad915ae12d4109865115a210e43f287e70eba1be46ba8297027e18ac46e8ad2873b082431e867d12722b520dec1ef07a60f641ce8adf041206f21cec3d307b210741ce85bf156a4f4c2ee8ad88b7f016c35a81f70b9e4f4c56c441d87a60f6431e8ad5041221921ecc3d9083a546433e81eb159110761ec8b2f04121ada1ecc41d07b2) (q (ReplayFast.packedGroup 6 0x22c311856d0c9217fc0f28bf9078a2de43ae92a91a52045a0f2c3e703c9093e22e86ff063209d41b882db1141082618c856d04121fd4127856d04a6061c5fb42539dfe25748e3845f04060f0c38c8319085e1bfc60788e10fc6157436a875d02aa1f2416181be849f0a244ee8eff17be2f4c4ae8c0f238e15741828769187605541598bd884130c642178bed0dfe303c38c855d0d4a23845f2861b0daa04345f341e58ada13f49a081bf0bfe05ec397412b83c604aa009c23500260c12095c12b28862f22095c4550ada04ac0f28973179907962b681e5041215b45069443030e2f020f2c56d03ca08264b98bce83cb15b432786230c9217fc22e8a0d28862ef415a8bc10e36031caa983e712ba25844b191c7114620f443a8c3b050e0b845e381550f5e3aea095c45d177e2fbc5f68a53016210cc38c895d12c213448e3883d0df24e7c3f185ed0c361d745f3853917ca157432d40ff80ce4faa048c0ff00321e6406786350c4e4d342ad858d017200948d980910296135c2d28c0f03c903fe00c8799019e163405c8025162a2d3c22f863504060f1426b85a51645033e006802501722d2c00c879902962cfc30d91b315e22c4c18c86ff273e255c420853d141e2c8205cc00d004a00643cc91b30c6608242c48b4d15e2117c00c8799072e080c1e181be804b00643cc91b303da00940a580b90c6a163426b85a5019e03fc6258c51109a1dda07fc0190f32052c05c863509ae1694318934d0ab616348d981ed004a033c07f955b19e6332c61d80c108c6252c436851681ff10d467f812b19d233243e8846b06361c64a7980c106720ac44ae89611062216c41e82910aae13ac07f414b829607ca05cc00d236607b40128cfb19de186c62780190f32003467d843d08360c6c37f80c30ac6472c33a8c86804b00340e980190f320d9452b8935244a082462780b90276028c67e802511d60c6c2c3857119ce11ac2af80c1056213cc8144213801a106a104c397115102e60068a570276489400c8799016a009460687b70171081e0068c3918ca30ec62e41f383a606e49b680a3016503a60068c3918ca134c62e40b982fa019c2e44081801a348202dc00d1626016c5a54019a83a006203dc1490171006600c807b2a2e020403d91b306ca4d1c2c680cf03da2c5458b8ae501221bfc2ae94f30e322c344ae86a5238e186c9658b0f0eba3662067cb0b196630ccaad8cb081232c5458b8c0f15c9020603d80192a2e01ec2c6808101d2335432785ff2366557410381f3019e0242103c62702960a2c92341f383e6082466489ef165d07ce6658b3118a633cc67f86ff018207cc3c540e980f6189c074814b248e081c3de81c0840f4aa42d085ff0a561922074c07b2366207c040858d012203a4067c1ed00f646cc06781d30c4e169c1fd820704261fd40aa85d10c5d084e5738893163503a603d858d0102207c8d9809103a6189c07482098412084c63c846512ba471c61d8f4f1895084eaad8c3e84132c64726896c81d3169c6648b2f07f6081c06087190aca0552048c09101d1081e26b85690dce180429b850f249209b2074cccb19fe33cc59880e9187507ce4a5886d1a49024604881ed03cb2c945a18af5078a06f622c8666819f07b406741478abe0552067ca0d1645028667485d119e10206040807b0d9e074c8d983e7003211cc2c68c0b0482474c067802907260a0c20683b90142051c1a887b1133e05520a3c2611299028617f85f104cd020603d808100f600642d381d323660f9c31381c31816474c06780290726146c20680a08257314418d838a814311cc12083b90f6a1d6413684070a6d02460f68b4e810b21b48ec407b803202140068091003201ec042c445243d01ee05081ed00f60284042800d164211641e28339003218c40958173169a11dc8d98af106321bfc5bc839109a6285c3ae88cb167e09cc43688b1029634941d185a10b3e02f411884bb0af2067418341339a4a429c1d1407b814202140f6800d07ce00643ef91b315e201ec3ae8765167e052c6ba85a125522cdc25d85ff0af2267c413819d13f901ee00686ff2596252c8e1807b1dfe2d32050c00d2366313c59680850fbe006420d81e50dfe04cc66380a1129630ec95a8cef0eba052c6ba934b0b42339c2ff8579140612ec2b3819d25321edc0b185810a520d72099c085003200343ef8b2d083601ee3e983e70f3a093405a8631279e01ea074c94b014321b44f84085801a02143fb80a108362d2a050c085014203a40f6812b801a283459040e9803248941f380cf9816033a050c00d19f6021400680190952313c23586330fae2cb43fb85a703860c6c31d80c11d86190437c851314ae542c4cc8611256216a2042c00d003202141278019001a03a40f68b4c810b003467d80e919f9006600c81472ade021457b812b088a12ccaac8c6f18ea15d40508c7318ae11b463581730f1a030480e8297171d04ae0a3956f0032021457b81ed18d902861b28146810b051cab780190b1a02842228c57104a11b406a80d3010a129c1034085828e02849518309088a315c236839f011a02142c6956f003232a439a8d2510de23ec8d98ff91879028609580a103da07ca095c0a1028e55bc00c8b0b018e277c8d98ae48143051c2c6956f003232cc0a3858d003255bc0f68b16810b051c2c6956f0032) (ReplayFast.packedGroup 6 0x21ec40d828b0af2556c2af42d982de0ccc19385830313208443d416f82de0ccc1938189160a07840f38bdf16fe00644f9800883130c9c1998823088e05bc9ad8c29031207840f382d903e22f8216cc8230c4a417c16c871908122dd45c78b7a85b3208c312905f088e0d94367866517b62f5c38c80c10ac90626411862520be28f40fb86cf0ba22bf20b7c189065a0c9c0b78bbd06660784571416f864e0ccc19681892ab230c40b780d301aa1c6441290448313209437f8333065a0c9c18485f101a606241cf955901aa0b6482090450a5e14d481c902b0e6e40ec130825b1eb6405480c80fb076d0b6621e86ff0e6a556c30b418981a61bfc3ef8623086a1fcc23893af0c6e1c4449082d9011e4104672857301821bfc3e78aff159e186c93e90130312252a21ac435160e07845f04435887a1bfc30b85e707ea1b3c21a8567133e17a46d3461786a62bfa303c61b0d4917c64128333064e0c242f845e783ce179a2f8c43d0dfe0fdc84586370c9e156c2f8875d0fc617a458381e70bce07842598be08be3267c6b9843515f917a64a58953238624c43a686d51e6e48222f3cb8108124cc22f1c6611d6510d61c58c9083ab179c0ea82b5244a0234319858708020ce423185e306a210d4a2483f70df230b44d387d10521178e0ea927b056907562c38463080211143e784390bc60adc8d981d506a2134c2f486ff0f1517a619c894b0d7209d490f85828bc7161c0b484630bc60a44902896310ea25fc2f3c4d50b05178e40d84010b0e0f1c0b4818d125206141fb9072801746cc00545e1a36600f22efc7c9280a1b943f6424b818e15ba11fc24b0451089e0f182d283ff089c0ff4191832208fc8d345dd883a176e0f1854a86f70dec4c2873b0e86464a2ebc40d1c79175622e85cf8866538a2e1c6ff066116fe9ab8a35131900360069234820b00340824003801a000a12ac00d04a916ee00687ee8b5300349c545a1801a4ee22cfc00d1a71164e00688588b1300345b84587801a2c822c1c00d160515e60068c2e8adf00345be455f801a32722a5c00d183914ee0068b2c8a7300342f14525801a179a291c00d0bd1145e0068c7c8a2700345fa44f3801a3292277c00d198d139e0068cdc89cb003466f44d3801a2cfa25fc00d175912ee0068cee8953003464944a7801a3182245c00d182d121e0068cf4890b00346894479801a3452229c00d173910760068cfa8837003461c4401801a2c4a1ecc00d17110f4e0068cba873b00346574397801a32f21c9c00d197d08160068204870f00345d8436b801a2e421b3c00d17710d7e0068b6086bb00345db4351801a2bc21a6c00d18850cf60068c64866300346274311801a317217dc00d17950b8e0068c0085c3003460f42db801a279a169c00d17d50b0e0068c108573003456e42b7801a2b1a15ac00d16950ace0068bdc8563003464b42af801a321a14fc00d19f90a5e0068d18852300345a6428b801a327a142c00d18cd08461f88d66835b0d7c0d68b8682db00340508b2f19f6079c0f08b9f1806189c8f38024814300340b68ce9042233dc67d80a10c42543467f871908d60a142d787ff12c220f40ed8286850b003467d821119ee05b4050862119d2543467f87190ada552c4b08963107a21d4143897f0509084600687a519f507363d48df482db003467d8623001a33ec2b7934d19ee192431b8cff0e32552c4b1816d19e207342e98b9e839b00340b68cf10aea33ec2b788f9107e21d4108901d017a04440858309039a33243c685b30982143c36a8690839b023444383e7180606fc0e0861d049604946c381cc8423169c108416d90ea169c0b6828b042305948f082108517003467d856f12fe4074142cc89017a340a0b6c875173e05ac0ef897f1806322448c8cb102da26d466442538fb61f7402e4229843e11248f98a19280d0826205942c81c71f849258471289e0cb48d981af062a079438d884904520824071901e845346cc3f081af249611c40f283f5065a09bc86686d502aa159c4fa42098d96497c03494cc83cb003417141af801a4f720c3c00d002632bc6008c87030e0034627827508ce000c67d861f018e0c3c37f82851455061e0068cf5001a321c0638467020a1c7405880bb19ce0a1c47888770a2d02660068013190e33d4600800319f6187c6578cfd0e36554c4ed895d12c2313c8e3883d016242fc61d875d19de14e467380c7050d004e00680130006175c042c00d002606bc00681e50026061c082808508ee078c006845d182e2fd41e283390412221413e8133129630ec60883fb011602c40e081bf13ee053c04c413382e604ca104c17306720f1418c86ff142e0e4413988cb026721b44588132810b003400981e508ba10cc0f18c1717ea2f7406383c51a4a0c4c04241e5801a004c0d78187045200340c3879d07ce004c082845d03ca078c60b8bdd0e3a031c18980b101760554453828683cb00340f18bdd049e2f2a0c3c00d0026000c2eb800d0026061c0d781e3001a305c60f8a0d17e9061e0068105035e00340018827030e00341f381e3183e3bfc4ae91c71876304404591d30419061e006923501aa13bc89341178f72428a009c1172a1a18841d68012822f115409581e3022e082460c8c0f0ab6094a08bcbef18420c6422e856d049e2f8408b8c1509a60f140c38bf8822f))))) (q (q (q (ReplayFast.packedGroup 6 0x2c1a0f2c81f0005066e0d8819b1ee106ae0da81e4832b09e40ca81ab1ed90086010801b01ad0a462ce811284f3411c0cf8f60840713b46b041e583423db202dc00300b50006000949f0a3a391a0abc1bf02ca055c09595450b1a079462941eb903e53cc42680a083cb15b4057810b035f02f435b4157837e05940e081250ada4c3c327929718a6207c35b94f31b0e028405e895d0c3e042c43491a482530f6c80440e386d60f141ec40cf8a1e09e201dc74f007501ee03593ea80b7016c01586570079016e005956d110604c41f581af185a2c9c0f2400b80f600ac005805b025212641bc407b80b6002c094844b08da0f5448c849300f6134c06782910cae07ac15a861b13b617841a8400b80b6002c07182170a75038e071837903d20ada071c05b01c60adca0e812881c7002c49481e90a75033e10b805a80170a4406782b500b604a400583ed1232134c30d807b13b646cc1a8407b8df6016a005c29101c6002c02d807b0251038e29d8587019e0ad41a880e3056e04a402d837906a21bfc219815706a5033e02d81290c66033c8f3802a81c714ec1e484650405033e094865700b7016c29d8129019e00aa068c6ff08b5017e38d9553063e0c3c4b088a31279016e09480e3088a1004a1d935b138e05bc40d82b5052210e402d955301a2257404688fb23660d4437f951280b704a407184452876271c0b7805f00b50de6094801903ed06be0b792b7035d08ae6e7822a86b3204c43d43378f8e260c3e543258c6e20741bc42df84c251aa15cc1df17fd096640f877519b2519c129c5290c9d088e19486628303078c56f40df87f6097415c82df0a22037c25b825281bf097416f850f0446037c2de84d681bf0ea412e82df0a1e0c9411185b70b7a144429983a904b201a492e818126da02ec41780df02510c969af8aea85bf09740aa937909c50ae6111825d09961b4413cc4e302a9088e924825d0a1e055412e84e283ab07b42c181e90ade078c1598431095230ec4a5886d069e041422e91e1110e0594ab381088377187c159861b116612a2098c0d9076e027401e40e383aa04a204ec09d2366038c094409d813a0cbc9018417065e0e1204ec3f90cea11c42219551001a0354a4b8131082e10541cd832f2366088411181bb132642e404e856b01620b1c29484df02a90276197811302220274a0941bb8dbe1ed40e081bf0236058417484cc82630fe433a841708860cbc42a4129825204c440d88828263220c094803d05720fe4238946f0926555c616830902de110c20082b508ce031c1a8861f120104a6148803d0572220c1fc8701056a187c21f8129218254bc1a84129857200f44418701056a10fc30f83f9052211ac2c187032aa61c6c352895d12be258437c91c7116a228c85f875d05be09e419b858706b210041968325024a04c40dd816502510d661968652866f0ae401e829111061c0415a944f0e050b7e15a91c7217e1d7438d843f0c3e0fe43e88831066e3474200805b06720d644e08587064a11b427e830918820b7c05e8231257e2432381c5830c3e276c1a84701852211ac3e8880b0fe234c44e3927b0e021004184846f0b0e0d440068437067209d44d8470182de1fc237dc58302de4ada370c1e301411b4e219843d06610e1605891f2847711dc0ce823a83ff1dec0ff8384893305240bf84988d9714ec318893886572094195930887bb502484d41a383460f74a4841a387ba09040d1832b0f6a09ba364d1190e66446a0d1c3e103451ade5ad94f28d6b1bfc1cb41a388e655442068de8832f068c0cb9048831f3d940c78f728d4f3f7c3988fe08d3f23d4325469b8d3641b40cf8f9e8d3706840da8f6a87970f241e584f2825f0e7420e84bb025e13ba348c7d10f9e0a5a263c4c7097519f637384b50a19168e37f81f505660b4c1e5845b88b609d444c85a28ae7209c00680d50ae50dde1bb927c8ceb0cbc90344fb8df251b2274d06f033e3e820d6cf7f0eba04941c48f770b1e06b2271c4e909f613e42718fba896312c441344ff83d20aba274c86109fe13a48b146738bee5112333d28309a119965cd81e316bd18be77f862e8cb7119c0638e1f03b91946157864d83c60aca0dcc8892916006c00781bf03720fcc0b04641801a466231ec45d08ce0aba31dc7190e3a322a317c1e317c1186630f86a4875f0ebc0ee45f98bf24da230bc6231e42517a1bad35725aa1b241ba449f888a127a27bc4f706620c4c2bc45f18ade0c3c2c445e9883a0c4c2af45e7883a152c0fa835c8ae7449c27b8579050a282419844f7861e0c6415744ebaa4213ba270c71905c1137e26f84f709d613848aa44f7a2de13dc8a24429a92613d4274910086e70fcc51c42fb867a000c1a842a9855210a2095c5e70ae62d4417d88251032207c5e18bcf179a0dcc2f48acd1dfe1c644b188750c46517c2b685ff0c6a2f2409583f30ea62f1c30d86a50df212942ce8d03177a23744bf89cf178117a617d85e7104a07b45e145e78bce2f0c2f481ed159917a6a6d82fa8bcf17a42f38bce8bd30bec3678bc50c461c64a798961107a4c3c82f856d1792173456645e79a1e0bea2b9c2fb03d22f0c41281e7174a2b322b3c81b0acb328c1704435903621ea1e9c3970e4a0f4a1dbc1e105f50d4e1a984d286cb085c08242d9801a1a920b7c327065a0ccc0b782d90b06) (q (ReplayFast.packedGroup 6 0x7a407183d90b1212fc0de836a81c70f2c07141c5aa1209c20cec12f08a505c646f87210c721e6c459937712fa475c391410789060052074c015090603a400180151252107402c839708ba237c388863908ee04143cd87d90102139c0f4833906ba074419e8391119621b447488b1020e07741d180bd04620bf42078ef6820f05940ed85c9054e25ac26081c50aae156c33140e9800624a42ee4015800624a4074841d0bb646cc00a40e9802a016408286390f36067440880e9089e02b442989790bee215a074c05902e2041c074845d0c9a0c4c0f182d30a5a0b0a0cec059002a05c408380e91252041405882090df2270c09c819d062619420cec5d502ff0f1411341398c36187c161410780b204140018015020e04e407481e32366144a0b8c615020d04e63cd8475131e05fc1f3894f0b4a072c3b74107925200548d9886481d3005402c863912521e6c3ec80e908a6077c171844f077503a61ce82af027a12ec61d894b10da0d8a00ac929002a0abc198827508ce01641ce8003083a13dc37f84ae802b04e405b8139020e016422e830b04ea0674074838f0dfe285c1ec83cb002903a609c80e903d20daa074c45d00b2000c0838139033a1f3c13a830b0f3611d44c783e501d21bfc0e68897129624ec4a392cb006e07a40b841cd8e224d144ff419d800605260f4835c8273000c09c833d0292283c2734139925213dc1fd818d00b204143cd819d0836283c09c83c5069906760838149061601640ce81b98f4e03420ceca0f09e50526083827506160fec0c6805900064d1408286390f360e3c09c83c5029222cc113414987f6000c0a490b90b8a4e742e486870bee182c0be833724be26044ba414987f6000c082826707a61ad410a93f0827343f47c6825521ee42e413390cd1406055427a90f4820f24a40a880590006157c08385a10af24d1422e8929037613dc37f94e281d30164083801507b203442c4401588ba24a43698481119a471c001805901d2106c1e980150b4503a6001805901a207d407480150255041e0ea8488819b54ac4bf40b783d2162202cc3f1041e24a402c80b700160de444140b7841e02dc4948a36816f541c02cc20f12521e6c02c86e3020e03640ce814901ca04e431e80b703c60acc18981bf075208640b2811312fe0cbc439812b11460dc205bc14900b6107415782e3018e1b6c525833110de112419780cd238e531405b419d841e24a4432820f1252041c22583ba820f220c0a4802a80b3016431c81cd11be1c843bd8e51033a1e6c37287c880b3083c4948059020e21920a8c4ff0add041e107892900b2183c0154103835613a2030d3770aee262202cc929041e05244418061029a054402c879b02061eec3608981041e055431c89290f361b94293932309ee041c40892ef04c215744c541078c720b049fe841e82071f24a4a820280c305543cd80610f920e04a4a820b04d9018610780590ae205440a486c10c7224a43cd89810f760184408841925de00040aa852704c213dc0dc842880c31b0402c8981041e15c40a681510c72201416088630d7e4ff4394860b26461bd41b68de3020e099a02cc155041e394431c89290f361f640309573082a102c20c83c100b21f5435f805d0de6391c21881490b2252540dc810288630eec2b843c1a4561f1202cc06102aa1e6c3e587c70d7e52543bd80590dde522c4b591ac841f2064a55417990721b3497c8008827b15dc4be937702f216c2052c00b0c460064107815509ae0ea436785ff014a0a1c25a859b0f761442052c00b0032188ca8683eb041e055436794f312be20ec4ae881f0e3215d405284010f1a2e3c0b985b30a9a284433b861d15bd029600c800b041e0554367881f0c4654341f594f312ba471c2c2843107e61c641a080a515aa2cbc47790bf15d21d7468e40a58782002c1d481e315be10cc30d86a50fca1be437f875d094a04ac05284490c5604f43424431850e25b40f18adf18762b42143cad903c62ca2107c00b0032157426186232a1a0fac38c94f312be258441d883d050e15440ed85ed0bde17442d987870f1a083c200d14f1631083e06380bd0aba1c64005820f03c62b6456780e1064609649a2812b13762b7a107c0bd00162ca45178259064639c45978ae90612083a1f5cae103c62cc21edc87b00150f565ad954a876f1e542be43a98ad615a4005439f8b0227b402e41fd8c7607f413c439b8dce0e6c2b480ce8737209408d84d900d61f2c1fc87ac85e318d434f40dd81ba078438c8450823b0bc408e8719073e4c3c2b48155015e0e6ca908961107a17344f9879885e3047438c839f261e14bc547855b073611948d980af088a2adc564843d0dfe0b9c4ac8ab9061211bc94342a98dfe2b2208ec11d2ab20e7c0578563159504761cd838f2ab2291c8d98b73073e02bc5658627088a42ec0e183a90fae2a3c411812d2aba541408e8799030a0c6c0608173093a419c8078b8105e20aa21d4d1b32ab22dcc5dd86ff073e10f426a80af15960c6c04694c117010e6eaac839b093e2e521cdc39b0e320e7c0578445104a4d6c55e846b0182158c18d933112b2274c5c9439ba366127c5b4437b82920de66b581ed0d950d4e4eb8a32863f0dec4c2831f0d910d462db85bd11150c7e4c287370e7a447a15bc293034d0ad697d81e903be2b5213cc7190e3a) (ReplayFast.packedGroup 6 0x64c0ba8073211e412c08a80f101ce01b47f8901100822872017cf7500aa41840cf80232146095484b801f26f2099a011c7b52149007e7ba801f1a36426c3dc8f75003e346c84d8167212a049c0e7852b1fe2015c84b94612022036c03c904b00aa4184851939504ba06441d0908e803f01548308f7500ae425c0cf80231eea01e4825802f00ae425c02a906100a6067c84d859f212a14040e780fb272a007c4259271066e163c39e8197214201d484e40fb9eea01e4825802f00aa4184029819f06c62414427801e80f3015c84b8f7500aa41840cf80792136346c07d8501212a00cc3418117272a0d8c47f923b0691045e03c909b1eea0154830819f00ae425c68d80fb0a024254201843081f7073c9f28f7500f2426c68d805520c2067c9ca8363120a213c7ba909b033e0aea03cc057212e3dd402a9061033e0d5c70d8079024e059c0e790950d2e268c024851d21425234991908f0b0a4a4403f90a3272a1d3c35d83a10a720d843c8407980ae425c7ba805520c2067c011c503212a100c01140579eea01548308053033e08f42d6825506c6428c47e92c705da1abc0db40559eea01540da8057212501567ba80fb212e01e484a81670a12015484d8255214615a41ee83a880af3dd407d909700ae01e484a816700aa426c12e908f0d7a045c17688e308b6106208bc0fb212e015484d85ab022d03ee7ba81b11eea01e484a806b02ce015484d8505039e2ccc2d38363120a213c278407980aa426c7ba812100f23dd402a909b0a0e114203ccf7500aa426c281909701f6116c12a807921462114425872b24e20f2c4338362824308f4a45909680ab11240908923077e119402a41218892107c7ba8d1b096a1b541ab8e1b1c2e1a0433f90a1213a36e429483510a4214c40e781210822065a20fcf751a361b5435786b1212e423c280841e88cb3dd40168ff10a56073c0d882ba80ab240c1df8f751a360154847845b06c6007c2d3924900ae425a22dc1b11ee901567ba8d1b00aa06c400f44499eea346c84a844900661a0c95692290691112636a8f751a36143435684d92145107e06f8270883349c41b143d38c6a391a07dc0fb047906de3dc909a81f703ec83085ad083d03ee20c83d3031a073c22481b701f601e4422884b0e5649c41e583630b4e151c80885450b3a427c08993f7252e002a224c057031a412c017801f109649c422490a10b1e0cda224c3d309821ec406743cb871e0ed41e5441988324254283844888a303ec0e7444984e2015c84d841f0b5a41841e9818d036e412c017801f077e248c4a284318f66428220fc3d30832425402b818d0862141c20f4431a14a1304214c7b5019d107e84d86af06c64fe417643d3831a0f4a20cc18d07a61304255850d031a1ec485084038b163094917833687bb1ed443d43d384aa428a1e5d1f7211d01d637780748783009c1d093ac87770eac088429b84ea1c6caa5895d238e23ec23487d1087a276c47b893b128e20c43f1861b006e1d4414d40cd819a29621bcc71b08050d9644793ef0fd108ae313801920be1e6210bc47304550416082832f0612094c1b2816f00060cf413a8217106e0a5a1b2c00304a604141b2941d0bb90d960018253020a0d741b2860f0006179a1b2c00304a654640ef854a84a70cbc12986ff06ea0ccc198425386ea0f04197837906e2094c30d87e71296470c1dd83312aa60d9414243bb87820de4197837104a6186c1c0c3bb0fcd0dd61bc832f06ea1bfc1e0847b065e0de41b882530c361f9c4a5838111090f061e0837903c60ca415943c182de0ca415743798c1e0412129c10506660de425d860f04a50eee4a58381913e29621bcc333020a2464811886486eb078c0954371887e10f4095425383c60b0a052c25303960dd4585843900160dc4594863503ee18dc59885f50bfe1c64a79895d12c2471c41e80a515aa46cc57486ff0fce1f8c2f6875d0b3612d43d08814814b002c31a81f703be0292129c00b06e22ca42fa85ff0eea207c66c82530b350dd61b88b290bfe24fc56a837116521d5c0ef8abe86e3002c31a81f70b0a0dc4052c0a5157d0dc6005863503ee174c59440758d8e01d2143c1e1050d0db614381ed17f909b6333826c86c7136c292434989b64b2219bc4db0a450bb626d84c880f3136c03c41558bb20552162c4f902a90b0636c8154854f1b5c0aa4129868204a20cbd0c507b9063e0cb818e851b016c258426d8ada185a114c3ef0451021623d8084844f0eec0154131826224e2107c01506e9004e23d8012817311ec05c409188f60242105c3fb1c51009606c802483eb0cbc16240ad815a0d220eacc8105d9073619784ce839702845974035806a016a0dec43d051905fe22c8a1682e3003c24d4159861e1e9a083c01b02b103a64479342812b1b349e98008802b083c00a405983da002a00ac059002a002c4948095014f009401540959252220c00ac929012a21945078929012a0054432409b88a6077c171401581d2005402c81051252297c045809b073a13bc25d84631876252c11a830510da059405981dd017a269204dc01514be025402c809b02fe078c289409b87f603a404a8059044e078c16185131cc20c5a04ac0e9002a0164494810702e206f404d80a70129026e02c8015020e24a40748171037a0fec509809b012906f6001819d1386))) (q (ReplayFast.packedGroup 6 0xacc08b833905a6016c2a583ed237a554c20b91c3017e04741c2800a817f258c43a89611146101423080bf02620c346ef81dc822f045c16980e3056605bc04e87f1039d05be08b82d305c2030c28980e305660d7c01e81a90006152c21c955302671f44230895d12be258c41888b510ea0e8c16b901c822f045c20a82e10186144c07182b308c2016c2a583ed092e554c4af91c3116a047404e835f03520e8c118821f1a3a1eec134411d881610540958371036d045e08b91bd05a5045e08b803d0006152c1af80c30326144a08bc0e305660274901812b05a60fd424784470371038e07181bd05c1038e08e80c30a26153c1698339022e038c4ab87cf08c6231c139894b059a05bc237881b002a125c24583c3026506f608e811729f2038a08ec11708720dc425082d2822f0b340b7846f05de152a071c0c30a261f3c071812b013a43bc1af84a110360b4c170811d0079038e37f87e30fce1d742f58139059a05bca2387cf059a05bc061851305a6038c005808b022e0b8433d819306bd045e00580c30a260ce423d811d06be08141fc89c110f206fc39581650166122c63c878d1392257c401854881c71bfc2b3887a8187045c06180e30566068c0fd40e38186079c005810501c606f40e7c1b9025506f6221800b020a50ea0dcc275061e152c37f8467095d030e2a5838f08f60d7c04e83df02561bfc06180d9020a068ca4d82b305a6119c1878275037a23dc87d8f8d1142234c10280bd10f24cdc16e872b0e2e3992061c54b013a04ac37f8371001621ec06182b3095a1592061c00b013a030c09541b78dfe225c4a5893b1bda1f8a071c85105a501ce071807308a506a60b48512832721943e7843903be047410082e0823b118c0b483c70672041490286b712ba257c05e80c7106222d41598273074611bc8e240e9a212443c32e8f9a818b15a4086407980f203a40c980c5023a048437f828913ca1c646518619156901e60628193023a01e44f5419381d2031408e8325022a1c64aa5895d12c2471c4518a5903260cac5a988ef16fd064e03c80c481d30314074856d0666064ca508b6e832703140748325022a0ccc19594d316ce23744168b6881d3031408e80e9104a05d2074cab703c204aa062c0c506d6045c1ae80e90b12064c005951906be5494090419386ba162437f843d19460482062c12101d2162408b835d018a258449881930ade068c00586ff0e32065e18d8d8e832725748e38b2700165464477835e8313094c0b780c300150316aa9856f018a0e0a08bc0030312002a074c0e924f60d72074c443070e05642f0833301d250ec1b540e9aa320d7c21f80b106660d9c2218c7912ba471c93e86f906fe0b1c104856f04e61c7c9b091bd07b1031606280e9070d03160628193108e0024199856d0656045a0c9c11d032e0ccc1928185022a11b40d184950325065e03c800883272dbc5d98b7b16be187c4ed40c5818a209407441178162018c08740e981d2045c005816501821adc090411782ca0ccc2b581850346018c2b780cd052a1622062c0e902ca061423680c510f6002c1d483332486068c001835f00c615bc125835d12fe408481c886f0e8252ba062c0c501d303a43d083550ff205940c281930346018c08b856d103a03544b49166822f1fe408b824b2059064e07487a106aa1fe41b788250ae219b400540e98f4206141aa87f902ca11ec8b58117023a15b41b781750dd240c41b280e92002164c82b41178ae2045c0d1824b0d6d06464eb835316ed05d60ac811501f643bc06a840901a61c6482241598fee04820a1c51d2521048608a8d0f022f045408b8589028604842b78467000604141ae8159103611c4921835f04961b6a0acc00306ba15bc229830b02b206e41ec415983c6183c1af41438242050c22981e306be183c2c4831903520d7437f810508ee00541c383d902b2120c1b5415988ba0ce41e2817f0a7a09cc09988ca82870804090c00b086a002c0f68452822f0454962845303c60d7c2278226822b04545d08367022e2dcc0a18d050241050e08a811701f62dca090c1e316c9045e08b8bbb022a2e8422e83670c461bfc0f1831916ca04845d7861b0b9e07b41e18acb0ada183c77b85971716057c48d840d02b22e049a6932512ed048608a8ba1022e2eec0f18b6506ce07b4565856d015e183c9b68b8b0286093c1118b80822f04545d081e303da091c5b2411586ce045c5b98121170205d45dd882301aa25a41878115224e0ccc565417582422e040638467022e2dcc1b3811d0db62d92090c367022a0cac565411786ce04745b28117066607845654117822e035409083670ada193c412836682432e0406389691596034c18a901e822f12e41b3411586ce04744f440fba3661312078c23d01263e3a073c40b0cb101e640f844718523cac62d8cb901aa05bc06984090e3a411203ad06b0b5a443a039c0e309de0f1c1ce406d93962afc18d8b6a80af28c42d785ab20f101567a38d1b200501067eb94811f6d00ce7eb87811f8900be019809d061200bc18d846f07ea1a24098401980321e62019c939004b5074012402f862a0c6c2bc40238046049c0ad8f8e80473e4c0b39102803f007c138801f21263dd402a906100a6067c01190a3272a09541cc9097005e0d8c281850511fa241484a81cf0e560bac427803325e2) (q (ReplayFast.packedGroup 6 0x45e22a8104820307a403b40eb820a207caa1922481c71fe4a8040cb831a3f6489a819f07ca061484440c38d52041203bc077020a032ca7a8115018615b405784a5065e183cab585e30df203ac31a85970612540438c87f911c2072436a815f249a033a061c10501960ccc2b6956b0c9e02bc25280770df253d408a860f065e0c245c1846b0e3207ac4ac80c31731032e03b8105022e01dc19980e316b20404050861f065e2dac06586fd1705040603b80e3020a15b4ab2811506660cbc5b594f312c2228c52c832916ed038e0718077020a15b40f1956916c5038e3ef832f03c604ac37f80e28197040403b8333065e04745b580350195047603b810103c60cbc09586ff006a2d8a080c07706660cbc0828101006a078c0508b6b0652187c5bb89db022f53d408a4101806a038e03b832916a60cbc095830916c60a6c090407781c6183c03b40cb8dfe028203bc1050ada517c03b89910196027c05590230262033c373919680ef04142b694f50c9e032c29a82030d260cbc3dd82610daa1be4080808d0c464d3418483f3006a045c0df92ef1b82488412d828f060e01dc4b089310ff21d3203bc333037e0594197811d10da25fc03b411d866607540df8165065e225c03b80c712fe54ac0828333065e0c240a3812b03c6055a03bc62f1b4a01dc08e4147a66e32ac31d40cb820a15b48118623269a0cbc252810b01961dcc13686e7006a143c2f193e8819704142b6810b0116032c1b94139879a06fa098d50707de53dc472411d998a33e462682e71909045e2848b330a2201ac3e081be81c70414311856d065e17e4071934d02e214dc37380cf2492082a071c1050ada193ca7a945f0c464d34199832f2862004c08b86d527760ca413282610c760f3c0df81c102ca046c08e80ab02c21eec40f81570d56028429a86ff01c50476199810529ea18ec2b68309094a042c37c80bd075e3b4c4394117820a188c2b6934d019e0d5418240f58b1e4152071d13521923f648b989a1233d03468a2823d1f6102fe05f87811a363ef205fcfd1047a45b2054c0a91f5e52047e840a982ce346c8a94085810a3ef40498fae810b059c11e914280b70ccca4d40598b6a219201ec65d1f4d00de4328037110600f424182af0b2a0f9c0b28105047e0334198403d802a00dc2438883020a21943e98187007a12ec35085f2807b1e744328883002a061c1f3824d0116083201bc1e30009000e001800a800b00f401b80050256021402c810500b608a4432408580b200dc001854b020a0b4c02d80bf01ea005417094f312ba471c61d82c30b4a09240ec405b806e0014058812a80b301640b2803d05c607a4182835e80b30164170805b0cb60aca02dc05905c206bc01e82e3006e144c0f4835f00b6122c00280a90255016e02c82e1007a0b8c01b80030a9607a41af80050256169c46e808504f60aca02cc03d05c600dc001854b03d20d7c082800502560054245808507e6087c1a1863f0be60b0a002c03d00b20b4c02d80e3000a084c005400580b20b4c002851301ea0b2401e80e305c2034417140f5807a2192071c03d10ca00f402c82d3000a144c44180e305920aca071c05905a60014289859502ca0332068c9dd0565016602c8037806e002a02cc03d05c60c641448003020a152c37f80bf002a016205fc34f007a0b8c00981e906bd016601e882709c2448c9119126806f00f40f682e2800b00f417180050a96016c00182d300160f141ac86a305c1001601e8883007a0b8c00283c505a60f241af83c30dfe0c642178105204604e43f38953113a24c401b82b300b2032c0648a3880b3340c084855b011a282a01bc6ff085e408c09c8380800b1bfc01e82e306321f3c22c842f05b60e442e788cb119a04e430d889f11f6471c3f18005006e0acc068827512761ae42aa868f067e1c5438b8766806f00f417184590722233c498831901ea00f417184590722233c49888cb2386016448982e111be00dc0cb800a80b300f417184e111be016401bc03d05c607a41af803d05c6408c0094005807a0b8c21786ff08b20e4446691c70fc6233c49888cb11d2470c18c85cf027217b416d8231278202fc159803704e609dc07180050ec61d8444a8817123e03d408b84e1046211dc17f830706ea02f400585631006154a08bc03d05c61d24489874705c211dc17f83750016385c0a340f58e221d243a3855b0daa04343fc40e3806e09dc20282db007a0b8c18c86ff08b20e444678931278210bc46691c70fc623ec46588b12386173c30d81390fbe038c3b3874f0ff60e94170801502e6122a071c03d05c60c6414486810d1e1d34151808d01ea002c061c1c90ff100de16d803d05c60c6437f84590722233c49893c1085e23348e387e311f6232c2e7861b0bda1f3c152817f0d720a8401b833f0d1e030c389876681874f044848679282902fe18c86ff08b20e444678931278210bc46691c70fc623ec2e785ed11961f3c2f280d104ea24ec01b86b90d1e0cfc10e887f0cf21c54376403d807a0ccc005887b10360b8401e833300160c2407182b32a6204c201ec0bf040200f205fc00b086a00f605f83c3092e0b8407182b31042152caa9895d2386471c06182d3237a105408e809d007a34741f4877d0271030e061851301c60acc23083c707fa0d7c04e812a817f0b84061851301c6) (ReplayFast.packedGroup 6 0x26c06a80d9099905168d98029001600540a841318052002c03180b1285e46cc34c8003104e1ed43dd8015026208840a28151830e21920a2c9b708460e7a098c02905a2002a010c6e70052002c098860f00c600840898111013e16740a292b710c90516014800b00c6035c00b806710ca125c8de87b502a10086014800b0262183c34c80630006051401081690ae604cc00a85be82d300a400580630006125c22087b5091e105420b8471001a0354a3e86df03fe01749ab8345010a02240fd830f0dfe157a010c0290016018ca4f852b23ba0424a30802110ca125c42891bd0f6a39e40a8c4710b92003406a819900f10516014800b0262018c1128151293e14ac0848145136d0546014800b0262183c03192b7026649d4a4583010d2a052600a809a826700a400180850bba1bfc44241318d3200a400580630006280c117822b001e4e441d49275034e0704042835d0dfe162207bc34d061e145a073c0f102ce3e4206fc063022103663cb92b8816f114c0ea8486814700a40018148813702040518433013600a400580630006209c05b857301aa04c40068313051606ec35286f90e7e07d4320821f04c6168489d40b78052000c41380810146026c05b80290016018c00181e3000a074406c86ff2246178c0e98ef70b2e498c205840f027626dc18140d981b20a1205bc0a3013600a40058319016e028c18c809b01b300a4001800b29e625748e381e3000a074406c8bf3248e081a06cc029015e002a05bc28503c6074400240a381460a7c04d8081000a13bc014800b00c6549419880b102120c1405e81650d6d028e04d80290016028c45984ba8147028c04d829f010200a40058927073a30ec07b894a8147026c14f84ef010200a4005848711ba0abc0e886d3014612ec30d81ef0eca183c1ce40a38052002c459809b8136114c06f829f09de16a4014800b00c6219405186b712be02f406388b502a202dc039839d06720e8c11880e7044d02de014860f001502b603189d5171d026e0408433013600a40058313063203640a880a312ba471c05b8865015a1be40ec409b8b520204014800b00c6000c04d855b104e04c443280d901461c644b2895910821be437f80ad0da604cc198409b81360204014800b00c603640b490ff00e6028c4b1896510ea21040c481330052002c031845301be41ac4bf81a502a234a492e904e831300a400583ff0da610fc10f8005106e142c0a841698052000c41341338b5200a40058481146e01ca06cc29f03d20d9a04dc3c30b52020404d8453022a10cc24091b50145026e1f880d9078616a4014800b00c6000c0f484ef053e026c1ce819d01be06e419c80a312c604cc43a815103ba02f40738d29035103de8e180a281bf05a427740d981be00a412e83c30006209c06c80290016018c835819f1f3503662d480810052002c0318453022a10cc240911d222e232c8e187371225020601480030016028406c8005010250740a44081810200a4001800b014207a41ae839703720364002845d052e018c41383e301ee11fc473813081ef48144b288410052000c00580a10d46120419e80f70bd102060148003001602840f4835d01b2001414b806301021a8c413833d03a217a409840d98052000c370800a808b53cc14f402ba32e018c022402990f6079c01580290312079c01480c101b207c41b393310bc216220f8c43500550626410835c805300a40f08004805f02f421b83391e8a1e3463c911112ba08c411991c705fa157c4778578805300bc015887b01b200a440d83f90d1211bc06980c101aa003480f402b81b200aa051ceff09d500a601480d903e100a6051941d096603642228029299a028e19680a303ce0622115c26704de011c603418986ba06242c441f1904a08aa051c82101b207c41ed4029a4724fec48780a302364c6c014817d003108a61908244826303540984223a212059c7cd421d9a36059c8ab4213824e01340ad8fa8840b55bc04840a7a0f616bc8c04045808a044a015c00b127200ac0534201818e2b3c0f18a2e814f029c00541fb862217cc25341eb83c60aba0ecc7e70c26214a01ed131007a44aa0eac5d30975073e88685ad20d1072623f80e88057002c1bd802a837b3bfc38c9212837310b421c841c836f14740249291232d06be0d981b11f1906a6316930704bd065e0ef80048327018c089417f8712197c68e4171a2be45f432e8fe0806300c461b948681134434049910681070224041853e82df07845ea41578d760f020a3c1471f5608f489f414782ce024c7dc4131801a449a08ed3c725a9045e143836c8217059c7aa41058c8a1db2080cf890cba4382075d2ef132d030e81a81db20fd01de2b68063015e044a031c10100c6042c199807701d6030c67c40eb80c60ccc0858309065e31344d78329190901de085806300ee0ccc08b807703d2041407586272a1a042c031833319da018c199810b19f21c641978c4d01b2072c08e843d0c0d045e0f482b882171e9408240cb80d64c940d3406380ee07a41948063021601dc199832f0612032a085d4f50209032e0ef812b17aa26bc6024063865201dc08b81e90b4e018c08e80ca80c70414313832f0ada02bca68922700ee0ccc085818d0c76018c0cd40cb820a1634194807703d20ccc2d380770c7603540d980ca823b041437c80af09a1)))) (q (q (ReplayFast.packedGroup 6 0xa141bc84a6805f00a400184e7052e121401083790abd008e00f80290016018c1fd800704e208540c38211004604c4002401f800a007c01780230052002c0218013073a121c01e80470052002c031800707f609bc12189f7017a0324692820d098e21ba023c0290162002a01ec01f090e05cc1ce833908c600a40058063000e0fec137823104e20cc401e88ee8087001400f802f0046078c00f80290016018c00382110c3e0fec243833111de252c4aa886d107e349405e89f7011a3984403402f800a078c277401f8052002c031800707f609bc118867b013a5454aa8842b005e187c00f834d2a5e139200fc0290016018c00383fb04de08c433d9515005e027400f84a72a4a11e200fc0290016018c00383fb04de08c433d9515005e5544207846f013a09c400f8285072616a40b988ef067200f64a5886d116234941d380bd0f0e27dc02181c4805f00a400184e7052e12141cb83391391007e014800b00c6000c63c895d12c6471c43a88ef0272106c0178d24801b003400a809b07f200a40058063013a001c2a088f3003e00f4138808b262611f201ec02900160fe400380630a820c1413880470165007e00380290016018c4c9400d800a04841b5801f001a162200fc029000654941ae400d8052000c1ae861f087e048426e8029001602c400a809b00c608241fb8674800f00a4001800b003e001c12b800d00b200f4032835d06d60f6409095190872001430f95250e32162427d86a480cb00f402fc029001654640cb403d801a026c003805900e6007c12e86e7002a28d42dd8185007a41b202cc0590052002c307805e80b3007c12b825d0052002c03184970f7603aa01ec23d1ed10036014800b00c60034428800d003e090400380290016018c0328059007a054c27b4065801a0d0400f825704ba1eec8dc80a2807b003400f8257000e00a4005806310ca112c37381290445003600f8241001a019427b800700d200f44324069803e097400380290016018c0018827035e0562032d1b3001a017e0038864801b0034014800b138a065a006c0d90f6a00a400589c508da007c120825d000e000c1ae81210ade278c02f899b0435001e034801f048201a41f393c5003e03a43738a35007e1b9403286d50052002c03191e1046a16741d892f5000e044c3b980d70a36021c073800d249646cc11f81450131039e294949526461f1c2ef929125ba51f2006c0290016018c1f3859d02261dcc2ad82350ed204cc37c800d09ee039c0789100801b00a40058063138a19ec002800d020104ce014800b010618c4314813300b60582074c06907ce00a4005806306760422034c01f0052002c11a8305023601a410c801f0052002c07486c502921b943dd830500d208d408d818b0f6a497c90f840d0eb6017426a8005081e0594031867b021202f417c947d0df2054493e894b10da16a40ee41518052000c35b8296829300a40058f6701d104e61a68173094d03a600f80e90486052409c818b023608d209cc01f04ba06fa074c01f04ba1b142ac925e81b300a45d2800a814700a40018037104d0226014800b00c6000c2b940238052000c2ee401f8112007a010c02900060bec187855e803f007c01087c1004613dc01e83fb10c900f6014800b00c63e6c0578113021251842b5823d221d008e01080290016000c01180a107f6028a011c0210f82007c1e180230df200f4002927d1296470c06c82af2aa60a7c349802900162194293818727fa250c13540d98c3e175418981ea807b1a4c13180d8804700a4005826303e9007e01080290016008c13181f50042098c01180290016018c001803d05f602240508319003e1f04891829d0bba02bc7fe408987ee008201ec021007a0fec1fb858903d20cc201ec021004600a400580630dfe00f48918fdf06320fec1fb81b108a500f63e0802080471a4c014800b00c6098c0118477007a27b411d80b10bae1f043df929c807b00a400580630006178c248823a80471a4c014800b00c6000c01187930e1e1bc4560803c8047008c1fb809a804721f490d402180460224014800b00c6099c01086930dbe03a415f82ad057a088408489b70e0a1c2c49990f908ee026a074c0290016018c0018e7d1d961244378823b007b03e404d4023811200a4005806304ce008400180230dce00f415f8572807b1c9c0148003104e002c0318113021251842948171007a0724157871b053d008e04480290016008ca73814480470224014800b00c6099c01084f711a61b9c00a83b30046044c294877301d2301c307828d02722192011c0290016018c2978535004504c644285c103d50226014800b00c6099c0108003092e022473e8ecb0de22b0440d80290016000ca8c800500c6234c73e86f90daa1b9c00681010ab6044c29a859d004617c415b8198820300a4001874506ee24b47568296811300a4005806304ce008437c86d5218219d415f94e7258a499c22b86e70226042429487270ab65184006802900061a44005806301121d14068892d125e04048e19205052e0e4c14584e5059e1c2206cc0290006002c1e8828103990086014800b00c6099c014800b00c6008411680210052002c03180b10212044c1d48131285e08248d9869904421b7c06c89cd136e10340a88581073e4a740b182e923b6261c40641518136249443240d9828a) (q (ReplayFast.packedGroup 6 0xe2011c0e91f5e3f4434b8d4f011e4eec444800f264603fc28e802281d3023c68d8faf1a9e00ac1628fc902063f6ca4a8f63007a147408e937900fa3e1c07485a7010e18442db88291edd040e1628fc91a9e023c081807d023b00f428e811c82070b147e4802b1a9e023c01e851d26f23e1c07485a7010e18442db81531edd03a60bc83550b5e3dba06fc0df230e346c7e640df858a049c7ea402b80ee018c015811081a303447e2804d1f9d0346093823d22d500ae06f8077032600f406880cf005603a403280630f821eec14892a9002e0a4c34d804d0205037e03b806502621f0403b806502b6005c0a380df03260adc081415b826201dc03180df0f820a420a3c13102c601dc0ad8127028e51ec7a8413180ee04c401e80d082c702f406f41538e9e055a06fc07701bd034603b806300b6021c1dd4041843a0102049c1530126034201bc037220a059c7ca416182c22b3c0f18afa82c30c740b741478426051a0aec2b5098905668cb80490381054e06881671f7d0546a4a81c082931c640a2c14507d502ce04380b30b7204ba06cc01f00bd026604680990aee147406c414583da0784602413ba366000c1e28ae682730094a0e91b315ca000c5854135803e04ca07bc7b10f7603da099c03d013504c609982c5026104ce099804d02b64502099d14d0126458a098c781290244fa097c03d038e47e2096c57724a504a68198d1b1ea5048e35b83ea821f00f404f41098f820192001c2050005041608280028203523c00140c5818a000a07fc3d3000503f61cd800281f319bc00140f785e2000a078c259000503be107800281d71dac00140e98ce6000a073c72d00050366203800281af1de400140cd89ae000a064c3ad0005031e246800281770df400140b785aa000a058c3cf000502be3678002815b04b400140ab826a000a051d4670005028662b8002813f4d34001409d86d2000a04dd05f00050266a948002812f4a8c001408da69e000a045d349000502269878002810f18d400140838c42000a040c637000501de2b6800280e715a40014069903e000a032c64f0005017e325800280b7192400140598c8e000a023c643000501163128002807b188c00140379a3652047c7402f81fe0442014c0290e761d0c0938fd28053015401490e5230a0aac7e340298e72346c7e54023800618d437587b500c1005e01086e700061e94001856d00c6044405e8029002e0eec01b803d004600bc8b1864f29ea1ed408a91690b5e1ada021c719024100de001856d00c60eec01b403d85820a9c39f8739000600a400b856d0c46018c011802f22ca459c8b594d102420794377865501aa485c90c92630bc645a4166809701621e343c490db021e08e405e85150a8500de0018029002e15b4031910b005f1e84011402980ee000a00bc0170043000c2b6806302260444067945f0406019c31a853527d60c7a00bc021000615b403180ab015e02c404f81110ce617e4327945f29ea180c3028635022a1fe407787190a1219f425b85350046005c4db80290d8a0bd417c82f70dee01741a5802f024606141da87bb084500be001815d05964ffc2114017800618d403c819125ba005c0e74029800602bca2f8635004615b4031811101de1fe433e94f5022a1c6403c8673017a02c4055808d136e00a45ac8b6b1732187405694f30d6e10ec5c6895d02ca28149b7402980063bfc4b1887508be1c64031856d022202f40f180ad03ba04ac5ab81650d460d1c3c7402380f21992010c0030ada064a00fc82500050056a8680028027000c30185fb0c9618342138609080d003648e81b503423dca005c50d0af5001e0d98005836252c2001c01f000e06344328021000a004c00680290006002c00a84d50141005600a84d500250056003818d044e103c014800b0b2e183c009808b0da6003401180630006312407e80b7025e12ec00a80f90c36278414f4023801a00a4001800b000a54642e181ca800b00140ef80068027004c0068007003e0abc0448015090e05ac066401f80be001a009c00d000e0634014800b0662546410d400d83d2001e014800b00c6000c009800708a6007c0068589063204843fb88aa801b0084006401f801a007c010c0291386002a00fc0290006001c1ae801308a6162418c86ff02421fdc014800b00c6000c41392172442448a003c00d0052002c2cb813b015e46cc31881d3283a22cc014800b00c602ec00383fb021209c413789b728263b1ca4f80828027003401495190015003600380290016018c001800d003e0f9c01080a3006e109400985fd0ae5004e0408005000e00a40058023002601144ae91c71d31008e014800b000e018c108402187ce001400380290016018c00181a3141e19ec04e8021052e0a2c14285c1042a09c2010c029001602740d1800300460bec01089af0abd008e30f80290016018ca06842b00b6027433d81a3004615e437f82d88047001c014800b0006276c38d9553094e25744b091c7107a081c2e580c70ce1007e00680050052000c005835d0242187c432846d03460f842b789db0cea1622006c00d003e048403c87f70135007e00280070052002c03183fb04de09c41188215003e008c33d809d005e00f407b8043061e0a1446e84a6808715e4a92828a807b00bc01e82b10af2145c14589c9080a356201ec5c1069a) (ReplayFast.packedGroup 6 0x49141d592d5005e1be429a87f900aa2afc0149500805f1fe44b780df0b5e346c83e402d800a005c101802d0d3a003c9ab8669005e01a400f83d102b900be007801704064b541aa87c3292a1fe40ca402d800a003c01e802182aa05e2007c10f07ee0fec007801d800a057200dc005117a008c090802b0d4607e2007c00507f60fc409987b70f7a00fc00e8069007a0fdc1e191b30042006c007806b02be46aca0c88bd0a5e10ac090806d0046558c015cb9f0dfe2daa010c133007e021c1fd809923660fc43db87bd003a01a41f2926d0bc600842e3857f016a378a010c087038600f42db81050a3e4d7c8f1401d807a021c2bb80d712fa04bc14c8420802f0fec3e080170f8204ca00bc3e5030a0002002c02b01f20014016807726f50016044807700c6008400b80650f8206bc00e819b000a1cec0d540058112005c00e8004805b01dc031802e803b01dc0318111056e044a000c00101a200740169189024e3f5a016cd1b058a3f3a00ed3bb010e00f402c40018002007401680331a3608f48b8402d805a010401f811c805b357468d8f1c803b007400080410056017401c85af0062021c2e49377015614a4295803b005a476c00793791efa01243538fd68093346c863900721d61a2c14e8412805b00e42d7802c80733f9468d919c805b4de40168d1b21d6054c8cd402d9fc602347c5401d8002010401f805d031e52540cf80331aba04743e14001805600b4260880f0002063ca4a8049232e04040aa8094800300b4260880f005600fc02e823d0b5a357401880870b9204043dc87b1232e4e5c7f181b71eca000400e81ac8063014c366402d8056017401680311f8a203c0cf80490096415c85b805100a61b3401c80a680a7009c03c40399f8a067c01c405180ba172401cc7b1003a45fa018c02d001e49d2016c039232e00f4294852b005601740308fc5200204040168179014e1ec4028917f01da0174029819f00e200c4422884b216e1cac45d826104ae01d48718395046e0c4ca084061807a465c294851d0a561b542ad802b007e5184a4693bb01de021c030857701fe1e7c02887a31aba36f471c8e6d1b2625241ca802d0e222c946a68136807300e4407405d9c2a384c041908300e6028484380a320f61b0c93a93bb001e3dcc043805d1c8e059c8cb90768147020c8418073047a3dca050c083210601cc68d8f728133070c29581d726da112c0a1811e806f00ac01b409780561b340058099015614ac294815500561b340ba802b012d026601586cd001614a4295815502ea057401586cd0016246450180978f4245e43d090b720020a7455b81ed16d5025636680ad0011024e0aa86cc811f00f406c408d8b5e054a044c3fb011d0216059814f010e0262037c47f0379013e01e805a804f0fe400f804f004e04d4042404f87f202a2013c097009e02ec01383df08da0284206825b0771013e05d8027018e007c1fc80970f8e07040df80fd292a0cb419383f9037e070408d8135011a006406a818b00de024c9f780dd04f1009e04b8027009e0f7c0e081bf003e03f4407404f804e04d404480770032007c1fc87b1014607040df811b016e34b40c54027826a022403b80190a561a5c283801f07f21ec41308327004e05640e081bf0a52034c04080b1012a04fc05f818b009e03741fc818d04f21e848bd912f1f7e00c485a40bf803e0464514935a817702ec282808881771b0c09a9417299902de00f82de8167021c09684bd0131024e00f80af2776024a054c1c101fa06fa04cc0b30279023e0318a4500550236015807700c6042452240858f961f3496a81510015015602a8971025216bc06d8f6c8107156c032404382920064021407d81824cbc5b5404d83fa010a01bc33507ae00da011c04d047a0134011803b024e4592026c02300763ef40268fc88077008c05f803b0046021201dc023011a00ec3da823d22f100ee0468023011e08f4772803b00fa525413181b7008e1f1a03ec08d047a008c01d807d0132020c03b80bb02f2095c86f815501521f043df80b6815341540258077225a24ac45f9175069e1eecabf81c102e900ee046823d004601f404c808300ee02ec0bc8155216600ec11e8ee5011e06dc02391788077161482a80a9007645d2054d0550a5601dc3df877d225a0d6c9b681c1157601e497d4099847a527c8cb90b3009202648ba87bb22f1026682a80f50075023601180bf011a1f047ef408d9f4606cc046812101321c647ec408d8046021405f851d007a353c7de8077011e056407f808c81333e8c0d98023017e02142958d4f011e00f400a80d5015202640e081b7008e3f7a04cc023017e02146a78fbd00ee023c3d08179010e026407b81b715863f6c2c78f628153128c17980f2811b1e840bc4023811a008c25580a881d346cc0038ab715922afc6078114811b1b0c011948b071a042c0b381db1edd00e609993ba804f00f402f402381d200e40118103011a4de4874803d011e00ac09391830a3a047403e802706aa05e42d79084804f1aec04785a7010e18442db90850742009c44893511216469c346905b292a4652046c10301d200e404793bb1112003c8cb80ff0a3a0232081c0e922a61b0ca4590752776169c9bc90d7007a00e4047805d278e01f40ab874f22b21eec8ae405d810e0edc28c86e500b900e67878ec90d2e))) (q (q (ReplayFast.packedGroup 6 0x62008c007000a002423d806d156e033400b809d0551000e0028009003600740098003003e00440118ac315763bfc4ae91c701ce30ec5644023800a002423d80b9012207cc09c8a0f15e62bb4092813b062e2b9a008c01f001200440038009019a16940f1800515a204ac56983c50d45007e002800908f646cc08b8eff12ba471c0f18ad1187603ac0c04011800a11ec0ae40038026007400d80050006002423d80fb2366045c77f895d238e001407291b30012078c01a83f315be07040df861b1012381c0a6817d0df21d7448692f70021000e0038005001200f402d855b00062adc0f1941d0255000e002801f0006303c01a8ac8803f0014607803503010076002800908f6007c57a8145000a0024001801c803f0014004847b23660faa00dc007019a006a00ec1e90229006e00481e3000a07dc009801b003217cc56c401b800a17cc561401383d20022006c7a11dfe1c644b0883d0aad0026003803d00be001c002800b001a07dc03480cd007e00040048155157d002600280090016007c59887190396003400c81bf15aa05940bd817729e6187c21f86b712ba1a9405e8013238e1bfc85f8ae90eba085c48689c112d9003601e801b000a0024005801f001a2cc401187190ab6169407381cb29e62584451801d23662ba43d1843d0dfe29648e0895915f602f41848e708047001c027401f819200260058008803701cc04f4009800a00245988015807a0052004c007000a1fdc00d91b3003e009c0668b190292552c4ae895f12c2471c41d883d01d600040df8165024602f413f802300121e340104023800e00140df80cd004e00fc042817d038223944b640218ff21e842b085b2803f46cc002800b02b9006e0038005007a002c066805b00be2ba42ad806929e61c640b6895d12c210f437f91c7107a24c43a287e70bda1e042a8401781c60482008c21f02fd003e0138024801b0014235845d1661002e0478007800e007c0438053001602bc0aa400b800a021c00386b300a5001e0028087000e006436680810022002c0a4800e8017001400380a50016021c00c86cd0102080409181e3001900460028087000e00640408144801700140438007003202040a28005010e001c00c86cd01020524005800f818207b40f08b8f17e203044e786b680170014043800700321b3404080a503c6002c091800d82ca4784226400b800a001c0ed80bd010e00640528eff12ba471c0f186cd010217fc005812b001a2b44506840108e6090460591d5001e2b64397801105060c1c90b822f041603c43fc8c0f0301003e00280a5010e001c00c86cd1876060403480af0be500360029023006a045c0c086ff1011002e002832104fa0c8c56988b715a2408c01a821f236e045c4158180800f002c003800d000201cc0868000801b001c0058017001e021c0658087001a1f343e48047021a4b52006c8bd0b32080c023800c800f002c00b800f010e17d42ff86c32776140c926859b00d61efc003400b800a002c0ae8017001e021ca0d814103060fc4003400b800a0574005800f0036069c00087bd015d006e0058017010e057c926866b0cc21e140348a5b244a14bc032400b802e021c010815f264a4934927926f0dba1f0c0238005001e021c366801b0015008600788bd002e021c0c284d90ede0d5200bc01700e6001400780870d9a019401087b70036015c1f281848043003c0d9801b03623e8200dc00503d2158c0524017800a003c0438092801f001404386cd01020454007815d01f602bc032955d0f4200043fc80170086025c01191310daa01ba00bc001010e01fc9dd87ca801f00840238429000a003c010804700d2021c36680570ff2006c37380c4801f00140108081022a01a4043804301f6008c77f89651082117c036815d001e011c447818506de00a490b9221132200b400b80e1081a4d14a0c8481263616640678dad0daa1fe4037402d808e10a2014c04708520b92010c00500d20204043804301f6008c0078021030a0dbc26c807b05c9008e00280a500fa2e7a010c00501f601b40348081022a021c3668eff12c220f4011802900422762014c00509820204043804302ba011c0348601017a20bc0338557016a4a9400d4023808e020408a8087248a038c96a93bb0df200ba010c0050102021c021804700d2008437380c50036030a010c0050102045422f80fb00da3bfc4b28841086612041e1815d008e01a430082511b42006c0f680e8803700140408115010e010c07d8563156e2afc6e18ac31592186c4dd400f800a020408a80d301aa1c6420488d7001e407a00bc087030a005c239943e802f00140b28081022a1c6420483d4802700141de400b82d606c47b64001802e000406780050026007c0138001002e002c01e85290136008403c401387f6001400080170016004c0ae8099010e011c04b400f800a37640ae4001802e003c1fd83f70036000400280ef06aa491401b804d033603ea000c00f07ee0fec0148355000a00fc00080470132057200dc3fb00460fc41fb800f00520eac1e1803f0a520d549ab924524de0004114804700d20264083801a8047003c1fb83e507e20fec00b83c307564d5c92283010cc219a41148309000a1b3402080690e1e008c0aa812100564d1435188d116d100a61fd8005002e080c0078a35005a048403c803106aa) (ReplayFast.packedGroup 2 0x114034805e800700540028011001211ec0ae80070006022c0028011003a000c004847b01e23bfc4b08931107a257c41d895d238e1c6401f87f9000206040df8165010a07dc3d0800d0042154405e87870f1a17b4703875d0f921b540de91af0612058473884008023000c00980172366004200bc0050296)) (q (ReplayFast.packedGroup 1 0x3c0008015028900060038009019a00040df81650e320f5406080028013000c0f380050012002c09080fb000a000c036838b000607b40154009800e) (ReplayFast.packedGroup 0 0xc002800b0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43091 : (runProg 6 (evenMask 217) (s43091,get4 s43091 0) p43091).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3967 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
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
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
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
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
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
  have Z6515 := (m.poolC false [27, 53] [60] 0 0 (by decide))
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
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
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
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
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
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h39 h44 h56 h64 h68 h79 h80 h84 h102 h103 h108 h120 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s43091 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3242,(R Z7008 u64 64),(R u1 Z3 1)⟩,⟨(R u16 Z796 16),Z4342,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1473 29),Z5143,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2319 109),Z6272,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R Z218 u13 13),Z3489,Z7375,(R Z218 u13 13)⟩,⟨(R u93 Z1077 93),Z4582,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1628 u64 64),Z5531,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2524 49),Z6470,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z382,Z3729,Z7643,Z382⟩,⟨Z1197,Z4820,Z1197,Z1197⟩,⟨Z1845,Z5768,Z1845,Z1845⟩,⟨(R u102 Z2768 102),Z6616,(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R Z559 u79 79),Z4007,(R Z7796 u64 64),(R Z559 u79 79)⟩,⟨Z1353,Z4978,Z1353,Z1353⟩,⟨(R u109 Z2128 109),Z6080,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2990,(R (R Z6805 u64 64) u68 68),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u124 Z3303 124),(R Z7117 u64 64),(R u65 Z28 65)⟩,⟨(R u84 Z921 84),Z4404,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1495 93),Z5192,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2356 109),Z6359,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z281,Z3538,Z7509,Z281⟩,⟨Z1117,Z4686,Z1117,Z1117⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5586,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2556 113),Z6502,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3797,Z7680,(R u65 Z447 65)⟩,⟨(R u84 Z1228 84),Z4844,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u102 Z1956 102),(R Z5958 u68 68),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2828,Z6674,Z2828,Z2828⟩⟩,⟨⟨(R u44 Z575 44),Z4070,Z7844,(R u44 Z575 44)⟩,⟨Z1380,Z5011,Z1380,Z1380⟩,⟨(R Z2186 u108 108),Z6122,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3034 124),(R Z6831 u68 68),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3339,(R Z7166 u64 64),(R u65 Z66 65)⟩,⟨(R u84 Z967 84),Z4462,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u93 Z1527 93),Z5444,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u44 (R u16 Z2453 16) 44),Z6396,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z3591,Z7544,(R u39 (R u15 Z309 15) 39)⟩,⟨Z1142,Z4741,Z1142,Z1142⟩,⟨Z1765,Z5652,Z1765,Z1765⟩,⟨(R u113 Z2603 113),Z6540,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z491,Z3856,Z7735,Z491⟩,⟨(R u93 Z1281 93),Z4887,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u102 Z1976 102),(R Z5994 u68 68),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u56 Z2856 56),(R Z6712 u64 64),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),Z4118,(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨Z1412,Z5090,Z1412,Z1412⟩,⟨Z2235,Z6178,Z2235,Z2235⟩,⟨(R u124 Z3096 124),(R Z6853 u68 68),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3417,Z7308,(R u1 Z104 1)⟩,⟨(R u84 Z1028 84),Z4530,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u29 Z1564 29),Z5494,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2506 113),Z6434,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z357,Z3644,Z7601,Z357⟩,⟨Z1171,Z4767,Z1171,Z1171⟩,⟨Z1822,Z5707,Z1822,Z1822⟩,⟨(R u84 Z2664 84),Z6580,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z510,Z3884,(R Z7767 u64 64),Z510⟩,⟨Z1327,Z4916,Z1327,Z1327⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6030,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨Z2953,(R Z6756 u68 68),Z2953,Z2953⟩⟩,⟨⟨(R u16 (R u15 Z779 15) 16),Z4163,(R u16 (R u15 Z779 15) 16),(R u16 (R u15 Z779 15) 16)⟩,⟨(R u124 Z1446 124),Z5114,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u44 Z2260 44),Z6220,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R Z3179 u64 64),(R (R Z6880 u64 64) u68 68),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3258,Z7029,(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4352,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5151,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2323 109),Z6280,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3496,Z7388,(R u65 Z233 65)⟩,⟨Z1095,Z4588,Z1095,Z1095⟩,⟨Z1645,Z5540,Z1645,Z1645⟩,⟨(R u49 Z2528 49),Z6478,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z400 u68 68) u80 80),Z3735,(R Z7651 u64 64),(R (R Z400 u68 68) u80 80)⟩,⟨Z1201,Z4826,Z1201,Z1201⟩,⟨(R (R Z1866 u68 68) u108 108),Z5778,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z2778,(R Z6626 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R Z563 u79 79),Z4025,(R Z7807 u64 64),(R Z563 u79 79)⟩,⟨Z1357,Z4986,Z1357,Z1357⟩,⟨(R u44 Z2147 44),Z6088,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3011,(R Z6814 u68 68),Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3317,Z7129,(R u65 Z34 65)⟩,⟨(R u84 Z925 84),Z4419,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1499 93),Z5421,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6366,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩⟩,⟨⟨Z285,Z3547,(R Z7521 u64 64),Z285⟩,⟨Z1125,Z4703,Z1125,Z1125⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5597,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2575,Z6515,Z2575,Z2575⟩⟩,⟨⟨Z465,Z3806,Z7688,Z465⟩,⟨(R u84 Z1233 84),Z4852,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R u102 Z1962 102),(R Z5966 u68 68),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6682,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z579,Z4080,(R Z7848 u64 64),Z579⟩,⟨Z1394,Z5019,Z1394,Z1394⟩,⟨(R u44 Z2191 44),Z6132,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3042,(R Z6839 u68 68),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3353,(R Z7187 u64 64),(R u65 Z70 65)⟩,⟨(R u84 Z971 84),Z4476,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u93 Z1531 93),Z5454,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6404,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z329,Z3613,Z7557,Z329⟩,⟨Z1146,Z4749,Z1146,Z1146⟩,⟨Z1789,Z5661,Z1789,Z1789⟩,⟨(R u113 Z2613 113),Z6552,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z497,Z3868,Z7739,Z497⟩,⟨(R u93 Z1293 93),Z4893,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1987 39),(R Z6006 u68 68),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z6726 u68 68),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z671,Z4134,Z671,Z671⟩,⟨Z1419,Z5096,Z1419,Z1419⟩,⟨(R Z2239 u108 108),Z6188,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z6858 u68 68),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3452,Z7339,(R u65 Z128 65)⟩,⟨(R u84 Z1037 84),Z4535,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u29 Z1568 29),Z5508,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2511 113),Z6442,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u16 Z361 16),Z3680,Z7618,(R u16 Z361 16)⟩,⟨Z1175,Z4802,Z1175,Z1175⟩,⟨(R u44 Z1827 44),Z5715,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2681,Z6588,Z2681,Z2681⟩⟩,⟨⟨(R u15 Z518 15),Z3974,Z7774,(R u15 Z518 15)⟩,⟨Z1333,Z4954,Z1333,Z1333⟩,⟨(R u102 Z2067 102),Z6046,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u124 Z2973 124),(R Z6768 u68 68),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u16 (R u15 Z783 15) 16),Z4170,(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u84 Z1450 84),Z5121,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R (R u44 Z2268 44) u60 60),Z6242,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3183,Z6893,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3263,Z7083,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4370,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1487 93),Z5173,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2328 109),Z6288,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z261,Z3503,Z7493,Z261⟩,⟨Z1105,Z4655,Z1105,Z1105⟩,⟨Z1654,Z5550,Z1654,Z1654⟩,⟨(R u49 Z2532 49),Z6486,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z404 u68 68) u80 80),Z3763,Z7661,(R (R Z404 u68 68) u80 80)⟩,⟨Z1209,Z4832,Z1209,Z1209⟩,⟨(R (R Z1870 u68 68) u108 108),Z5846,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨Z2787,Z6658,Z2787,Z2787⟩⟩,⟨⟨Z567,Z4042,(R Z7816 u64 64),Z567⟩,⟨Z1362,Z4997,Z1362,Z1362⟩,⟨Z2156,Z6096,Z2156,Z2156⟩,⟨(R Z3023 u60 60),(R Z6820 u68 68),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3321,(R Z7144 u64 64),(R u1 Z38 1)⟩,⟨Z936,Z4427,Z936,Z936⟩,⟨(R u29 Z1503 29),Z5430,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6378,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩⟩,⟨⟨(R u102 Z289 102),Z3572,Z7531,(R u102 Z289 102)⟩,⟨Z1132,Z4730,Z1132,Z1132⟩,⟨Z1736,Z5606,Z1736,Z1736⟩,⟨(R u49 Z2579 49),Z6524,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z476,Z3829,(R Z7704 u64 64),Z476⟩,⟨Z1241,Z4858,Z1241,Z1241⟩,⟨(R u102 Z1967 102),(R Z5978 u68 68),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u56 Z2841 56),Z6692,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z4095,(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨Z1403,Z5042,Z1403,Z1403⟩,⟨Z2209,Z6148,Z2209,Z2209⟩,⟨(R u124 Z3080 124),(R Z6844 u68 68),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3366,Z7240,(R u1 Z89 1)⟩,⟨Z988,Z4496,Z988,Z988⟩,⟨(R u93 Z1535 93),Z5462,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6414,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R Z349 u103 103),Z3619,Z7564,(R Z349 u103 103)⟩,⟨Z1154,Z4755,Z1154,Z1154⟩,⟨(R Z1812 u103 103),Z5667,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2617 113),Z6560,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z501,Z3876,(R Z7747 u64 64),Z501⟩,⟨Z1309,Z4906,Z1309,Z1309⟩,⟨(R (R u39 Z1998 39) u47 47),(R Z6014 u68 68),(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u49 Z2902 49),(R Z6738 u68 68),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z718 u80 80),Z4145,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1438 u20 20) u60 60),Z5102,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u44 Z2244 44),Z6196,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6869 u68 68),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3463,Z7349,(R Z162 u20 20)⟩,⟨(R u84 (R Z1041 u68 68) 84),Z4550,(R u84 (R Z1041 u68 68) 84),(R u84 (R Z1041 u68 68) 84)⟩,⟨(R u93 Z1583 93),Z5516,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2515 113),Z6450,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z366,Z3688,(R Z7626 u64 64),Z366⟩,⟨Z1182,Z4808,Z1182,Z1182⟩,⟨Z1831,Z5736,Z1831,Z1831⟩,⟨(R u113 Z2714 113),Z6596,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z528,Z3990,(R Z7786 u64 64),Z528⟩,⟨Z1343,Z4961,Z1343,Z1343⟩,⟨(R (R Z2081 u103 103) u120 120),Z6056,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z2982,(R Z6775 u68 68),Z2982,Z2982⟩⟩,⟨⟨(R u16 (R u15 Z787 15) 16),Z4183,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5127,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u45 Z2309 45),Z6248,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3207,Z6947,Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 Z3296 124),(R Z7106 u64 64),(R u65 Z24 65)⟩,⟨(R Z904 u20 20),Z4382,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1491 93),Z5181,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2333 45),Z6352,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z272 u38 38),Z3528,Z7504,(R Z272 u38 38)⟩,⟨Z1111,Z4671,Z1111,Z1111⟩,⟨(R Z1658 u80 80),Z5575,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2552 113),Z6494,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z429 u13 13),Z3773,Z7673,(R Z429 u13 13)⟩,⟨(R u56 Z1216 56),Z4838,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u109 (R u102 Z1905 102) 109),Z5868,(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R u56 (R u39 Z2795 39) 56),Z6666,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u16 Z571 16),Z4050,(R Z7839 u64 64),(R u16 Z571 16)⟩,⟨Z1370,Z5005,Z1370,Z1370⟩,⟨Z2182,Z6106,Z2182,Z2182⟩,⟨(R u124 Z3030 124),(R Z6825 u68 68),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3331,(R Z7151 u64 64),(R u1 Z42 1)⟩,⟨(R Z958 u20 20),Z4447,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u29 Z1507 29),Z5438,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2420 109),Z6386,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u102 Z293 102),Z3582,Z7540,(R u102 Z293 102)⟩,⟨Z1137,Z4737,Z1137,Z1137⟩,⟨(R u102 Z1751 102),Z5616,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2589 49),(R Z6532 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z485,Z3850,(R Z7726 u64 64),Z485⟩,⟨(R u29 Z1255 29),Z4866,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u102 Z1972 102),(R Z5986 u68 68),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u56 Z2847 56),(R Z6700 u64 64),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),Z4102,(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨Z1408,Z5050,Z1408,Z1408⟩,⟨Z2231,Z6162,Z2231,Z2231⟩,⟨(R u124 Z3087 124),(R Z6848 u68 68),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3376,(R Z7271 u64 64),(R u1 Z99 1)⟩,⟨(R u84 Z1020 84),Z4515,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u29 Z1554 29),Z5468,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2494 49),Z6426,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z353,Z3635,(R Z7596 u64 64),Z353⟩,⟨Z1165,Z4761,Z1165,Z1165⟩,⟨(R Z1817 u103 103),Z5693,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u56 Z2640 56),(R Z6568 u64 64),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨Z506,Z3880,Z7760,Z506⟩,⟨Z1317,Z4910,Z1317,Z1317⟩,⟨(R (R u39 Z2003 39) u47 47),(R Z6022 u68 68),(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R u113 Z2933 113),(R Z6745 u68 68),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z722,Z4150,Z722,Z722⟩,⟨Z1442,Z5108,Z1442,Z1442⟩,⟨(R u44 Z2251 44),Z6210,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6874 u68 68),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3469,Z7362,(R Z166 u20 20)⟩,⟨(R u29 Z1056 29),Z4567,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1604 u79 79),Z5522,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2519 113),Z6458,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3719,Z7635,(R u16 Z370 16)⟩,⟨Z1193,Z4814,Z1193,Z1193⟩,⟨(R u44 Z1835 44),Z5742,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2734,Z6608,Z2734,Z2734⟩⟩,⟨⟨Z542,Z3998,(R Z7790 u64 64),Z542⟩,⟨Z1349,Z4969,Z1349,Z1349⟩,⟨(R u109 Z2115 109),Z6066,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2986 124),(R Z6796 u68 68),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u16 Z791 16),Z4316,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u124 Z1458 124),Z5137,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2315 109),Z6258,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3232 u47 47) u64 64),Z6974,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3245,Z7010,(R u1 Z5 1)⟩,⟨(R u16 Z797 16),Z4346,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u29 Z1474 29),Z5146,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2320 109),Z6274,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3491,(R Z7376 u64 64),(R u65 Z221 65)⟩,⟨(R u93 Z1082 93),Z4583,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1637,Z5535,Z1637,Z1637⟩,⟨(R u49 Z2525 49),Z6472,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z383,Z3730,Z7644,Z383⟩,⟨Z1198,Z4821,Z1198,Z1198⟩,⟨Z1847,Z5769,Z1847,Z1847⟩,⟨Z2769,Z6618,Z2769,Z2769⟩⟩,⟨⟨(R Z560 u79 79),Z4011,Z7803,(R Z560 u79 79)⟩,⟨Z1354,Z4980,Z1354,Z1354⟩,⟨Z2133,Z6082,Z2133,Z2133⟩,⟨Z2992,(R Z6808 u68 68),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3306,Z7120,(R u65 Z29 65)⟩,⟨(R u84 Z922 84),Z4414,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1496 93),Z5418,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6360,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩⟩,⟨⟨(R u102 Z282 102),Z3540,Z7510,(R u102 Z282 102)⟩,⟨Z1118,Z4687,Z1118,Z1118⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5588,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2557 113),Z6510,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z455,Z3799,(R Z7681 u64 64),Z455⟩,⟨Z1229,Z4847,Z1229,Z1229⟩,⟨(R u102 Z1957 102),(R Z5960 u68 68),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2831,Z6676,Z2831,Z2831⟩⟩,⟨⟨(R u16 Z576 16),Z4074,(R Z7845 u64 64),(R u16 Z576 16)⟩,⟨Z1381,Z5014,Z1381,Z1381⟩,⟨Z2187,Z6123,Z2187,Z2187⟩,⟨(R u124 Z3035 124),(R Z6834 u68 68),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3341,Z7167,(R u65 Z67 65)⟩,⟨(R u84 Z968 84),Z4466,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u93 Z1528 93),Z5449,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2469,(R Z6398 u64 64),Z2469,Z2469⟩⟩,⟨⟨(R u39 Z310 39),Z3593,(R Z7545 u64 64),(R u39 Z310 39)⟩,⟨Z1143,Z4744,Z1143,Z1143⟩,⟨(R u39 Z1770 39),Z5653,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2604 113),Z6546,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z492,Z3857,Z7736,Z492⟩,⟨(R u93 Z1286 93),Z4888,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z1981 39),(R Z5996 u68 68),(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u56 Z2859 56),(R Z6713 u68 68),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4119,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1413,Z5091,Z1413,Z1413⟩,⟨(R Z2236 u108 108),Z6182,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z6854 u68 68),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3422,Z7312,(R u65 Z125 65)⟩,⟨(R u84 Z1030 84),Z4531,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5497,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2507 113),Z6436,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3647,(R Z7604 u64 64),(R u16 Z358 16)⟩,⟨Z1172,Z4799,Z1172,Z1172⟩,⟨(R u44 Z1823 44),Z5710,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u124 Z2668 124),Z6582,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z511,Z3885,Z7770,Z511⟩,⟨Z1328,Z4919,Z1328,Z1328⟩,⟨(R u56 (R u39 Z2040 39) 56),Z6034,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨Z2964,(R Z6759 u68 68),Z2964,Z2964⟩⟩,⟨⟨(R u16 (R u15 Z780 15) 16),Z4164,(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨(R u84 Z1447 84),Z5116,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R (R u44 Z2265 44) u60 60),Z6222,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨(R Z3180 u64 64),(R (R Z6882 u64 64) u68 68),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3259,(R Z7030 u64 64),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4362,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1484 93),Z5152,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2324 109),Z6282,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z244,Z3498,Z7390,Z244⟩,⟨Z1096,Z4651,Z1096,Z1096⟩,⟨Z1647,Z5541,Z1647,Z1647⟩,⟨(R u49 Z2529 49),Z6480,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z401 u68 68) u80 80),Z3738,Z7652,(R (R Z401 u68 68) u80 80)⟩,⟨Z1203,Z4827,Z1203,Z1203⟩,⟨(R Z1867 u68 68),Z5781,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u102 Z2779 102),(R Z6628 u64 64),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R Z564 u79 79),Z4027,Z7808,(R Z564 u79 79)⟩,⟨Z1358,Z4990,Z1358,Z1358⟩,⟨(R u44 Z2150 44),Z6090,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3012,(R (R Z6817 u64 64) u68 68),Z3012,Z3012⟩⟩⟩,⟨⟨⟨Z35,Z3318,(R Z7136 u64 64),Z35⟩,⟨Z926,Z4420,Z926,Z926⟩,⟨Z1500,Z5424,Z1500,Z1500⟩,⟨(R u109 Z2361 109),Z6368,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u102 Z286 102),Z3563,Z7522,(R u102 Z286 102)⟩,⟨Z1127,Z4706,Z1127,Z1127⟩,⟨Z1712,Z5598,Z1712,Z1712⟩,⟨(R u49 Z2576 49),Z6516,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z466,Z3823,(R Z7696 u64 64),Z466⟩,⟨Z1235,Z4853,Z1235,Z1235⟩,⟨(R u102 Z1963 102),(R Z5968 u68 68),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6683,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u44 Z580 44),Z4082,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1395,Z5020,Z1395,Z1395⟩,⟨(R u44 Z2197 44),Z6134,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3044,(R Z6840 u68 68),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3355,Z7203,(R u65 Z71 65)⟩,⟨(R u84 Z972 84),Z4488,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u93 Z1532 93),Z5457,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6408,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z332,Z3614,Z7558,Z332⟩,⟨Z1147,Z4750,Z1147,Z1147⟩,⟨Z1799,Z5662,Z1799,Z1799⟩,⟨(R u113 Z2614 113),Z6554,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z498,Z3873,(R Z7740 u64 64),Z498⟩,⟨(R u93 Z1299 93),Z4896,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z1989 39),(R Z6008 u68 68),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z6727 u68 68),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u16 Z682 16),Z4135,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1425,Z5097,Z1425,Z1425⟩,⟨(R Z2240 u108 108),Z6190,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 (R Z3103 u108 108) 124),(R Z6859 u68 68),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3456,(R Z7342 u64 64),(R u65 Z129 65)⟩,⟨(R u84 (R Z1038 u68 68) 84),Z4536,(R u84 (R Z1038 u68 68) 84),(R u84 (R Z1038 u68 68) 84)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5509,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2512 113),Z6444,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z363,Z3682,(R Z7622 u64 64),Z363⟩,⟨Z1177,Z4803,Z1177,Z1177⟩,⟨Z1828,Z5716,Z1828,Z1828⟩,⟨(R u49 Z2682 49),Z6590,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u15 Z519 15),Z3975,(R Z7775 u64 64),(R u15 Z519 15)⟩,⟨Z1335,Z4955,Z1335,Z1335⟩,⟨(R u102 Z2069 102),Z6050,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u124 Z2975 124),(R Z6770 u68 68),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u16 (R u15 Z784 15) 16),Z4171,(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨Z1451,Z5122,Z1451,Z1451⟩,⟨(R u45 Z2298 45),Z6244,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3195,Z6896,Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 Z3291 124),Z7087,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4374,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1488 93),Z5176,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2329,(R Z6290 u64 64),Z2329,Z2329⟩⟩,⟨⟨Z268,Z3505,Z7501,Z268⟩,⟨Z1106,Z4656,Z1106,Z1106⟩,⟨(R Z1655 u80 80),Z5567,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2549 113),Z6488,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z405 u68 68) u80 80),Z3765,Z7662,(R (R Z405 u68 68) u80 80)⟩,⟨(R u56 Z1210 56),Z4833,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1871,Z5855,Z1871,Z1871⟩,⟨(R u56 (R u39 Z2790 39) 56),Z6660,(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨Z568,Z4043,Z7833,Z568⟩,⟨Z1365,Z5000,Z1365,Z1365⟩,⟨Z2161,(R Z6098 u64 64),Z2161,Z2161⟩,⟨(R u124 Z3026 124),(R Z6821 u68 68),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3324,Z7146,(R u1 Z39 1)⟩,⟨Z953,Z4430,Z953,Z953⟩,⟨(R u29 Z1504 29),Z5432,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2365 109),Z6380,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z290,Z3574,Z7534,Z290⟩,⟨Z1133,Z4731,Z1133,Z1133⟩,⟨(R Z1737 u38 38),Z5607,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2586 49),Z6526,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z478,Z3830,(R Z7711 u64 64),Z478⟩,⟨(R u84 Z1244 84),Z4861,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u102 Z1968 102),(R Z5980 u68 68),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u56 Z2843 56),Z6694,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z4096,(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨Z1404,Z5045,Z1404,Z1404⟩,⟨(R Z2215 u47 47),Z6150,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u124 Z3082 124),(R Z6845 u68 68),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3372,(R Z7247 u64 64),(R u1 Z90 1)⟩,⟨(R u84 Z1016 84),Z4506,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u93 Z1536 93),Z5463,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2490 49),Z6416,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z3620,(R Z7587 u64 64),(R (R Z350 u79 79) u103 103)⟩,⟨Z1155,Z4756,Z1155,Z1155⟩,⟨(R Z1813 u103 103),Z5670,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2626,Z6562,Z2626,Z2626⟩⟩,⟨⟨Z502,Z3877,Z7754,Z502⟩,⟨Z1311,Z4907,Z1311,Z1311⟩,⟨(R (R u39 Z1999 39) u47 47),(R Z6016 u68 68),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u113 Z2921 113),(R Z6740 u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z719 u80 80),Z4146,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z1439 u20 20) u60 60),Z5103,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u44 Z2246 44),Z6198,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6870 u68 68),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨Z163,Z3464,(R Z7352 u64 64),Z163⟩,⟨Z1042,Z4551,Z1042,Z1042⟩,⟨(R u93 Z1590 93),Z5519,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2516 113),Z6452,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u16 Z367 16),Z3707,(R Z7629 u64 64),(R u16 Z367 16)⟩,⟨Z1184,Z4811,Z1184,Z1184⟩,⟨(R u44 Z1832 44),Z5737,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2719 113),(R Z6598 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3991,Z7787,(R u15 Z531 15)⟩,⟨Z1344,Z4965,Z1344,Z1344⟩,⟨Z2083,Z6058,Z2083,Z2083⟩,⟨(R u124 Z2983 124),(R (R Z6778 u64 64) u68 68),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u16 Z788 16),Z4186,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u124 Z1455 124),Z5128,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),Z6252,(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨Z3208,Z6951,Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u124 Z3297 124),Z7107,(R u65 Z25 65)⟩,⟨(R Z906 u20 20),Z4384,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1492 93),Z5182,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2335 45),Z6354,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z275,Z3530,Z7506,Z275⟩,⟨Z1112,Z4672,Z1112,Z1112⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5576,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2553 113),Z6496,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3774,Z7674,(R u65 Z434 65)⟩,⟨(R u56 Z1217 56),Z4839,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u109 (R u102 Z1906 102) 109),Z5935,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R u56 Z2796 56),Z6668,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z4051,(R Z7841 u64 64),(R u44 (R u16 Z572 16) 44)⟩,⟨Z1374,Z5006,Z1374,Z1374⟩,⟨(R Z2183 u108 108),Z6114,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3031 124),(R (R Z6828 u64 64) u68 68),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3333,(R Z7162 u64 64),(R u1 Z43 1)⟩,⟨(R Z959 u20 20),Z4450,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u29 Z1508 29),Z5441,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2433 u79 79) u103 103),Z6388,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩⟩,⟨⟨Z294,Z3585,Z7541,Z294⟩,⟨Z1138,Z4738,Z1138,Z1138⟩,⟨(R u102 Z1755 102),Z5633,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2590 49),Z6534,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z486,Z3852,(R Z7729 u64 64),Z486⟩,⟨(R u29 Z1261 29),Z4867,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u102 Z1973 102),(R Z5988 u68 68),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u56 Z2850 56),Z6704,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4103,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1409,Z5056,Z1409,Z1409⟩,⟨Z2232,Z6164,Z2232,Z2232⟩,⟨(R u124 Z3089 124),(R Z6850 u68 68),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3395,Z7278,(R u1 Z100 1)⟩,⟨(R u84 Z1022 84),Z4516,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u29 Z1555 29),Z5472,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2496 49),Z6428,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z354,Z3639,Z7597,Z354⟩,⟨Z1167,Z4762,Z1167,Z1167⟩,⟨Z1818,Z5697,Z1818,Z1818⟩,⟨(R (R Z2652 u20 20) u60 60),Z6570,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z507,Z3881,Z7761,Z507⟩,⟨Z1321,Z4911,Z1321,Z1321⟩,⟨Z2030,(R Z6024 u68 68),Z2030,Z2030⟩,⟨Z2942,(R (R Z6747 u64 64) u68 68),Z2942,Z2942⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z4151,(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u124 Z1443 124),Z5109,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u44 Z2253 44),Z6212,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6875 u68 68),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3470,(R Z7369 u64 64),(R Z167 u20 20)⟩,⟨(R u29 Z1057 29),Z4568,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1606,Z5526,Z1606,Z1606⟩,⟨(R u113 Z2521 113),Z6460,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3722,Z7638,(R u16 Z371 16)⟩,⟨Z1194,Z4815,Z1194,Z1194⟩,⟨(R u44 Z1836 44),Z5745,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u56 Z2738 56),Z6610,(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z546,Z3999,Z7791,Z546⟩,⟨Z1350,Z4973,Z1350,Z1350⟩,⟨(R u109 Z2116 109),Z6068,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2987 124),(R Z6797 u68 68),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u16 Z793 16),Z4318,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5138,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u109 Z2316 109),Z6260,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3234 u47 47) u64 64),Z6977,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3246,Z7014,(R u1 Z7 1)⟩,⟨(R u16 Z803 16),Z4350,(R u16 Z803 16),(R u16 Z803 16)⟩,⟨(R u29 Z1477 29),Z5147,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2321 109),Z6276,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3493,Z7383,(R u65 Z226 65)⟩,⟨(R u93 Z1083 93),Z4584,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1641,Z5536,Z1641,Z1641⟩,⟨(R u49 Z2526 49),Z6474,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z389,Z3732,Z7646,Z389⟩,⟨Z1199,Z4824,Z1199,Z1199⟩,⟨Z1850,Z5773,Z1850,Z1850⟩,⟨(R u102 Z2770 102),Z6620,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R Z561 u79 79),Z4022,Z7804,(R Z561 u79 79)⟩,⟨Z1355,Z4981,Z1355,Z1355⟩,⟨Z2136,Z6084,Z2136,Z2136⟩,⟨Z2997,(R Z6809 u68 68),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u124 Z3309 124),Z7124,(R u65 Z30 65)⟩,⟨(R u84 Z923 84),Z4415,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1497 93),Z5419,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2358 109),Z6362,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u102 Z283 102),Z3542,(R Z7511 u64 64),(R u102 Z283 102)⟩,⟨Z1119,Z4691,Z1119,Z1119⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5593,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2558 113),Z6512,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z459,Z3800,Z7682,Z459⟩,⟨Z1230,Z4848,Z1230,Z1230⟩,⟨(R u102 Z1960 102),(R Z5962 u68 68),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6678,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u16 Z577 16),Z4078,Z7846,(R u16 Z577 16)⟩,⟨Z1383,Z5015,Z1383,Z1383⟩,⟨(R Z2188 u108 108),Z6126,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3037,(R Z6835 u68 68),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3351,(R Z7169 u64 64),(R u65 Z68 65)⟩,⟨(R u84 Z969 84),Z4470,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u93 Z1529 93),Z5452,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2475,(R Z6400 u64 64),Z2475,Z2475⟩⟩,⟨⟨(R u15 Z314 15),Z3594,Z7553,(R u15 Z314 15)⟩,⟨Z1144,Z4745,Z1144,Z1144⟩,⟨(R u39 Z1771 39),Z5657,(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u113 Z2605 113),Z6548,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z495,Z3861,Z7737,Z495⟩,⟨(R u93 Z1287 93),Z4889,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1983 39),(R Z5998 u68 68),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z6719 u68 68),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4130,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1414,Z5092,Z1414,Z1414⟩,⟨(R Z2237 u108 108),Z6184,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z3100 124),(R (R Z6855 u64 64) u68 68),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3427,Z7323,(R u65 Z126 65)⟩,⟨(R u84 Z1033 84),Z4532,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u29 Z1566 29),Z5501,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2508 113),Z6438,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z359,Z3649,Z7606,Z359⟩,⟨Z1173,Z4800,Z1173,Z1173⟩,⟨Z1825,Z5711,Z1825,Z1825⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6584,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z512,Z3886,Z7771,Z512⟩,⟨Z1330,Z4920,Z1330,Z1330⟩,⟨(R u56 Z2047 56),Z6036,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2965,(R (R Z6763 u64 64) u68 68),Z2965,Z2965⟩⟩,⟨⟨(R u16 (R u15 Z781 15) 16),Z4166,(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5117,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R (R u44 Z2266 44) u60 60),Z6228,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨(R Z3181 u64 64),(R (R Z6883 u64 64) u68 68),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3260,(R Z7035 u64 64),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4366,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1485 93),Z5155,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2325 109),Z6284,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z247,Z3500,(R Z7391 u64 64),Z247⟩,⟨Z1101,Z4652,Z1101,Z1101⟩,⟨Z1650,Z5545,Z1650,Z1650⟩,⟨(R u49 Z2530 49),Z6482,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z402 u68 68),Z3739,Z7656,(R Z402 u68 68)⟩,⟨Z1204,Z4828,Z1204,Z1204⟩,⟨(R (R Z1868 u68 68) u108 108),Z5782,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u102 Z2780 102),Z6654,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z565,Z4030,Z7809,Z565⟩,⟨Z1359,Z4991,Z1359,Z1359⟩,⟨(R u44 Z2151 44),Z6092,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3018,(R Z6818 u68 68),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3319,Z7137,(R u1 Z36 1)⟩,⟨Z927,Z4422,Z927,Z927⟩,⟨(R u29 Z1501 29),Z5425,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2362 109),Z6370,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z287,Z3564,Z7523,Z287⟩,⟨Z1128,Z4707,Z1128,Z1128⟩,⟨(R Z1734 u38 38),Z5602,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2577 49),Z6518,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z472,Z3826,Z7700,Z472⟩,⟨(R u84 Z1238 84),Z4854,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u102 Z1965 102),(R Z5974 u68 68),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6684,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u44 Z581 44),Z4083,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1396,Z5037,Z1396,Z1396⟩,⟨(R u44 Z2198 44),Z6138,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3051,(R Z6842 u68 68),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3357,Z7207,(R Z87 u68 68)⟩,⟨Z979,Z4494,Z979,Z979⟩,⟨(R u93 Z1533 93),Z5458,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2485 u80 80),Z6410,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z347 u79 79),Z3615,Z7559,(R Z347 u79 79)⟩,⟨Z1148,Z4753,Z1148,Z1148⟩,⟨Z1800,Z5665,Z1800,Z1800⟩,⟨(R u113 Z2615 113),Z6556,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z499,Z3874,Z7742,Z499⟩,⟨Z1304,Z4897,Z1304,Z1304⟩,⟨(R u39 Z1990 39),(R Z6010 u68 68),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R Z6730 u64 64) u68 68),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R Z696 u13 13),Z4138,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R Z1434 u20 20),Z5100,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2241,Z6192,Z2241,Z2241⟩,⟨(R u124 (R Z3104 u108 108) 124),(R Z6861 u68 68),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3460,Z7344,(R u65 Z130 65)⟩,⟨(R u84 (R Z1039 u68 68) 84),Z4546,(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨(R u93 Z1580 93),Z5510,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2513 113),(R Z6446 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3684,Z7624,(R u16 Z364 16)⟩,⟨Z1180,Z4806,Z1180,Z1180⟩,⟨(R u44 Z1829 44),Z5732,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2705,Z6592,Z2705,Z2705⟩⟩,⟨⟨Z522,Z3978,Z7782,Z522⟩,⟨Z1341,Z4956,Z1341,Z1341⟩,⟨(R u102 Z2071 102),Z6052,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u124 Z2976 124),(R Z6771 u68 68),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u16 (R u15 Z785 15) 16),Z4172,(R u16 (R u15 Z785 15) 16),(R u16 (R u15 Z785 15) 16)⟩,⟨(R u124 Z1452 124),Z5125,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2299 45),Z6246,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3205,Z6897,Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3293,(R Z7094 u64 64),(R u65 Z22 65)⟩,⟨Z883,Z4378,Z883,Z883⟩,⟨(R u93 Z1489 93),Z5177,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2330 45),(R Z6292 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z269 u38 38),Z3506,Z7502,(R Z269 u38 38)⟩,⟨Z1107,Z4667,Z1107,Z1107⟩,⟨(R Z1656 u80 80),Z5571,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2550 113),(R Z6490 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z406,Z3767,Z7663,Z406⟩,⟨(R u56 Z1211 56),Z4836,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5856,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u56 Z2791 56),Z6662,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u44 Z569 44),Z4046,Z7834,(R u44 Z569 44)⟩,⟨Z1368,Z5001,Z1368,Z1368⟩,⟨Z2171,(R Z6100 u64 64),Z2171,Z2171⟩,⟨(R u124 Z3028 124),(R Z6823 u68 68),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3325,Z7148,(R u1 Z40 1)⟩,⟨Z954,Z4432,Z954,Z954⟩,⟨(R u29 Z1505 29),Z5433,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2409 109),Z6382,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u102 Z291 102),Z3575,Z7535,(R u102 Z291 102)⟩,⟨Z1134,Z4733,Z1134,Z1134⟩,⟨(R u102 Z1749 102),Z5611,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u49 Z2587 49),Z6528,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z482,Z3843,Z7723,Z482⟩,⟨(R Z1251 u120 120),Z4862,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u102 Z1969 102),(R Z5982 u68 68),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u56 Z2844 56),Z6696,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u44 Z585 44),Z4098,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1406,Z5046,Z1406,Z1406⟩,⟨Z2229,Z6154,Z2229,Z2229⟩,⟨(R u124 Z3083 124),(R Z6846 u68 68),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3373,Z7260,(R u1 Z91 1)⟩,⟨(R u84 Z1017 84),Z4510,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1552,Z5466,Z1552,Z1552⟩,⟨(R u49 Z2492 49),Z6418,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z3632,Z7588,(R (R Z351 u79 79) u103 103)⟩,⟨Z1158,Z4757,Z1158,Z1158⟩,⟨(R Z1814 u103 103),Z5671,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2628,Z6564,Z2628,Z2628⟩⟩,⟨⟨Z503,Z3878,Z7755,Z503⟩,⟨Z1315,Z4908,Z1315,Z1315⟩,⟨(R (R u39 Z2001 39) u47 47),(R Z6018 u68 68),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u113 Z2927 113),(R Z6743 u68 68),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z720 u80 80),Z4147,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1440,Z5104,Z1440,Z1440⟩,⟨(R u44 Z2247 44),Z6202,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6872 u68 68),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3465,Z7357,(R Z164 u20 20)⟩,⟨(R u29 Z1044 29),Z4564,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u93 Z1592 93),Z5520,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2517 113),Z6454,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u16 Z368 16),Z3708,Z7633,(R u16 Z368 16)⟩,⟨Z1186,Z4812,Z1186,Z1186⟩,⟨(R u44 Z1833 44),Z5738,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2720 113),(R Z6600 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z536,Z3994,Z7788,Z536⟩,⟨Z1347,Z4967,Z1347,Z1347⟩,⟨(R u45 Z2084 45),Z6062,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2984 124),(R Z6794 u68 68),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u16 Z789 16),Z4187,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u84 Z1456 84),Z5133,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2313 109),Z6254,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3209,(R Z6958 u64 64),Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3300,Z7110,(R u65 Z26 65)⟩,⟨(R Z907 u20 20),Z4402,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1493 93),Z5185,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2336 45),Z6356,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z276,Z3531,Z7507,Z276⟩,⟨Z1114,Z4675,Z1114,Z1114⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5579,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2554 113),Z6498,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3793,(R Z7677 u64 64),(R u65 Z440 65)⟩,⟨(R u56 Z1221 56),Z4842,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u102 Z1951 102),(R Z5954 u68 68),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z6670 u64 64),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z573,Z4062,(R Z7842 u64 64),Z573⟩,⟨Z1376,Z5007,Z1376,Z1376⟩,⟨(R Z2184 u108 108),Z6116,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3032 124),(R Z6829 u68 68),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3335,Z7163,(R u1 Z44 1)⟩,⟨(R Z960 u20 20),Z4451,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u29 Z1509 29),Z5442,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2435,Z6390,Z2435,Z2435⟩⟩,⟨⟨Z300,Z3586,Z7542,Z300⟩,⟨Z1139,Z4739,Z1139,Z1139⟩,⟨(R u102 Z1756 102),Z5645,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2591 49),Z6536,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z488,Z3854,(R Z7731 u64 64),Z488⟩,⟨(R u29 Z1266 29),Z4883,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u102 Z1974 102),(R Z5990 u68 68),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u56 Z2852 56),(R Z6706 u64 64),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z4114,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨Z1410,Z5088,Z1410,Z1410⟩,⟨Z2233,(R Z6166 u64 64),Z2233,Z2233⟩,⟨(R u124 Z3091 124),(R Z6851 u68 68),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3405,Z7284,(R u1 Z102 1)⟩,⟨(R u84 Z1024 84),Z4527,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5489,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u49 Z2497 49),Z6430,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u16 Z355 16),Z3641,Z7599,(R u16 Z355 16)⟩,⟨Z1169,Z4763,Z1169,Z1169⟩,⟨(R u44 Z1820 44),Z5700,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u124 Z2662 124),Z6572,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z508,Z3882,(R Z7762 u64 64),Z508⟩,⟨Z1322,Z4914,Z1322,Z1322⟩,⟨(R u56 (R u39 Z2036 39) 56),(R (R Z6026 u64 64) u68 68),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨Z2946,(R Z6748 u68 68),Z2946,Z2946⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z4152,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u84 Z1444 84),Z5110,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u44 Z2255 44),Z6214,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6876 u68 68),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨Z194,Z3472,Z7371,Z194⟩,⟨(R u93 Z1070 93),Z4570,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u16 Z1618 16),Z5527,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨Z2522,Z6462,Z2522,Z2522⟩⟩,⟨⟨Z372,Z3725,Z7641,Z372⟩,⟨Z1195,Z4816,Z1195,Z1195⟩,⟨Z1837,Z5746,Z1837,Z1837⟩,⟨(R u56 Z2747 56),Z6612,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z547,Z4002,(R Z7793 u64 64),Z547⟩,⟨Z1351,Z4974,Z1351,Z1351⟩,⟨(R u109 Z2121 109),Z6070,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2988 124),(R Z6798 u68 68),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u16 Z794 16),Z4326,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u29 Z1469 29),Z5141,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2317 109),Z6262,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z6981 u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3254,(R Z7026 u64 64),(R u1 Z8 1)⟩,⟨Z830,Z4351,Z830,Z830⟩,⟨(R u29 Z1481 29),Z5150,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2322 109),Z6278,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3495,(R Z7387 u64 64),(R u65 Z232 65)⟩,⟨Z1091,Z4587,Z1091,Z1091⟩,⟨Z1643,Z5537,Z1643,Z1643⟩,⟨(R u49 Z2527 49),Z6476,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z395,Z3733,Z7648,Z395⟩,⟨Z1200,Z4825,Z1200,Z1200⟩,⟨Z1856,Z5777,Z1856,Z1856⟩,⟨(R u102 Z2777 102),Z6624,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z562,Z4023,Z7806,Z562⟩,⟨Z1356,Z4984,Z1356,Z1356⟩,⟨(R u44 Z2138 44),Z6086,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2999,(R Z6813 u68 68),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3314 u120 120),(R Z7127 u64 64),(R u65 Z31 65)⟩,⟨(R u84 Z924 84),Z4418,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1498 93),Z5420,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2359 109),Z6364,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z284,Z3543,Z7514,Z284⟩,⟨Z1121,Z4702,Z1121,Z1121⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5596,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2574,Z6514,Z2574,Z2574⟩⟩,⟨⟨Z460,Z3803,(R Z7684 u64 64),Z460⟩,⟨(R u84 Z1232 84),Z4849,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u102 Z1961 102),(R Z5964 u68 68),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R Z2835 u120 120),Z6680,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),Z4079,(R Z7847 u64 64),(R u44 (R u16 Z578 16) 44)⟩,⟨Z1386,Z5016,Z1386,Z1386⟩,⟨Z2189,Z6130,Z2189,Z2189⟩,⟨Z3038,(R (R Z6838 u64 64) u68 68),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3352,Z7180,(R u65 Z69 65)⟩,⟨(R u84 Z970 84),Z4474,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u93 Z1530 93),Z5453,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2482 u108 108),Z6402,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z3596,(R Z7556 u64 64),(R u39 (R u15 Z320 15) 39)⟩,⟨Z1145,Z4746,Z1145,Z1145⟩,⟨(R u39 Z1772 39),Z5658,(R u39 Z1772 39),(R u39 Z1772 39)⟩,⟨(R u113 Z2612 113),Z6550,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z496,Z3866,Z7738,Z496⟩,⟨(R u93 Z1292 93),Z4892,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1984 39),(R Z6000 u68 68),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R (R u56 Z2862 56) u64 64),(R Z6723 u68 68),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4131,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1416,Z5095,Z1416,Z1416⟩,⟨(R Z2238 u108 108),Z6186,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 (R Z3101 u108 108) 124),(R Z6857 u68 68),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3430,Z7335,(R u65 Z127 65)⟩,⟨(R u84 (R Z1036 u68 68) 84),Z4534,(R u84 (R Z1036 u68 68) 84),(R u84 (R Z1036 u68 68) 84)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5502,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2510 113),Z6440,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z360,Z3651,(R Z7611 u64 64),Z360⟩,⟨Z1174,Z4801,Z1174,Z1174⟩,⟨(R u44 Z1826 44),Z5712,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6586,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z516,Z3967,Z7772,Z516⟩,⟨Z1332,Z4952,Z1332,Z1332⟩,⟨(R u56 Z2049 56),Z6038,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R Z2970 u60 60),(R Z6766 u68 68),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u16 (R u15 Z782 15) 16),Z4169,(R u16 (R u15 Z782 15) 16),(R u16 (R u15 Z782 15) 16)⟩,⟨(R u124 Z1449 124),Z5120,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R (R u44 Z2267 44) u60 60),(R Z6232 u64 64),(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨(R Z3182 u64 64),Z6889,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3261,Z7060,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4367,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1486 93),Z5156,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2326 109),Z6286,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z250,Z3501,Z7489,Z250⟩,⟨Z1102,Z4654,Z1102,Z1102⟩,⟨(R Z1653 u80 80),Z5546,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2531 49),Z6484,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z403 u80 80),Z3756,(R Z7659 u64 64),(R Z403 u80 80)⟩,⟨(R u56 Z1205 56),Z4831,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R (R Z1869 u68 68) u108 108),Z5788,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R Z2782 u120 120),Z6656,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u16 Z566 16),Z4031,Z7810,(R u16 Z566 16)⟩,⟨Z1360,Z4992,Z1360,Z1360⟩,⟨(R u44 Z2152 44),Z6094,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z3020 u60 60),(R Z6819 u68 68),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3320,Z7141,(R u1 Z37 1)⟩,⟨Z934,Z4426,Z934,Z934⟩,⟨(R u29 Z1502 29),Z5426,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z6372,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩⟩,⟨⟨(R u102 Z288 102),Z3566,(R Z7530 u64 64),(R u102 Z288 102)⟩,⟨Z1131,Z4708,Z1131,Z1131⟩,⟨(R Z1735 u38 38),Z5603,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2578 49),Z6520,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z475,Z3827,Z7701,Z475⟩,⟨(R u84 Z1239 84),Z4857,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u102 Z1966 102),(R Z5976 u68 68),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R Z2839 u103 103),(R Z6688 u64 64),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u16 Z582 16),Z4094,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1401,Z5041,Z1401,Z1401⟩,⟨(R u44 Z2199 44),Z6146,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 Z3079 124),(R Z6843 u68 68),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨Z88,Z3359,(R Z7237 u64 64),Z88⟩,⟨Z982,Z4495,Z982,Z982⟩,⟨(R u93 Z1534 93),Z5459,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6412,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z3617,(R Z7560 u64 64),(R (R Z348 u79 79) u103 103)⟩,⟨Z1149,Z4754,Z1149,Z1149⟩,⟨Z1811,Z5666,Z1811,Z1811⟩,⟨(R u113 Z2616 113),Z6558,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z500,Z3875,Z7745,Z500⟩,⟨Z1307,Z4903,Z1307,Z1307⟩,⟨(R u39 Z1996 39),(R Z6012 u68 68),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u49 Z2895 49),(R Z6736 u68 68),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z714,Z4142,Z714,Z714⟩,⟨(R (R Z1437 u20 20) u60 60),Z5101,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u44 Z2243 44),Z6194,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6862 u64 64) u68 68),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3462,Z7345,(R Z139 u68 68)⟩,⟨(R u84 (R Z1040 u68 68) 84),Z4547,(R u84 (R Z1040 u68 68) 84),(R u84 (R Z1040 u68 68) 84)⟩,⟨(R u93 Z1581 93),Z5514,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2514 113),(R Z6448 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z365,Z3686,Z7625,Z365⟩,⟨Z1181,Z4807,Z1181,Z1181⟩,⟨Z1830,Z5733,Z1830,Z1830⟩,⟨(R u113 Z2708 113),Z6594,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u15 Z524 15),Z3979,Z7783,(R u15 Z524 15)⟩,⟨Z1342,Z4960,Z1342,Z1342⟩,⟨Z2074,Z6054,Z2074,Z2074⟩,⟨Z2979,(R Z6774 u68 68),Z2979,Z2979⟩⟩,⟨⟨(R u16 (R u15 Z786 15) 16),Z4182,(R u16 (R u15 Z786 15) 16),(R u16 (R u15 Z786 15) 16)⟩,⟨(R u84 Z1453 84),Z5126,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2306 45),Z6247,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3206,(R Z6931 u64 64),Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3294,Z7099,(R u65 Z23 65)⟩,⟨Z901,Z4380,Z901,Z901⟩,⟨(R u93 Z1490 93),Z5178,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2332 45),Z6350,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R Z270 u38 38),Z3527,Z7503,(R Z270 u38 38)⟩,⟨Z1108,Z4670,Z1108,Z1108⟩,⟨(R Z1657 u80 80),Z5572,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2551 113),(R Z6492 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3771,(R Z7666 u64 64),(R u1 Z408 1)⟩,⟨Z1215,Z4837,Z1215,Z1215⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5862,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u56 Z2794 56),Z6664,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R u16 Z570 16),Z4047,Z7835,(R u16 Z570 16)⟩,⟨Z1369,Z5002,Z1369,Z1369⟩,⟨Z2180,Z6102,Z2180,Z2180⟩,⟨(R u124 Z3029 124),(R Z6824 u68 68),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3328,Z7150,(R u1 Z41 1)⟩,⟨(R Z957 u20 20),Z4442,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u29 Z1506 29),Z5436,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2411 109),Z6384,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u102 Z292 102),Z3581,(R Z7538 u64 64),(R u102 Z292 102)⟩,⟨Z1135,Z4736,Z1135,Z1135⟩,⟨(R u102 Z1750 102),Z5612,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2588 49),(R Z6530 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z483,Z3847,Z7725,Z483⟩,⟨Z1254,Z4863,Z1254,Z1254⟩,⟨(R u102 Z1971 102),(R Z5984 u68 68),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u56 Z2846 56),(R Z6698 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z594,Z4099,Z594,Z594⟩,⟨Z1407,Z5049,Z1407,Z1407⟩,⟨Z2230,Z6156,Z2230,Z2230⟩,⟨(R u124 Z3085 124),(R (R Z6847 u64 64) u68 68),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3375,(R Z7264 u64 64),(R u1 Z92 1)⟩,⟨(R u84 Z1019 84),Z4514,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1553,Z5467,Z1553,Z1553⟩,⟨(R u49 Z2493 49),Z6420,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3633,Z7592,(R (R Z352 u79 79) u103 103)⟩,⟨Z1160,Z4758,Z1160,Z1160⟩,⟨Z1815,Z5692,Z1815,Z1815⟩,⟨(R u56 Z2634 56),(R Z6566 u64 64),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨Z504,Z3879,(R Z7758 u64 64),Z504⟩,⟨Z1316,Z4909,Z1316,Z1316⟩,⟨(R (R u39 Z2002 39) u47 47),(R Z6020 u68 68),(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R u113 Z2928 113),(R Z6744 u68 68),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z721 u80 80),Z4148,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u84 Z1441 84),Z5105,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u44 Z2249 44),Z6204,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6873 u64 64) u68 68),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3467,(R Z7361 u64 64),(R Z165 u20 20)⟩,⟨(R u29 Z1051 29),Z4566,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u93 Z1594 93),Z5521,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2518 113),Z6456,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z369,Z3710,Z7634,Z369⟩,⟨Z1191,Z4813,Z1191,Z1191⟩,⟨Z1834,Z5741,Z1834,Z1834⟩,⟨Z2731,Z6606,Z2731,Z2731⟩⟩,⟨⟨Z541,Z3996,Z7789,Z541⟩,⟨Z1348,Z4968,Z1348,Z1348⟩,⟨(R u109 Z2110 109),Z6064,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2985 124),(R Z6795 u68 68),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u16 Z790 16),Z4314,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5136,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u109 Z2314 109),Z6256,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3211,(R Z6970 u64 64),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u124 Z3302 124),Z7114,(R u65 Z27 65)⟩,⟨(R u84 Z920 84),Z4403,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1494 93),Z5186,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2339 45),Z6358,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u102 Z277 102),Z3536,Z7508,(R u102 Z277 102)⟩,⟨Z1116,Z4676,Z1116,Z1116⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5580,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2555 113),Z6500,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3794,Z7678,(R u65 Z441 65)⟩,⟨(R Z1222 u20 20),Z4843,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u102 Z1954 102),(R Z5956 u68 68),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u39 Z2807 39),(R Z6672 u64 64),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u44 Z574 44),Z4066,Z7843,(R u44 Z574 44)⟩,⟨Z1377,Z5010,Z1377,Z1377⟩,⟨(R Z2185 u108 108),Z6118,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3033 124),(R Z6830 u68 68),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3337,Z7165,(R u1 Z45 1)⟩,⟨Z962,Z4452,Z962,Z962⟩,⟨(R u29 Z1510 29),Z5443,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u44 (R u16 Z2448 16) 44),Z6392,(R u44 (R u16 Z2448 16) 44),(R u44 (R u16 Z2448 16) 44)⟩⟩,⟨⟨(R u15 Z308 15),Z3589,Z7543,(R u15 Z308 15)⟩,⟨Z1140,Z4740,Z1140,Z1140⟩,⟨Z1762,Z5646,Z1762,Z1762⟩,⟨(R u113 Z2602 113),Z6538,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z489,Z3855,Z7733,Z489⟩,⟨(R u29 Z1267 29),Z4884,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u102 Z1975 102),(R Z5992 u68 68),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u56 Z2853 56),(R Z6708 u64 64),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),Z4115,(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨Z1411,Z5089,Z1411,Z1411⟩,⟨Z2234,(R Z6168 u64 64),Z2234,Z2234⟩,⟨(R u124 Z3093 124),(R Z6852 u68 68),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3413,Z7285,(R u1 Z103 1)⟩,⟨(R u84 Z1026 84),Z4528,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u29 Z1557 29),Z5493,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2505 49),Z6432,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z356,Z3642,Z7600,Z356⟩,⟨Z1170,Z4766,Z1170,Z1170⟩,⟨Z1821,Z5701,Z1821,Z1821⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6578,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z509,Z3883,(R Z7765 u64 64),Z509⟩,⟨Z1323,Z4915,Z1323,Z1323⟩,⟨(R u39 Z2037 39),(R (R Z6028 u64 64) u68 68),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z2952,(R Z6753 u68 68),Z2952,Z2952⟩⟩,⟨⟨(R u16 (R u15 Z778 15) 16),Z4162,(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,⟨Z1445,Z5113,Z1445,Z1445⟩,⟨(R u44 Z2257 44),Z6218,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3158,(R (R Z6877 u64 64) u68 68),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3488,Z7373,(R u1 Z195 1)⟩,⟨(R u93 Z1076 93),Z4572,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u16 Z1623 16),Z5530,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2523 49),Z6464,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z376,Z3726,(R Z7642 u64 64),Z376⟩,⟨Z1196,Z4819,Z1196,Z1196⟩,⟨(R u44 Z1838 44),Z5752,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u56 Z2749 56),Z6614,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z548,Z4006,(R Z7795 u64 64),Z548⟩,⟨Z1352,Z4977,Z1352,Z1352⟩,⟨(R u109 Z2122 109),Z6078,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2989,(R Z6803 u68 68),Z2989,Z2989⟩⟩,⟨⟨(R u16 Z795 16),Z4330,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u29 Z1470 29),Z5142,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2318 109),Z6270,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3237 u47 47),(R Z6991 u64 64),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43091 ok43091)
