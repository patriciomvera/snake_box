import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s32531 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3293523) (lf 155653) (lf 155653)) (node (lf 119309428007049) (lf 105562780532752) (lf 119309428007049) (lf 119309428007049)) (node (lf 46734412161093) (lf 9932333076) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876163) (lf 7969885227341442498568) (lf 1876163) (lf 1876163))) (node (node (lf 4899151881) (lf 3441023) (lf 4899151881) (lf 4899151881)) (node (lf 3288653833) (lf 6641602571436743295004) (lf 3288653833) (lf 3288653833)) (node (lf 114912724082885) (lf 15973179502) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307900154029) (lf 6789140490831622602772) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 96216999387271) (lf 878296495940796446) (lf 96216999387271) (lf 96216999387271)) (node (lf 3288719377) (lf 7527082324569524437036) (lf 3288719377) (lf 3288719377)) (node (lf 12544308436063486623812) (lf 1130512370469748792) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 17249001705) (lf 114362497499206) (lf 17249001705) (lf 17249001705))) (node (node (lf 86321931657349) (lf 117660629778467) (lf 86321931657349) (lf 86321931657349)) (node (lf 499755) (lf 882790748243132424) (lf 499755) (lf 499755)) (node (lf 14564384981) (lf 76974940848136) (lf 14564384981) (lf 14564384981)) (node (lf 3326231) (lf 1153035864956862502) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335443) (lf 3473755) (lf 1335443) (lf 1335443)) (node (lf 1279055281468424212) (lf 7526974227183351070744) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 5839069255) (lf 1130531059751780372) (lf 5839069255) (lf 5839069255)) (node (lf 6778560549) (lf 9395634188) (lf 6778560549) (lf 6778560549))) (node (node (lf 7453250302387237781643) (lf 107215269789712) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 10920940896786848186376) (lf 7896017197248293535772) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 7449747527) (lf 1130512369127571492) (lf 7449747527) (lf 7449747527)) (node (lf 17248936169) (lf 127553416003606) (lf 17248936169) (lf 17248936169))) (node (node (lf 44533509398541) (lf 783720897659125804) (lf 44533509398541) (lf 44533509398541)) (node (lf 64325255864341) (lf 7527082325669036064814) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002018649834406036) (lf 1044942876092203076) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1153056760913527000) (lf 129757942218856) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 1237015) (lf 1008918477656555596) (lf 1237015) (lf 1237015)) (node (lf 1466539) (lf 698136016963354636) (lf 1466539) (lf 1466539)) (node (lf 1810587) (lf 7969660047360073564168) (lf 1810587) (lf 1810587)) (node (lf 3309861) (lf 972891874627551280) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221568645) (lf 3178857) (lf 13221568645) (lf 13221568645)) (node (lf 999903581552459918) (lf 7822194189957278826520) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 57730333745223) (lf 891797948437413910) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449927751) (lf 90169483231246) (lf 7449927751) (lf 7449927751))) (node (node (lf 95118293049483) (lf 105564056256536) (lf 95118293049483) (lf 95118293049483)) (node (lf 90673421184014633310388236) (lf 6641602572536254922782) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5436416017) (lf 1130512369261789222) (lf 5436416017) (lf 5436416017)) (node (lf 7986896979) (lf 17181212708) (lf 7986896979) (lf 7986896979))) (node (node (lf 114358941237384) (lf 963877534184423468) (lf 114358941237384) (lf 114358941237384)) (node (lf 6936804533563976614036) (lf 963869282075738164) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12618104419557713788950) (lf 1071965573368102982) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 210014640652350) (lf 1153012775078117412) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 118207768879239) (lf 7895891089861657165840) (lf 118207768879239) (lf 118207768879239)) (node (lf 12953559197) (lf 1044920335097200652) (lf 12953559197) (lf 12953559197)) (node (lf 14832738461) (lf 135249057988616) (lf 14832738461) (lf 14832738461)) (node (lf 3522869) (lf 8560181064089500958776) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9597689991) (lf 3252619) (lf 9597689991) (lf 9597689991)) (node (lf 810742502000967812) (lf 918817891968155672) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 630859) (lf 12349300792) (lf 630859) (lf 630859)) (node (lf 1908965) (lf 7969930266636251168782) (lf 1908965) (lf 1908965))) (node (node (lf 7527046286980976582794) (lf 878297595318222876) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 61026049777679) (lf 7822230222052832739358) (lf 61026049777679) (lf 61026049777679)) (node (lf 102158438002440724053245970) (lf 108862053597232) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 134705544077493) (lf 16509747248) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 29139004465171) (lf 107214463893556) (lf 29139004465171) (lf 29139004465171)) (node (lf 1107986675349635222) (lf 963886874261880904) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 9076770979996205891734) (lf 1130531064315183192) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3482023) (lf 828753594659766310) (lf 3482023) (lf 3482023))) (node (node (lf 48932092846103) (lf 6420241635954756255760) (lf 48932092846103) (lf 48932092846103)) (node (lf 106115624304824) (lf 85221681004558) (lf 106115624304824) (lf 106115624304824)) (node (lf 141302345474265) (lf 891787497708060680) (lf 141302345474265) (lf 141302345474265)) (node (lf 3342663) (lf 8560262136579375169606) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1106053) (lf 3424597) (lf 1106053) (lf 1106053)) (node (lf 7969822186296669536392) (lf 1008911879311720464) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 97926090784102505085681668) (lf 747682760227078164) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892547) (lf 8560226073697495678984) (lf 1892547) (lf 1892547))) (node (node (lf 684626317392527492) (lf 684626312694005776) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7046750217) (lf 7822194192156302082076) (lf 7046750217) (lf 7046750217)) (node (lf 130306155323589) (lf 16510050422) (lf 130306155323589) (lf 130306155323589)) (node (lf 1067481769849749676) (lf 7305793440084505690132) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 6420178585566483398790) (lf 105564056305694) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11289920812058490978322) (lf 918839888643194924) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 119311307530437) (lf 1044936279022436408) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577798329) (lf 135253218738246) (lf 16577798329) (lf 16577798329))) (node (node (lf 117108257235077) (lf 123158188548192) (lf 117108257235077) (lf 117108257235077)) (node (lf 516123) (lf 936833943771676680) (lf 516123) (lf 516123)) (node (lf 14564384921) (lf 8559919828922833928200) (lf 14564384921) (lf 14564384921)) (node (lf 3375389) (lf 1153052357631524902) (lf 3375389) (lf 3375389)))) (node (node (node (lf 872488965) (lf 3375457) (lf 872488965) (lf 872488965)) (node (lf 990878240020267148) (lf 6346391613663047041048) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 126458200121538) (lf 1130537656821645332) (lf 126458200121538) (lf 126458200121538)) (node (lf 15638241445) (lf 127552744914956) (lf 15638241445) (lf 15638241445))) (node (node (lf 42333143932939) (lf 918841536031588368) (lf 42333143932939) (lf 42333143932939)) (node (lf 15772000427) (lf 954868684588482588) (lf 15772000427) (lf 15772000427)) (node (lf 7449698319) (lf 1130533259848810532) (lf 7449698319) (lf 7449698319)) (node (lf 15906709713) (lf 7969822184643240591382) (lf 15906709713) (lf 15906709713))) (node (node (lf 82209907429028706310520840) (lf 105564659351587) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 93091568025198314593222676) (lf 918839888777412654) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1761367) (lf 1071964473856475204) (lf 1761367) (lf 1761367)) (node (lf 1153056760108089528) (lf 135255768875116) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 47830836387863) (lf 1008922871206674499) (lf 47830836387863) (lf 47830836387863)) (node (lf 2056363) (lf 16845471756) (lf 2056363) (lf 2056363)) (node (lf 1826971) (lf 7674521149379438624776) (lf 1826971) (lf 1826971)) (node (lf 3457325) (lf 1062968266563715120) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074183301) (lf 3195245) (lf 11074183301) (lf 11074183301)) (node (lf 352291) (lf 783709902878392344) (lf 352291) (lf 352291)) (node (lf 57729796874309) (lf 1130531059885998102) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 114358739402766) (lf 16577798375) (lf 16577798375))) (node (node (lf 95117487743109) (lf 107212584845336) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304812884133) (lf 7822194193255813709854) (lf 130304812884133) (lf 130304812884133)) (node (lf 53331750395921) (lf 1044926383417786406) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007157) (lf 118758396592166) (lf 2007157) (lf 2007157))) (node (node (lf 3422724115) (lf 105564793585699) (lf 3422724115) (lf 3422724115)) (node (lf 9002857884217955877012) (lf 112163071557704) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110881943) (lf 140754334302278) (lf 122610110881943) (lf 122610110881943)) (node (lf 17248821441) (lf 1098968476816900132) (lf 17248821441) (lf 17248821441))) (node (node (lf 14429642899) (lf 702640711539064848) (lf 14429642899) (lf 14429642899)) (node (lf 864795044384964764) (lf 1071941932861472780) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 14967038111) (lf 6789140484234552836104) (lf 14967038111) (lf 14967038111)) (node (lf 3350935) (lf 7969885260326791331908) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134610055) (lf 3187075) (lf 10134610055) (lf 10134610055)) (node (lf 8412526040113556504708) (lf 7896125281440327368728) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1053954476615417994) (lf 13288128539) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906726091) (lf 7674521155976508391444) (lf 15906726091) (lf 15906726091))) (node (node (lf 17043571204107) (lf 105563585798172) (lf 17043571204107) (lf 17043571204107)) (node (lf 131403384971431) (lf 954868684722700318) (lf 131403384971431) (lf 131403384971431)) (node (lf 16309215443) (lf 138003205521456) (lf 16309215443) (lf 16309215443)) (node (lf 7986798679) (lf 118759604551736) (lf 7986798679) (lf 7986798679))) (node (node (lf 46731190542357) (lf 1008913530995081268) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825639449) (lf 1130481580922486792) (lf 3825639449) (lf 3825639449)) (node (lf 53332287348821) (lf 140754334449752) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211529) (lf 1098969576328527910) (lf 3211529) (lf 3211529))) (node (node (lf 48932092846089) (lf 7527046280379342618640) (lf 48932092846089) (lf 48932092846089)) (node (lf 140750441922744) (lf 882790748645785614) (lf 140750441922744) (lf 140750441922744)) (node (lf 1013431976714764496) (lf 140746615554056) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3375437) (lf 1153040265822011472) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1597573) (lf 3408215) (lf 1597573) (lf 1597573)) (node (lf 253979) (lf 7896125277042280857616) (lf 253979) (lf 253979)) (node (lf 125908377247941) (lf 1130504671472320532) (lf 125908377247941) (lf 125908377247941)) (node (lf 8929278100447367282850) (lf 1153049057083326472) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 83572548509830) (lf 878288798419763216) (lf 83572548509830) (lf 83572548509830)) (node (lf 3825508361) (lf 783712101901647900) (lf 3825508361) (lf 3825508361)) (node (lf 130305886822541) (lf 2097403) (lf 130305886822541) (lf 130305886822541)) (node (lf 909415) (lf 7969930269934786052116) (lf 909415) (lf 909415))) (node (node (lf 783713206245908614) (lf 107212987498526) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1466515) (lf 918828887084433452) (lf 1466515) (lf 1466515)) (node (lf 121510599237781) (lf 1130537659237564472) (lf 121510599237781) (lf 121510599237781)) (node (lf 17248985273) (lf 129756331606096) (lf 17248985273) (lf 17248985273))) (node (node (lf 117110136348821) (lf 112163272884296) (lf 117110136348821) (lf 117110136348821)) (node (lf 1548467) (lf 1062934733338279944) (lf 1548467) (lf 1548467)) (node (lf 15101272217) (lf 7969633025762309292040) (lf 15101272217) (lf 15101272217)) (node (lf 3490077) (lf 140749836845104) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409392645) (lf 3490145) (lf 1409392645) (lf 1409392645)) (node (lf 1302559) (lf 711652308840333336) (lf 1302559) (lf 1302559)) (node (lf 1035945575395639430) (lf 747682760361295894) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547845) (lf 972854491231944716) (lf 16443547845) (lf 16443547845))) (node (node (lf 42334217707533) (lf 1008913528579162128) (lf 42334217707533) (lf 42334217707533)) (node (lf 1417261) (lf 954848888547246108) (lf 1417261) (lf 1417261)) (node (lf 1504262754050588686) (lf 140748495478820) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 140753462198504) (lf 11006246948) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 79724190736521) (lf 94562832375852) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702322573477) (lf 918829986596061230) (lf 134702322573477) (lf 134702322573477)) (node (lf 48934106488855) (lf 936857584546742342) (lf 48934106488855) (lf 48934106488855)) (node (lf 25502318700) (lf 135256305746036) (lf 25502318700) (lf 25502318700))) (node (node (lf 10256777027746147745798) (lf 5829855753602429288464) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 4094074925) (lf 1130494775330652172) (lf 4094074925) (lf 4094074925)) (node (lf 2056395) (lf 9127198728) (lf 2056395) (lf 2056395)) (node (lf 3457327) (lf 140753058463792) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1006706695) (lf 3285391) (lf 1006706695) (lf 1006706695)) (node (lf 1400995) (lf 864790094702608408) (lf 1400995) (lf 1400995)) (node (lf 57729259970569) (lf 1130538756467507222) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 135249460641806) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552868493) (lf 963877532842246168) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062944631225090188) (lf 864786796570329118) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027432081) (lf 1071947981182058534) (lf 14027432081) (lf 14027432081)) (node (lf 7852433461) (lf 17181229094) (lf 7852433461) (lf 7852433461))) (node (node (lf 12013707411) (lf 95662344003630) (lf 12013707411) (lf 12013707411)) (node (lf 12416508055) (lf 954875284074168396) (lf 12416508055) (lf 12416508055)) (node (lf 118211661586583) (lf 1130531063778312272) (lf 118211661586583) (lf 118211661586583)) (node (lf 3219847) (lf 7969876235535350530084) (lf 3219847) (lf 3219847))) (node (node (lf 14429642887) (lf 6420178585559972954128) (lf 14429642887) (lf 14429642887)) (node (lf 516127) (lf 698139315632504846) (lf 516127) (lf 516127)) (node (lf 193520556769360) (lf 9002749773083725561864) (lf 193520556769360) (lf 193520556769360)) (node (lf 3227973) (lf 8560226106682844512324) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355901063) (lf 3416479) (lf 13355901063) (lf 13355901063)) (node (lf 11745419399) (lf 6420178592157042720796) (lf 11745419399) (lf 11745419399)) (node (lf 59928820162629) (lf 16846028880) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742797) (lf 101165002326036) (lf 7315742797) (lf 7315742797))) (node (node (lf 2080514063) (lf 918820090991370268) (lf 2080514063) (lf 2080514063)) (node (lf 855780147877691534) (lf 954849988058873886) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1744981) (lf 138004547862576) (lf 1744981) (lf 1744981)) (node (lf 16577781975) (lf 108864805060676) (lf 16577781975) (lf 16577781975))) (node (node (lf 46732801187861) (lf 112163071557667) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526425) (lf 738675560167014408) (lf 12953526425) (lf 12953526425)) (node (lf 53332287348761) (lf 1130534363923857512) (lf 53332287348761) (lf 53332287348761)) (node (lf 3244301) (lf 8560118003799113007142) (lf 3244301) (lf 3244301))) (node (node (lf 10330573028832560988168) (lf 864786795630805008) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 581699) (lf 1130517865209397262) (lf 581699) (lf 581699)) (node (lf 1153045214430691536) (lf 8560117987306438590472) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3490125)))) (node (node (node (node (lf 1597575) (lf 3277145) (lf 1597575) (lf 1597575)) (node (lf 1269899) (lf 6420169582758764707864) (lf 1269899) (lf 1269899)) (node (lf 1026932878448541828) (lf 936833944576983060) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7852630117) (lf 78074720927756) (lf 7852630117) (lf 7852630117))) (node (node (lf 9597722763) (lf 810727102260609040) (lf 9597722763) (lf 9597722763)) (node (lf 7046897713) (lf 864790094971043868) (lf 7046897713) (lf 7046897713)) (node (lf 8707854109071898132620) (lf 828752501791981604) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407344877742) (lf 1153055654958497812) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 26939175854093) (lf 954870333990141982) (lf 26939175854093) (lf 26939175854093)) (node (lf 64324987412517) (lf 8265060173910305767468) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510330671253) (lf 936856485035114564) (lf 121510330671253) (lf 121510330671253)) (node (lf 17248887001) (lf 129756868477016) (lf 17248887001) (lf 17248887001))) (node (node (lf 7822230220957885309074) (lf 117660831105096) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564851) (lf 1130537656016338952) (lf 1564851) (lf 1564851)) (node (lf 1827037) (lf 6789068426640514777096) (lf 1827037) (lf 1827037)) (node (lf 3440927) (lf 140750642249776) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630683653) (lf 3195235) (lf 4630683653) (lf 4630683653)) (node (lf 10551816850382935736334) (lf 6420241640352802766872) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 40136939708425) (lf 828747553654112278) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986815079) (lf 8560262104693537964044) (lf 7986815079) (lf 7986815079))) (node (node (lf 81000834017453136398098436) (lf 774708756306296856) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 59926672416781) (lf 7896125283639350624284) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436448841) (lf 1130504672680280102) (lf 5436448841) (lf 5436448841)) (node (lf 140753327947984) (lf 118758262374436) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 79724123619464) (lf 918841537910636588) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702591025317) (lf 963875885453852724) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426781003799) (lf 1044943975603830854) (lf 65426781003799) (lf 65426781003799)) (node (lf 208914994790460) (lf 6789149506826970382372) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 87421443301511) (lf 864774701002719248) (lf 87421443301511) (lf 87421443301511)) (node (lf 499757) (lf 882790748511567884) (lf 499757) (lf 499757)) (node (lf 15101305037) (lf 114358336749576) (lf 15101305037) (lf 15101305037)) (node (lf 3277107) (lf 7969876246530466807864) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1543626759) (lf 3277173) (lf 1543626759) (lf 1543626759)) (node (lf 88255274414894044026257412) (lf 918839887301017624) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57730333745161) (lf 11141341222) (lf 57730333745161) (lf 57730333745161)) (node (lf 9076870068535266164902) (lf 1153012773601722382) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112711552966797) (lf 774708756574732316) (lf 112711552966797) (lf 112711552966797)) (node (lf 1433647) (lf 7895990176750040891422) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 101165472088112) (lf 5839167571) (lf 5839167571)) (node (lf 134706483601589) (lf 13959299120) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1220629) (lf 105565197197364) (lf 1220629) (lf 1220629)) (node (lf 16577257623) (lf 1008922877649223764) (lf 16577257623) (lf 16577257623)) (node (lf 135804116066455) (lf 1107999867945271376) (lf 135804116066455) (lf 135804116066455)) (node (lf 3318163) (lf 1153030367264423972) (lf 3318163) (lf 3318163))) (node (node (lf 31337759301653) (lf 7526983229984559317008) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564847) (lf 16845488142) (lf 1564847) (lf 1564847)) (node (lf 123710025179345) (lf 7231871349203642138632) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162439) (lf 1153051260133146692) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1677795335) (lf 3539325) (lf 1677795335) (lf 1677795335)) (node (lf 3825524773) (lf 7526983236581629083676) (lf 3825524773) (lf 3825524773)) (node (lf 12249124497688531386436) (lf 15570526312) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7315497005) (lf 127553281785876) (lf 7315497005) (lf 7315497005))) (node (node (lf 3154370575) (lf 963856087936163868) (lf 3154370575) (lf 3154370575)) (node (lf 1071961176664227982) (lf 7527055302971760164908) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327403610181) (lf 17181138992) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577781975) (lf 130855037943876) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108257235091) (lf 116561118134307) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953526453) (lf 85221278351368) (lf 12953526453) (lf 12953526453)) (node (lf 48933972287513) (lf 1071986464089030764) (lf 48933972287513) (lf 48933972287513)) (node (lf 3522833) (lf 1153029267886997542) (lf 3522833) (lf 3522833))) (node (node (lf 119307280507017) (lf 864790094165737488) (lf 119307280507017) (lf 119307280507017)) (node (lf 1630403) (lf 1130533258372415502) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 7969876220142187741192) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3457359))))) (node (node (node (node (node (lf 286725) (lf 3342675) (lf 286725) (lf 286725)) (node (lf 828746454143238280) (lf 918839886764146704) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 55531042086981) (lf 10403086356) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876131) (lf 8560181037701221892104) (lf 1876131) (lf 1876131))) (node (node (lf 79791760533807327459983364) (lf 3473791) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7046832167) (lf 864785696924467228) (lf 7046832167) (lf 7046832167)) (node (lf 114912724082829) (lf 16846274670) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676941) (lf 1153011674492731412) (lf 15906676941) (lf 15906676941))) (node (node (lf 96217938927759) (lf 878297595452440606) (lf 96217938927759) (lf 96217938927759)) (node (lf 3288702993) (lf 7822230229749414133804) (lf 3288702993) (lf 3288702993)) (node (lf 12544182333624451366932) (lf 936849887965347896) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 17249001689) (lf 118760544075846) (lf 17249001689) (lf 17249001689))) (node (node (lf 99516339658901) (lf 117660630409302) (lf 99516339658901) (lf 99516339658901)) (node (lf 499739) (lf 1130511267736879112) (lf 499739) (lf 499739)) (node (lf 119311441764505) (lf 7231754255613330292744) (lf 119311441764505) (lf 119311441764505)) (node (lf 3408153) (lf 8560262118987189125158) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1597587) (lf 3490139) (lf 1597587) (lf 1597587)) (node (lf 1279055281468424204) (lf 7822122132363240767512) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 6912925767) (lf 1071941933398343700) (lf 6912925767) (lf 6912925767)) (node (lf 15906709733) (lf 108861046964236) (lf 15906709733) (lf 15906709733))) (node (node (lf 1155085) (lf 79169669586960) (lf 1155085) (lf 1155085)) (node (lf 3154485291) (lf 8264952078723155656732) (lf 3154485291) (lf 3154485291)) (node (lf 5436399631) (lf 972867689868099620) (lf 5436399631) (lf 5436399631)) (node (lf 16040927441) (lf 135249997512726) (lf 16040927441) (lf 16040927441))) (node (node (lf 44533509398537) (lf 878297596391964716) (lf 44533509398537) (lf 44533509398537)) (node (lf 64324987297813) (lf 7822230230848925761582) (lf 64324987297813) (lf 64324987297813)) (node (lf 9002984002601856041108) (lf 1130531062973005892) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1153056760913526968) (lf 130857453863016) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 17044108140563) (lf 1008918473160097859) (lf 17044108140563) (lf 17044108140563)) (node (lf 1466523) (lf 1130481581190922252) (lf 1466523) (lf 1466523)) (node (lf 1827027) (lf 8559955857719852957704) (lf 1827027) (lf 1827027)) (node (lf 3326247) (lf 1062963868517138480) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000375941) (lf 3211625) (lf 10000375941) (lf 10000375941)) (node (lf 8191210140077751713934) (lf 7895981166252251250712) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 48933166964745) (lf 936833944711200790) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986798663) (lf 9529851918) (lf 7986798663) (lf 7986798663))) (node (node (lf 112710479093899) (lf 105563317362712) (lf 112710479093899) (lf 112710479093899)) (node (lf 90673421238059478307651596) (lf 864785697058684958) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6510223377) (lf 936839992360697894) (lf 6510223377) (lf 6510223377)) (node (lf 16443662547) (lf 11140464678) (lf 16443662547) (lf 16443662547))) (node (node (lf 114358941221000) (lf 1008900885470511148) (lf 114358941221000) (lf 114358941221000)) (node (lf 9002857885867424759972) (lf 7822338320538517733428) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748167) (lf 1130534361642156102) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105569) (lf 828752495148138532) (lf 2105569) (lf 2105569))) (node (node (lf 14429659287) (lf 6420169578360718196752) (lf 14429659287) (lf 14429659287)) (node (lf 12685058221) (lf 1130531059214909452) (lf 12685058221) (lf 12685058221)) (node (lf 1008927826794610844) (lf 17180983304) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3359035) (lf 7969930289725995352120) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10134560903) (lf 3277175) (lf 10134560903) (lf 10134560903)) (node (lf 1026919682631049378) (lf 954846689523990552) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15772262603) (lf 13153894427) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 1153040261392826382) (lf 7449976939) (lf 7449976939))) (node (node (lf 7527046286980775231620) (lf 878300893853155356) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 91276186993368266130636814) (lf 8264952079822667284510) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14430150867) (lf 138001997414448) (lf 14430150867) (lf 14430150867)) (node (lf 1103514964915290292) (lf 2097200) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 46731190509587) (lf 918833285130903604) (lf 46731190509587) (lf 46731190509587)) (node (lf 1107989974287171734) (lf 698134917183275016) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 9076798002144061472918) (lf 1071975468972752984) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3514795) (lf 882796790993518630) (lf 3514795) (lf 3514795))) (node (node (lf 31337759285257) (lf 6641602564839673528336) (lf 31337759285257) (lf 31337759285257)) (node (lf 1153027620231151800) (lf 137998239137806) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 141302345474257) (lf 972852292208689160) (lf 141302345474257) (lf 141302345474257)) (node (lf 3375433) (lf 1153040265150922822) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1138821) (lf 3473749) (lf 1138821) (lf 1138821)) (node (lf 972878684850667656) (lf 918813493921644560) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 97926681079912863791333380) (lf 1130494775867523092) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 1153035862943596552) (lf 1990891) (lf 1990891))) (node (node (lf 684626317392527492) (lf 702640711203520528) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3825606693) (lf 8264916049926136627228) (lf 3825606693) (lf 3825606693)) (node (lf 114912724033677) (lf 16846340214) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 7674728321559367811092) (lf 1957999) (lf 1957999))) (node (node (lf 711647915559436422) (lf 105563720015902) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1482931) (lf 954868685662224428) (lf 1482931) (lf 1482931)) (node (lf 119311307530389) (lf 1130531062167699512) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577667257) (lf 17181491270) (lf 16577667257) (lf 16577667257))) (node (node (lf 117110136316053) (lf 123158187999299) (lf 117110136316053) (lf 117110136316053)) (node (lf 417835) (lf 1130522262853320712) (lf 417835) (lf 417835)) (node (lf 15101272277) (lf 1152998479547695112) (lf 15101272277) (lf 15101272277)) (node (lf 3391773) (lf 882806686598234160) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409359877) (lf 3408225) (lf 1409359877) (lf 1409359877)) (node (lf 990895282651873428) (lf 6420178589958019465240) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 117661100425350) (lf 10403102742) (lf 117661100425350) (lf 117661100425350)) (node (lf 16443613413) (lf 129751768203276) (lf 16443613413) (lf 16443613413))) (node (node (lf 24740152582149) (lf 954842291477438480) (lf 24740152582149) (lf 24740152582149)) (node (lf 11745452171) (lf 963875883843239964) (lf 11745452171) (lf 11745452171)) (node (lf 7449665551) (lf 1071946881670430756) (lf 7449665551) (lf 7449665551)) (node (lf 17248919761) (lf 7969930271034297679894) (lf 17248919761) (lf 17248919761))) (node (node (lf 10035389090457605750796) (lf 105564660326444) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 101716973740197) (lf 954868685796442158) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106587207) (lf 1130534361507938372) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153055660596461752) (lf 17181802604) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 47830433718279) (lf 1008922877850550356) (lf 47830433718279) (lf 47830433718279)) (node (lf 2056347) (lf 738675560435449868) (lf 2056347) (lf 2056347)) (node (lf 1728715) (lf 7969669054559328321544) (lf 1728715) (lf 1728715)) (node (lf 3506477) (lf 1071975465952673840) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13221666949) (lf 3260781) (lf 13221666949) (lf 13221666949)) (node (lf 417827) (lf 7527055291976643887128) (lf 417827) (lf 417827)) (node (lf 44535120437257) (lf 1071941933532561430) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257863) (lf 118756785979406) (lf 15638257863) (lf 15638257863))) (node (node (lf 112709673787525) (lf 918817891968114712) (lf 112709673787525) (lf 112709673787525)) (node (lf 130303739076749) (lf 7895981169550786134046) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750363153) (lf 1130531060959739942) (lf 53331750363153) (lf 53331750363153)) (node (lf 7852679253) (lf 127554489745446) (lf 7852679253) (lf 7852679253))) (node (node (lf 5570207763) (lf 105564794544174) (lf 5570207763) (lf 5570207763)) (node (lf 9002857885867424645268) (lf 116561118134344) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415303) (lf 972891879123910736) (lf 135804250415303) (lf 135804250415303)) (node (lf 3162371) (lf 140748494602276) (lf 3162371) (lf 3162371))) (node (node (lf 10671546503) (lf 7822122127965194256400) (lf 10671546503) (lf 10671546503)) (node (lf 1564735) (lf 1130534357749841932) (lf 1564735) (lf 1564735)) (node (lf 123160269340830) (lf 7305649318299359805448) (lf 123160269340830) (lf 123160269340830)) (node (lf 3547567) (lf 8560181070686570725444) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208351879) (lf 3219847) (lf 11208351879) (lf 11208351879)) (node (lf 1368103) (lf 7896161310237346398232) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 13288824902) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 7969669061156398088212) (lf 16040943819) (lf 16040943819))) (node (node (lf 1140973579) (lf 107215269888028) (lf 1140973579) (lf 1140973579)) (node (lf 131403384971407) (lf 963875883977457694) (lf 131403384971407) (lf 131403384971407)) (node (lf 14430134419) (lf 127553751547952) (lf 14430134419) (lf 14430134419)) (node (lf 1684411689229664342) (lf 127555697705016) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 29138736029701) (lf 12886237256) (lf 29138736029701) (lf 29138736029701)) (node (lf 12953526453) (lf 1130484879457419272) (lf 12953526453) (lf 12953526453)) (node (lf 48934106603593) (lf 1062977065811017832) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227913) (lf 140748628820006) (lf 3227913) (lf 3227913))) (node (node (lf 10330428896601853558792) (lf 7822194185559232315408) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 140750441906360) (lf 1130511268139532302) (lf 140750441906360) (lf 140750441906360)) (node (lf 1153045214564942040) (lf 7231952413996934955016) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3391821) (lf 1153049061915164752) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1138823) (lf 3424599) (lf 1138823) (lf 1138823)) (node (lf 1286299) (lf 8265105194513416765456) (lf 1286299) (lf 1286299)) (node (lf 117111747289221) (lf 1130511268542185492) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315726437) (lf 1153051256106614792) (lf 7315726437) (lf 7315726437))) (node (node (lf 83572548509828) (lf 774698305241579536) (lf 83572548509828) (lf 83572548509828)) (node (lf 7046897701) (lf 7527055294175667142684) (lf 7046897701) (lf 7046897701)) (node (lf 8707854109071898132676) (lf 747687708499165220) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909359) (lf 8560226080294565445652) (lf 909359) (lf 909359))) (node (node (lf 783713206178758790) (lf 918821190502998046) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1990835) (lf 963864884029227052) (lf 1990835) (lf 1990835)) (node (lf 134704738771141) (lf 1130538758749208632) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443580633) (lf 135253889826896) (lf 16443580633) (lf 16443580633))) (node (node (lf 117110136283269) (lf 116553870278723) (lf 117110136283269) (lf 117110136283269)) (node (lf 1548459) (lf 1130533257969762312) (lf 1548459) (lf 1548459)) (node (lf 1008925627905638552) (lf 8559928836122088685576) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3522845) (lf 891820483057057840) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 2483134469) (lf 2483134469)) (node (lf 1288046537603203086) (lf 7526983234382605828120) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 44535120453701) (lf 1130494776001740822) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547813) (lf 1153029266142167052) (lf 16443547813) (lf 16443547813))) (node (node (lf 42333143932933) (lf 702645109250031640) (lf 42333143932933) (lf 42333143932933)) (node (lf 59926403964941) (lf 963856087936204828) (lf 59926403964941) (lf 59926403964941)) (node (lf 1504262754050555918) (lf 91269867372582) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 130857723298000) (lf 101166076067876) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 114908697059469) (lf 107213927022636) (lf 114908697059469) (lf 114908697059469)) (node (lf 103916265447589) (lf 105565196451892) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426915254295) (lf 1130517868967493702) (lf 65426915254295) (lf 65426915254295)) (node (lf 208914994790460) (lf 17181868148) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 87421443301523) (lf 6346364587667236257808) (lf 87421443301523) (lf 87421443301523)) (node (lf 4094074909) (lf 85221546786828) (lf 4094074909) (lf 4094074909)) (node (lf 1663131) (lf 101164197019656) (lf 1663131) (lf 1663131)) (node (lf 3506479) (lf 140753461166128) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1543577607) (lf 3482023) (lf 1543577607) (lf 1543577607)) (node (lf 1466531) (lf 7896017195049270280216) (lf 1466531) (lf 1466531)) (node (lf 57730333810761) (lf 11006148635) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577781959) (lf 17181032462) (lf 16577781959) (lf 16577781959))) (node (node (lf 95118293049477) (lf 1008913529116033048) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062952877763674252) (lf 783713201413275678) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15101206673) (lf 1130534359494672422) (lf 15101206673) (lf 15101206673)) (node (lf 13724904574675183108148) (lf 12348489776) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 14161191059) (lf 954858784151855150) (lf 14161191059) (lf 14161191059)) (node (lf 16577405095) (lf 963882483328925772) (lf 16577405095) (lf 16577405095)) (node (lf 135804116164759) (lf 1062963871671484496) (lf 135804116164759) (lf 135804116164759)) (node (lf 3260675) (lf 8560172045895129923620) (lf 3260675) (lf 3260675))) (node (node (lf 7895918115861830975622) (lf 6641539514444890226704) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1581247) (lf 698140415144149006) (lf 1581247) (lf 1581247)) (node (lf 23623114840) (lf 1153011673687425032) (lf 23623114840) (lf 23623114840)) (node (lf 3260741) (lf 1153035866970128452) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13356032135) (lf 3441021) (lf 13356032135) (lf 13356032135)) (node (lf 15503581351) (lf 6641539521041959993372) (lf 15503581351) (lf 15503581351)) (node (lf 44535388872717) (lf 14496235547) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742765) (lf 107762072190996) (lf 7315742765) (lf 7315742765))) (node (node (lf 3154255887) (lf 918841536836894748) (lf 3154255887) (lf 3154255887)) (node (lf 1071961176664260774) (lf 7896125284738862252062) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327403610195) (lf 130852286480432) (lf 64327403610195) (lf 64327403610195)) (node (lf 2023655) (lf 114362363281476) (lf 2023655) (lf 2023655))) (node (node (lf 83418980840614172431630340) (lf 112163072270412) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1581241) (lf 1130493675550572552) (lf 1581241) (lf 1581241)) (node (lf 48934106505241) (lf 1130537662458789992) (lf 48934106505241) (lf 48934106505241)) (node (lf 3293453) (lf 1153022670817132582) (lf 3293453) (lf 3293453))) (node (node (lf 10330573028832560971784) (lf 783705504831881232) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 614467) (lf 1130522263255973902) (lf 614467) (lf 614467)) (node (lf 843877) (lf 1153022668803866632) (lf 843877) (lf 843877)) (lf 3539277)))) (node (node (node (node (lf 1204363) (lf 3359067) (lf 1204363) (lf 1204363)) (node (lf 1286173) (lf 6641530511643681980440) (lf 1286173) (lf 1286173)) (node (lf 1026937276495052932) (lf 972862741596012564) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315693637) (lf 81373255860236) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624254603) (lf 105562780229648) (lf 13624254603) (lf 13624254603)) (node (lf 7046832137) (lf 810733699665920028) (lf 7046832137) (lf 7046832137)) (node (lf 8707854107422429315212) (lf 1130504672546062372) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040960233) (lf 101165136543766) (lf 16040960233) (lf 16040960233))) (node (node (lf 26939175854089) (lf 963857187447791646) (lf 26939175854089) (lf 26939175854089)) (node (lf 64324987412501) (lf 7896161321232462676012) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704470204565) (lf 1130517868833275972) (lf 134704470204565) (lf 134704470204565)) (node (lf 17248886969) (lf 130856380121176) (lf 17248886969) (lf 17248886969))) (node (node (lf 7822230218758660702340) (lf 123158389325896) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564843) (lf 1130538755527983112) (lf 1564843) (lf 1564843)) (node (lf 1810643) (lf 7231790284410349322248) (lf 1810643) (lf 1810643)) (node (lf 3473695) (lf 936857579513495600) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9463472261) (lf 3260771) (lf 9463472261) (lf 9463472261)) (node (lf 855771350710796430) (lf 864785696656031768) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 48933703852103) (lf 1130504671606538262) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047274567) (lf 8707836057283482812428) (lf 7047274567) (lf 7047274567))) (node (node (lf 86321394720907) (lf 774702703288090648) (lf 86321394720907) (lf 86321394720907)) (node (lf 59926403915789) (lf 7896161312436369653788) (lf 59926403915789) (lf 59926403915789)) (node (lf 6510223437) (lf 882796796832153638) (lf 6510223437) (lf 6510223437)) (node (lf 1990771) (lf 127554355527716) (lf 1990771) (lf 1990771))) (node (node (lf 936828446616682632) (lf 954857684640227372) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 103915996881045) (lf 1008911881727639604) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426780905495) (lf 1130531063107223622) (lf 65426780905495) (lf 65426780905495)) (node (lf 25636552814) (lf 7969741127546529169444) (lf 25636552814) (lf 25636552814))) (node (node (lf 10671562903) (lf 684626313029550096) (lf 10671562903) (lf 10671562903)) (node (lf 499741) (lf 891797947766325260) (lf 499741) (lf 499741)) (node (lf 15101304989) (lf 118756383326216) (lf 15101304989) (lf 15101304989)) (node (lf 3391797) (lf 8560172056890246201400) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2617368583) (lf 3309941) (lf 2617368583) (lf 2617368583)) (node (lf 99517413499013) (lf 954868684320047128) (lf 99517413499013) (lf 99517413499013)) (node (lf 99135754527527676485877828) (lf 16845684774) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1908841) (lf 972855590743572494) (lf 1908841) (lf 1908841))) (node (node (lf 6346382602072256233604) (lf 774704902311346204) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941189316623) (lf 864790095105261598) (lf 26941189316623) (lf 26941189316623)) (node (lf 7718215763) (lf 138001057775664) (lf 7718215763) (lf 7718215763)) (node (lf 16443547861) (lf 14496235568) (lf 16443547861) (lf 16443547861))) (node (node (lf 15944596496403) (lf 105565196410932) (lf 15944596496403) (lf 15944596496403)) (node (lf 855785096216887446) (lf 1008923977160851542) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 9076798002144061571270) (lf 140751448268880) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326211) (lf 8560262117887677497380) (lf 3326211) (lf 3326211))) (node (node (lf 48929945346069) (lf 7822131135164449013776) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564831) (lf 738675560569667598) (lf 1564831) (lf 1564831)) (node (lf 141302345490649) (lf 8560036922513145774088) (lf 141302345490649) (lf 141302345490649)) (node (lf 3211591) (lf 7969930297422576746566) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1677860873) (lf 3359103) (lf 1677860873) (lf 1677860873)) (node (lf 2617548809) (lf 7822131141761518780444) (lf 2617548809) (lf 2617548809)) (node (lf 12248998395249496195084) (lf 16846225512) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 13429720636300764741676) (lf 134150351650836) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 87420906365067) (lf 1008892084880957468) (lf 87420906365067) (lf 87420906365067)) (node (lf 8781505959233624260750) (lf 8264925065921484406828) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972254741) (lf 882806692436803640) (lf 48933972254741) (lf 48933972254741)) (node (lf 17249001717) (lf 134153572876356) (lf 17249001717) (lf 17249001717))) (node (node (lf 99516339626131) (lf 116561118781524) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416622745) (lf 137997836484616) (lf 12416622745) (lf 12416622745)) (node (lf 53332287234073) (lf 1130534364192292972) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195157) (lf 7674737338654227218470) (lf 3195157) (lf 3195157))) (node (node (lf 119309428007063) (lf 7527082309176361648144) (lf 119309428007063) (lf 119309428007063)) (node (lf 1663171) (lf 1071941932995690510) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 8560172030501967134728) (lf 1892581) (lf 1892581)) (lf 3539279))))) (node (node (node (node (node (lf 286739) (lf 3375445) (lf 286739) (lf 286739)) (node (lf 972861642219094152) (lf 954868683783176208) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 46734412128261) (lf 16845537300) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925351) (lf 1153030365385375752) (lf 1925351) (lf 1925351))) (node (node (lf 84122371432583) (lf 3506559) (lf 84122371432583) (lf 84122371432583)) (node (lf 3825524745) (lf 774704902646890524) (lf 3825524745) (lf 3825524745)) (node (lf 130305886871749) (lf 16375513115) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906676909) (lf 140747420860436) (lf 15906676909) (lf 15906676909))) (node (node (lf 96217938911371) (lf 810734798842003486) (lf 96217938911371) (lf 96217938911371)) (node (lf 1369121227842879504) (lf 8264952087519248678956) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12544308436063486623764) (lf 1130517868027969592) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 17249001657) (lf 127556637229126) (lf 17249001657) (lf 17249001657))) (node (node (lf 117108525703317) (lf 117660629778499) (lf 117108525703317) (lf 117108525703317)) (node (lf 516147) (lf 891797947497889800) (lf 516147) (lf 516147)) (node (lf 15101272279) (lf 7305541231908302716936) (lf 15101272279) (lf 15101272279)) (node (lf 3424537) (lf 8781623047872106397734) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7158066364012550996100) (lf 3539291) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103914386137229) (lf 7895909108658213191704) (lf 103914386137229) (lf 103914386137229)) (node (lf 5839052807) (lf 1130534358286712852) (lf 5839052807) (lf 5839052807)) (node (lf 16443580645) (lf 114358605185036) (lf 16443580645) (lf 16443580645))) (node (node (lf 42332338626571) (lf 107212047974416) (lf 42332338626571) (lf 42332338626571)) (node (lf 11745468587) (lf 105563585839132) (lf 11745468587) (lf 11745468587)) (node (lf 7449747471) (lf 1044925283906158628) (lf 7449747471) (lf 7449747471)) (node (lf 17248936145) (lf 17181098006) (lf 17248936145) (lf 17248936145))) (node (node (lf 10035244958226898321416) (lf 810742501865848876) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 93089501971846011145191444) (lf 7896017207143898185774) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9003002017000365523092) (lf 1062957274601717828) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153056760913395896) (lf 135255500439656) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 47830433718291) (lf 1008918479804039244) (lf 47830433718291) (lf 47830433718291)) (node (lf 2056371) (lf 698139315498287116) (lf 2056371) (lf 2056371)) (node (lf 1827019) (lf 82472499068936) (lf 1827019) (lf 1827019)) (node (lf 3457321) (lf 140751447654448) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11074117765) (lf 3309929) (lf 11074117765) (lf 11074117765)) (node (lf 303139) (lf 6641611576436974796824) (lf 303139) (lf 303139)) (node (lf 57729259986953) (lf 1130522263792844822) (lf 57729259986953) (lf 57729259986953)) (node (lf 6912794663) (lf 107761669537806) (lf 6912794663) (lf 6912794663))) (node (node (lf 112711552835723) (lf 107215269855256) (lf 112711552835723) (lf 112711552835723)) (node (lf 90673421238059478307602444) (lf 774706002158518302) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 53331750395977) (lf 1130517866820010022) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880275) (lf 101166210285606) (lf 16577880275) (lf 16577880275))) (node (node (lf 1204243) (lf 1008900880973979692) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759956) (lf 7896125296833490157620) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748119) (lf 1098987171132375110) (lf 119311441748119) (lf 119311441748119)) (node (lf 2105537) (lf 972867685371478052) (lf 2105537) (lf 2105537))) (node (node (lf 10671546515) (lf 6641530507245635469328) (lf 10671546515) (lf 10671546515)) (node (lf 12685058205) (lf 1062934733606715404) (lf 12685058205) (lf 12685058205)) (node (lf 15101321431) (lf 6125057697579801018376) (lf 15101321431) (lf 15101321431)) (node (lf 3391803) (lf 8560262128882793775160) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208302727) (lf 3342711) (lf 11208302727) (lf 11208302727)) (node (lf 1026915284114751620) (lf 963853888912949272) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13758980235) (lf 13154607172) (lf 13758980235) (lf 13758980235)) (node (lf 7449960523) (lf 82473304375316) (lf 7449960523) (lf 7449960523))) (node (node (lf 7527046286980976582788) (lf 105563585536028) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 91277957943850287122169870) (lf 105563720056862) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16309199059) (lf 114359611818032) (lf 16309199059) (lf 16309199059)) (node (lf 2023543) (lf 107764488110136) (lf 2023543) (lf 2023543))) (node (node (lf 15944596496389) (lf 963869282075697204) (lf 15944596496389) (lf 15944596496389)) (node (lf 1107989973884518550) (lf 1130480481410842632) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 9076798001593970114710) (lf 1130537661385048152) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3547567) (lf 972868784883105830) (lf 3547567) (lf 3547567))) (node (node (lf 48929945329673) (lf 864785696119160848) (lf 48929945329673) (lf 48929945329673)) (node (lf 1153027620231151800) (lf 828747553117241358) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 141302345441489) (lf 1044909887320358920) (lf 141302345441489) (lf 141302345441489)) (node (lf 3408201) (lf 1153049061244076102) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1204357) (lf 3539285) (lf 1204357) (lf 1204357)) (node (lf 972878684850651272) (lf 954842291477479440) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 97926681115941660810297348) (lf 137998641790996) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925315) (lf 8560262102494514708488) (lf 1925315) (lf 1925315))) (node (node (lf 79174032212100) (lf 878287698908119056) (lf 79174032212100) (lf 79174032212100)) (node (lf 3288637449) (lf 6641611578635998052380) (lf 3288637449) (lf 3288637449)) (node (lf 121510062301325) (lf 2097179) (lf 121510062301325) (lf 121510062301325)) (node (lf 909419) (lf 8560172037099036901396) (lf 909419) (lf 909419))) (node (node (lf 783705509597364358) (lf 107215269904414) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12148170899) (lf 963875884916981804) (lf 12148170899) (lf 12148170899)) (node (lf 134704470319301) (lf 1071957876786708536) (lf 134704470319301) (lf 134704470319301)) (node (lf 17248985321) (lf 118761215164496) (lf 17248985321) (lf 17248985321))) (node (node (lf 99516339626117) (lf 123158390112352) (lf 99516339626117) (lf 99516339626117)) (node (lf 11584834534455200006170) (lf 1044920334828765192) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 123709622493337) (lf 78074452492296) (lf 123709622493337) (lf 123709622493337)) (node (lf 3440925) (lf 972878680487821360) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483101701) (lf 3440993) (lf 2483101701) (lf 2483101701)) (node (lf 990895282651873420) (lf 6641539518842936737816) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 126457193447558) (lf 16845553686) (lf 126457193447558) (lf 126457193447558)) (node (lf 15906676933) (lf 135249326424076) (lf 15906676933) (lf 15906676933))) (node (node (lf 24740957921293) (lf 963849490866397200) (lf 24740957921293) (lf 24740957921293)) (node (lf 15772016811) (lf 1008911880117026844) (lf 15772016811) (lf 15772016811)) (node (lf 1504262754050588742) (lf 1130537657895387172) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 17248886993) (lf 1153040261929697302) (lf 17248886993) (lf 17248886993))) (node (node (lf 10035389090457605750792) (lf 105564659540012) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 101716973740181) (lf 963875885051199534) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106587159) (lf 1130537660042870852) (lf 48934106587159) (lf 48934106587159)) (node (lf 2056435) (lf 135255903092846) (lf 2056435) (lf 2056435))) (node (node (lf 47830836371475) (lf 1008923977362178134) (lf 47830836371475) (lf 47830836371475)) (node (lf 9224227824150015983770) (lf 1130493675819008012) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056403) (lf 90169080578056) (lf 2056403) (lf 2056403)) (node (lf 3359023) (lf 140751984590896) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221798021) (lf 3309933) (lf 13221798021) (lf 13221798021)) (node (lf 1351843) (lf 7822203197156533583896) (lf 1351843) (lf 1351843)) (node (lf 57730333745221) (lf 1130534358420930582) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257831) (lf 127552879132686) (lf 15638257831) (lf 15638257831))) (node (node (lf 95118293082253) (lf 954846689523949592) (lf 95118293082253) (lf 95118293082253)) (node (lf 846771849111306380) (lf 8264916051025648255006) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15101206733) (lf 1062940781927301158) (lf 15101206733) (lf 15101206733)) (node (lf 7852679221) (lf 134151559610406) (lf 7852679221) (lf 7852679221))) (node (node (lf 5570224147) (lf 105564793757742) (lf 5570224147) (lf 5570224147)) (node (lf 12416606375) (lf 117660629778504) (lf 12416606375) (lf 12416606375)) (node (lf 119311441649815) (lf 1130522267685158992) (lf 119311441649815) (lf 119311441649815)) (node (lf 3187075) (lf 8560118002699601379364) (lf 3187075) (lf 3187075))) (node (node (lf 118208171532423) (lf 7895909104260166680592) (lf 118208171532423) (lf 118208171532423)) (node (lf 4228243487) (lf 1098963530625744908) (lf 4228243487) (lf 4228243487)) (node (lf 1843297) (lf 7969732104954111623176) (lf 1843297) (lf 1843297)) (node (lf 3178821) (lf 1153030369411907652) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13355835527) (lf 3375485) (lf 13355835527) (lf 13355835527)) (node (lf 6912532487) (lf 8265096191712208519192) (lf 6912532487) (lf 6912532487)) (node (lf 59928551710789) (lf 16845946950) (lf 59928551710789) (lf 59928551710789)) (node (lf 9224444023324234301610) (lf 90169885884436) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1140973575) (lf 85766739353628) (lf 1140973575) (lf 1140973575)) (node (lf 131404458746023) (lf 1008911880251244574) (lf 131404458746023) (lf 131404458746023)) (node (lf 16309182611) (lf 138004279394352) (lf 16309182611) (lf 16309182611)) (node (lf 16577880279) (lf 135252279214136) (lf 16577880279) (lf 16577880279))) (node (node (lf 46732801155093) (lf 12885491779) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622745) (lf 10402988040) (lf 12416622745) (lf 12416622745)) (node (lf 48934106603545) (lf 1130533264412213352) (lf 48934106603545) (lf 48934106603545)) (node (lf 3326217) (lf 7231952430489609371686) (lf 3326217) (lf 3326217))) (node (node (lf 10330573011789929414664) (lf 7895981161854204739600) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1597507) (lf 1130512367651176462) (lf 1597507) (lf 1597507)) (node (lf 1153045214564942032) (lf 7305739390291907379208) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3440973) (lf 8707908156658962727000) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1204359) (lf 3473751) (lf 1204359) (lf 1204359)) (node (lf 1302683) (lf 5829873772398985314328) (lf 1302683) (lf 1302683)) (node (lf 1026937276964839618) (lf 891797948303196180) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7852597349) (lf 1153052355618258952) (lf 7852597349) (lf 7852597349))) (node (node (lf 1006739467) (lf 878296495001272336) (lf 1006739467) (lf 1006739467)) (node (lf 7046733833) (lf 7822203199355556839452) (lf 7046733833) (lf 7046733833)) (node (lf 8117504253868195217548) (lf 90170355744804) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943791) (lf 1153035863748902932) (lf 16040943791) (lf 16040943791))) (node (node (lf 1187857) (lf 918841536971112478) (lf 1187857) (lf 1187857)) (node (lf 16308920467) (lf 7822338316140471222316) (lf 16308920467) (lf 16308920467)) (node (lf 119311307415701) (lf 891820488761327684) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443580601) (lf 17181573200) (lf 16443580601) (lf 16443580601))) (node (node (lf 6641530511650192507012) (lf 116561319460936) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1548443) (lf 1071941932593037320) (lf 1548443) (lf 1548443)) (node (lf 680011) (lf 5534689829625983565832) (lf 680011) (lf 680011)) (node (lf 3359007) (lf 972885277557686320) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630618117) (lf 3539297) (lf 4630618117) (lf 4630618117)) (node (lf 1288063580369010710) (lf 7822131139562495524888) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 48933166964805) (lf 85222217875478) (lf 48933166964805) (lf 48933166964805)) (node (lf 15369543845) (lf 7969930265536739541004) (lf 15369543845) (lf 15369543845))) (node (node (lf 42334217805837) (lf 878287699444989976) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055082509) (lf 1008892084880998428) (lf 26941055082509) (lf 26941055082509)) (node (lf 1504262753647902734) (lf 137999849750566) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 140753462198480) (lf 108862657576996) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 114908697059465) (lf 918828887084204067) (lf 114908697059465) (lf 114908697059465)) (node (lf 103916265447573) (lf 918839889180065844) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426781003847) (lf 972886381565771846) (lf 65426781003847) (lf 65426781003847)) (node (lf 25502318652) (lf 17181884534) (lf 25502318652) (lf 25502318652))) (node (node (lf 10268893331) (lf 6420151563962208682000) (lf 10268893331) (lf 10268893331)) (node (lf 499765) (lf 137998104920076) (lf 499765) (lf 499765)) (node (lf 9224371956932425629850) (lf 107761266884616) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3244337) (lf 140753998102576) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2617319431) (lf 3178869) (lf 2617319431) (lf 2617319431)) (node (lf 1351717) (lf 8264952076524132401176) (lf 1351717) (lf 1351717)) (node (lf 48933703852041) (lf 11007123492) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781927) (lf 7969732108252646506510) (lf 16577781927) (lf 16577781927))) (node (node (lf 112710479093893) (lf 711654507528044572) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707709974640019669132) (lf 7527055295275178770462) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123159329734800) (lf 1098969578946330662) (lf 123159329734800) (lf 123159329734800)) (node (lf 16443662549) (lf 13153894448) (lf 16443662549) (lf 16443662549))) (node (node (lf 14161207443) (lf 963865983540813870) (lf 14161207443) (lf 14161207443)) (node (lf 12013854871) (lf 1008918479602712652) (lf 12013854871) (lf 12013854871)) (node (lf 135804653068487) (lf 1071971070926241872) (lf 135804653068487) (lf 135804653068487)) (node (lf 3285391) (lf 1153029267752779812) (lf 3285391) (lf 3285391))) (node (node (lf 1253401) (lf 864777999537651728) (lf 1253401) (lf 1253401)) (node (lf 12953575599) (lf 1130485979371716622) (lf 12953575599) (lf 12953575599)) (node (lf 23623114832) (lf 747672308155727880) (lf 23623114832) (lf 23623114832)) (node (lf 3293509) (lf 8560262135479863541828) (lf 3293509) (lf 3293509)))) (node (node (node (lf 7305658333200028598407) (lf 3473789) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1035923583015338118) (lf 864778000342958108) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928820162573) (lf 14496784472) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315693645) (lf 108861583835156) (lf 7315693645) (lf 7315693645))) (node (node (lf 2080497675) (lf 954848888547205148) (lf 2080497675) (lf 2080497675)) (node (lf 1071952929991475342) (lf 8265096195010743402526) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327135158341) (lf 138004682096688) (lf 64327135158341) (lf 64327135158341)) (node (lf 2023639) (lf 118760409858116) (lf 2023639) (lf 2023639))) (node (node (lf 86321931657363) (lf 112163071557699) (lf 86321931657363) (lf 86321931657363)) (node (lf 1515673) (lf 747682759421771784) (lf 1515673) (lf 1515673)) (node (lf 53332287332425) (lf 1130538761970434152) (lf 53332287332425) (lf 53332287332425)) (node (lf 3408145) (lf 7969876236634862157862) (lf 3408145) (lf 3408145))) (node (node (lf 84122774184073) (lf 7822203192758487072784) (lf 84122774184073) (lf 84122774184073)) (node (lf 680003) (lf 1044920335231418382) (lf 680003) (lf 680003)) (node (lf 942183) (lf 7305793433487435923464) (lf 942183) (lf 942183)) (lf 3359055)))) (node (node (node (node (lf 1335435) (lf 3391835) (lf 1335435) (lf 1335435)) (node (lf 10478020865789331144716) (lf 864776900562878488) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8412670172895966150788) (lf 1130522263658627092) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564549) (lf 82472767504396) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476787339) (lf 105564056190992) (lf 11476787339) (lf 11476787339)) (node (lf 7046897673) (lf 7527082315773431414812) (lf 7046897673) (lf 7046897673)) (node (lf 8707854109071898083468) (lf 882795697320525860) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17248936173) (lf 108861718052886) (lf 17248936173) (lf 17248936173))) (node (node (lf 44533509398543) (lf 1008893184392585246) (lf 44533509398543) (lf 44533509398543)) (node (lf 31339638464533) (lf 864790096179003438) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834406084) (lf 972885282054144068) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17248755897) (lf 135254426697816) (lf 17248755897) (lf 17248755897))) (node (node (lf 7822230220957683957892) (lf 954875276826345539) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564827) (lf 140747891343368) (lf 1564827) (lf 1564827)) (node (lf 1810635) (lf 7305577260705321746440) (lf 1810635) (lf 1810635)) (node (lf 3490079) (lf 972886377069330480) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000343173) (lf 3309923) (lf 10000343173) (lf 10000343173)) (node (lf 999886538786652302) (lf 774702703623634968) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 57729796874311) (lf 1130511268676403222) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274535) (lf 1153040261258608652) (lf 7047274535) (lf 7047274535))) (node (node (lf 95117487743115) (lf 810731500307120152) (lf 95117487743115) (lf 95117487743115)) (node (lf 90671650296583557193433100) (lf 8265096193911231774748) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5436448785) (lf 1130511269750145062) (lf 5436448785) (lf 5436448785)) (node (lf 7986913395) (lf 129753378816036) (lf 7986913395) (lf 7986913395))) (node (node (lf 936828446616682632) (lf 954870334929666092) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134702859460773) (lf 918833285130944564) (lf 134702859460773) (lf 134702859460773)) (node (lf 12618104419557713788998) (lf 1062958374113345606) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 25636552766) (lf 8560036937906308562980) (lf 25636552766) (lf 25636552766))) (node (node (lf 118208171548823) (lf 7526956208386795044880) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953559221) (lf 936833944040112140) (lf 12953559221) (lf 12953559221)) (node (lf 14832804045) (lf 127552476479496) (lf 14832804045) (lf 14832804045)) (node (lf 3424565) (lf 7674737348549831868472) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4764852231) (lf 3162487) (lf 4764852231) (lf 4764852231)) (node (lf 125906229502117) (lf 963875883574804504) (lf 125906229502117) (lf 125906229502117)) (node (lf 99135164195684672269221896) (lf 1269808) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1621353597059760200) (lf 140747018207246) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7526974222789667537028) (lf 878296495806578716) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 61026184060967) (lf 810734799177547806) (lf 61026184060967) (lf 61026184060967)) (node (lf 7718232147) (lf 107762541953072) (lf 7718232147) (lf 7718232147)) (node (lf 16443547829) (lf 15570108464) (lf 16443547829) (lf 16443547829))) (node (node (lf 29138736029715) (lf 107215270084660) (lf 29138736029715) (lf 29138736029715)) (node (lf 1107989974287270054) (lf 954875276826345544) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 8191327264458147414166) (lf 140754334384208) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3416479) (lf 8781623046772594769956) (lf 3416479) (lf 3416479))) (node (node (lf 31337759301641) (lf 7895918111459421437968) (lf 31337759301641) (lf 31337759301641)) (node (lf 12819226783) (lf 747682759824424974) (lf 12819226783) (lf 12819226783)) (node (lf 141302345490641) (lf 1153012773199069192) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260743) (lf 8560226107782356140102) (lf 3260743) (lf 3260743)))) (node (node (node (lf 40133852274697) (lf 3383707) (lf 40133852274697) (lf 40133852274697)) (node (lf 7046750245) (lf 7895918118056491204636) (lf 7046750245) (lf 7046750245)) (node (lf 12249124497688531386380) (lf 15838961772) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15906726093) (lf 135249863294996) (lf 15906726093) (lf 15906726093))) (node (node (lf 96216999387275) (lf 774708756708950046) (lf 96216999387275) (lf 96216999387275)) (node (lf 3288719405) (lf 864790096044785708) (lf 3288719405) (lf 3288719405)) (node (lf 64327403610133) (lf 1130511270958104632) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577896681) (lf 135253084520516) (lf 16577896681) (lf 16577896681))) (node (node (lf 117108525670547) (lf 116561118134339) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953526425) (lf 828747552714588168) (lf 12953526425) (lf 12953526425)) (node (lf 12691760790363645214744) (lf 1099009161364930670) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3277077) (lf 1153030367398641702) (lf 3277077) (lf 3277077))) (node (node (lf 101715094446217) (lf 7822230214356251344912) (lf 101715094446217) (lf 101715094446217)) (node (lf 1728707) (lf 1130534357884059662) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 1153029265873731592) (lf 1925349) (lf 1925349)) (lf 3195219))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391829) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 972878684850667668) (lf 963875883037933584) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 97926681115943860034904130) (lf 1130493676355878932) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990887) (lf 7969930263337716285448) (lf 1990887) (lf 1990887))) (node (node (lf 84122371432581) (lf 13086818339) (lf 84122371432581) (lf 84122371432581)) (node (lf 7046897703) (lf 7527046286976412385308) (lf 7046897703) (lf 7046897703)) (node (lf 121510062301381) (lf 16846323828) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906480301) (lf 7969822183543728963604) (lf 15906480301) (lf 15906480301))) (node (node (lf 96217938911367) (lf 105563719753758) (lf 96217938911367) (lf 96217938911367)) (node (lf 1466419) (lf 105564659580972) (lf 1466419) (lf 1466419)) (node (lf 12544308434414017740820) (lf 1130522266074546232) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16577798361) (lf 129755660517446) (lf 16577798361) (lf 16577798361))) (node (node (lf 99516071190661) (lf 117660831973462) (lf 99516071190661) (lf 99516071190661)) (node (lf 516139) (lf 1130512367248523272) (lf 516139) (lf 516139)) (node (lf 123709622509721) (lf 7969624018563054534664) (lf 123709622509721) (lf 123709622509721)) (node (lf 3490073) (lf 1153040263003439142) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (node (lf 846763051944411276) (lf 8264843990133075312664) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 98531217821732469624815622) (lf 1098963531162615828) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241477) (lf 118756651761676) (lf 15638241477) (lf 15638241477))) (node (node (lf 24740957888523) (lf 918813493921603600) (lf 24740957888523) (lf 24740957888523)) (node (lf 11611234443) (lf 918839887569453084) (lf 11611234443) (lf 11611234443)) (node (lf 7449698375) (lf 1062939682415673380) (lf 7449698375) (lf 7449698375)) (node (lf 17248919785) (lf 936831191234248726) (lf 17248919785) (lf 17248919785))) (node (node (lf 10035389073414974177288) (lf 810742495423397932) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 93091568025196665124454420) (lf 105564793798702) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9003002018649834291348) (lf 1130533261996294212) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1108019664322756792) (lf 17181769832) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 17044108140551) (lf 963886874261880899) (lf 17044108140551) (lf 17044108140551)) (node (lf 1400987) (lf 10403020812) (lf 1400987) (lf 1400987)) (node (lf 2056415) (lf 6789077433839769534472) (lf 2056415) (lf 2056415)) (node (lf 3391789) (lf 1044953867785797680) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221601413) (lf 3178861) (lf 13221601413) (lf 13221601413)) (node (lf 319523) (lf 864786796167675928) (lf 319523) (lf 319523)) (node (lf 48933703852101) (lf 1044920335768289302) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040927463) (lf 108861181181966) (lf 16040927463) (lf 16040927463))) (node (node (lf 86321394720901) (lf 83567716098072) (lf 86321394720901) (lf 86321394720901)) (node (lf 103915460010125) (lf 7527046288075924013086) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388905489) (lf 1130522264866586662) (lf 44535388905489) (lf 44535388905489)) (node (lf 9224480056519836713138) (lf 114360350015526) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1543675923) (lf 1008913530458210348) (lf 1543675923) (lf 1543675923)) (node (lf 9002839869819446395028) (lf 8265096207105371308084) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110881991) (lf 1130537660177088582) (lf 122610110881991) (lf 122610110881991)) (node (lf 17248821441) (lf 1044925280483147812) (lf 17248821441) (lf 17248821441))) (node (node (lf 118208171532435) (lf 864776900026007568) (lf 118208171532435) (lf 118208171532435)) (node (lf 12684992669) (lf 1130533258238197772) (lf 12684992669) (lf 12684992669)) (node (lf 15101321375) (lf 738665108900970504) (lf 15101321375) (lf 15101321375)) (node (lf 3522875) (lf 7674737355146901635140) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13355786375) (lf 3449251) (lf 13355786375) (lf 13355786375)) (node (lf 1026919682161262724) (lf 7822338305145354944536) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15772246155) (lf 16845930564) (lf 15772246155) (lf 15772246155)) (node (lf 16040960235) (lf 6789077440436839301140) (lf 16040960235) (lf 16040960235))) (node (node (lf 1171471) (lf 105564056289308) (lf 1171471) (lf 1171471)) (node (lf 91277957943850287122137102) (lf 918839887703670814) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14295916691) (lf 138002668585008) (lf 14295916691) (lf 14295916691)) (node (lf 7986896983) (lf 108863999754296) (lf 7986896983) (lf 7986896983))) (node (node (lf 29139004497941) (lf 1008905279020490804) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515577) (lf 698136016694919176) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 140751985139800) (lf 1777753) (lf 1777753)) (node (lf 3178761) (lf 1044926379994775590) (lf 3178761) (lf 3178761))) (node (node (lf 48932092846101) (lf 774698305577123856) (lf 48932092846101) (lf 48932092846101)) (node (lf 140750441922748) (lf 1130504671069667342) (lf 140750441922748) (lf 140750441922748)) (node (lf 9445746397716005191888) (lf 1098953083654111240) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3457353) (lf 8560262142076933308496) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 1335429) (lf 1335429)) (node (lf 237595) (lf 963849490866438160) (lf 237595) (lf 237595)) (node (lf 97926681115943859833552900) (lf 828747553519894548) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990851) (lf 1153040260990173192) (lf 1990851) (lf 1990851))) (node (node (lf 83572078723204) (lf 711647910458277904) (lf 83572078723204) (lf 83572078723204)) (node (lf 7046832165) (lf 864786796436111388) (lf 7046832165) (lf 7046832165)) (node (lf 130306960629957) (lf 2097307) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449960495) (lf 7674737328758622568468) (lf 7449960495) (lf 7449960495))) (node (node (lf 783713206245908618) (lf 86866250981406) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16308936883) (lf 1008911881190768684) (lf 16308936883) (lf 16308936883)) (node (lf 117112149942421) (lf 1130534360702631992) (lf 117112149942421) (lf 117112149942421)) (node (lf 17248985305) (lf 127557308317776) (lf 17248985305) (lf 17248985305))) (node (node (lf 117108525670533) (lf 112155286896675) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564861) (lf 1130531058946473992) (lf 1564861) (lf 1564861)) (node (lf 14564368537) (lf 7231763262812585050120) (lf 14564368537) (lf 14564368537)) (node (lf 3473693) (lf 1044936275599491120) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630585349) (lf 3473761) (lf 4630585349) (lf 4630585349)) (node (lf 8117414155484147122316) (lf 864778000074522648) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1035945575395639430) (lf 738675561106538518) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676901) (lf 936825693676109836) (lf 15906676901) (lf 15906676901))) (node (node (lf 42333143965709) (lf 1008885487811190800) (lf 42333143965709) (lf 42333143965709)) (node (lf 8633859947400709554314) (lf 918820090991411228) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1504246260973486094) (lf 1107975678689460260) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 1153052362330144976) (lf 91270471270436) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 10035389090457605734408) (lf 107215270019116) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 99517816152213) (lf 1008911881324986414) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426915254343) (lf 1130538759554515012) (lf 65426915254343) (lf 65426915254343)) (node (lf 2056427) (lf 17181818990) (lf 2056427) (lf 2056427))) (node (node (lf 47830836371463) (lf 5756068777307456864272) (lf 47830836371463) (lf 47830836371463)) (node (lf 1548349) (lf 747682759690207244) (lf 1548349) (lf 1548349)) (node (lf 1728667) (lf 91268592222216) (lf 1728667) (lf 1728667)) (node (lf 3408175) (lf 1099005860212703280) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1105927) (lf 3342701) (lf 1105927) (lf 1105927)) (node (lf 1368227) (lf 7895990173451506008088) (lf 1368227) (lf 1368227)) (node (lf 48933166948361) (lf 1130537656955863062) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911047) (lf 129751902421006) (lf 16040911047) (lf 16040911047))) (node (node (lf 112710479126669) (lf 963853888912908312) (lf 112710479126669) (lf 112710479126669)) (node (lf 1062952877763674276) (lf 6641611579735509680158) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 123709085556881) (lf 1130533259983028262) (lf 123709085556881) (lf 123709085556881)) (node (lf 7852564533) (lf 135251071254566) (lf 7852564533) (lf 7852564533))) (node (node (lf 10134659219) (lf 107215270035502) (lf 10134659219) (lf 10134659219)) (node (lf 12819308711) (lf 123158187999304) (lf 12819308711) (lf 12819308711)) (node (lf 135804116164807) (lf 1044949473161969744) (lf 135804116164807) (lf 135804116164807)) (node (lf 3195139) (lf 1153022670682914852) (lf 3195139) (lf 3195139))) (node (node (lf 14429708439) (lf 6346391609265000529936) (lf 14429708439) (lf 14429708439)) (node (lf 516143) (lf 140747891376140) (lf 516143) (lf 516143)) (node (lf 193520556769360) (lf 8560027915313891016712) (lf 193520556769360) (lf 193520556769360)) (node (lf 3195205) (lf 7969930296323065118788) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208417415) (lf 3391869) (lf 11208417415) (lf 11208417415)) (node (lf 10847144907794593103878) (lf 6346391615862070296604) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 59928551710733) (lf 13959913552) (lf 59928551710733) (lf 59928551710733)) (node (lf 1941613) (lf 9932505108) (lf 1941613) (lf 1941613))) (node (node (lf 25840603766799) (lf 107212853280796) (lf 25840603766799) (lf 25840603766799)) (node (lf 131403384938639) (lf 918821190503039006) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929188018558074372242) (lf 129752774836272) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023667) (lf 17181376568) (lf 2023667) (lf 2023667))) (node (node (lf 29139004465157) (lf 13087801416) (lf 29139004465157) (lf 29139004465157)) (node (lf 1515701) (lf 16845438984) (lf 1515701) (lf 1515701)) (node (lf 53332287348809) (lf 1071984265065775208) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195149) (lf 7674674288259443916838) (lf 3195149) (lf 3195149))) (node (node (lf 10330573028832560988180) (lf 6641611572038928285712) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 565315) (lf 936833944174329870) (lf 565315) (lf 565315)) (node (lf 1153045214564909264) (lf 7969822176946659196936) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3457357) (lf 1153049062452035672) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1335431) (lf 3211609) (lf 1335431) (lf 1335431)) (node (lf 1269907) (lf 6346382606463792283672) (lf 1269907) (lf 1269907)) (node (lf 954875284410613892) (lf 1130512368053829652) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7047258181) (lf 1153055654153191432) (lf 7047258181) (lf 7047258181))) (node (node (lf 5033287691) (lf 783705503086960656) (lf 5033287691) (lf 5033287691)) (node (lf 3825606665) (lf 7895990175650529263644) (lf 3825606665) (lf 3825606665)) (node (lf 8707800064226900869260) (lf 137999715532836) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911023) (lf 1153040261795479572) (lf 16040911023) (lf 16040911023))) (node (node (lf 9346855575561) (lf 954849988058832926) (lf 9346855575561) (lf 9346855575561)) (node (lf 1482805) (lf 7896125292435443646508) (lf 1482805) (lf 1482805)) (node (lf 134705007206597) (lf 1130512371275055172) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443449529) (lf 127557845188696) (lf 16443449529) (lf 16443449529))) (node (node (lf 7822122132367603810436) (lf 117653516124227) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 2056381) (lf 1130534357481406472) (lf 2056381) (lf 2056381)) (node (lf 190221015138330) (lf 81372987424776) (lf 190221015138330) (lf 190221015138330)) (node (lf 3408159) (lf 1044942872669356080) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483200005) (lf 3162467) (lf 2483200005) (lf 2483200005)) (node (lf 1288063580369010702) (lf 7895918115857467949080) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 57729259987013) (lf 137998776008726) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944167) (lf 8707800028486463782924) (lf 7449944167) (lf 7449944167))) (node (node (lf 81000834017446539126980612) (lf 711652308504789016) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926672416805) (lf 7822338307344378200092) (lf 59926672416805) (lf 59926672416805)) (node (lf 1712209) (lf 828753601303609382) (lf 1712209) (lf 1712209)) (node (lf 140753462165712) (lf 114360215797796) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 114908697043081) (lf 918828892922937388) (lf 114908697043081) (lf 114908697043081)) (node (lf 101716973625493) (lf 954868686199095348) (lf 101716973625493) (lf 101716973625493)) (node (lf 47834326425623) (lf 1130522267014070342) (lf 47834326425623) (lf 47834326425623)) (node (lf 25502253116) (lf 747687701318516772) (lf 25502253116) (lf 25502253116))) (node (node (lf 118207768879251) (lf 6641512492847125954576) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094009373) (lf 828747552983023628) (lf 4094009373) (lf 4094009373)) (node (lf 15101305045) (lf 108860778528776) (lf 15101305045) (lf 15101305045)) (node (lf 3326257) (lf 7305793459875714990136) (lf 3326257) (lf 3326257)))) (node (node (node (lf 4764803079) (lf 3195253) (lf 4764803079) (lf 4764803079)) (node (lf 3557138469) (lf 105563317403672) (lf 3557138469) (lf 3557138469)) (node (lf 57729796874249) (lf 16845668388) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 7969741115451901263886) (lf 15503777959) (lf 15503777959))) (node (node (lf 112711552835717) (lf 878288799225069596) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062952877763625100) (lf 7822203200455068467230) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1728595) (lf 1130537658029604902) (lf 1728595) (lf 1728595)) (node (lf 16443662517) (lf 13288128560) (lf 16443662517) (lf 16443662517))) (node (node (lf 7748434236364146507923) (lf 105565196288035) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819161239) (lf 963886881375436884) (lf 12819161239) (lf 12819161239)) (node (lf 122609976533143) (lf 1130534362313244752) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293443) (lf 7969885242734605287460) (lf 3293443) (lf 3293443))) (node (node (lf 13745439023113) (lf 711647910793822224) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953575583) (lf 10403037198) (lf 12953575583) (lf 12953575583)) (node (lf 193520556769360) (lf 6789149491433807593480) (lf 193520556769360) (lf 193520556769360)) (node (lf 3342661) (lf 1153040265016705092) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1122313) (lf 3506557) (lf 1122313) (lf 1122313)) (node (lf 3288653861) (lf 711654507863588892) (lf 3288653861) (lf 3288653861)) (node (lf 59928551661581) (lf 16846094424) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315693613) (lf 118757188632596) (lf 7315693613) (lf 7315693613))) (node (node (lf 2080497671) (lf 954870333855924252) (lf 2080497671) (lf 2080497671)) (node (lf 1071961176664260750) (lf 864786797509853228) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135158293) (lf 138005084799024) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880279) (lf 127556503011396) (lf 16577880279) (lf 16577880279))) (node (node (lf 99516071190675) (lf 112163273834572) (lf 99516071190675) (lf 99516071190675)) (node (lf 106115288703129) (lf 1130494775062216712) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332287332377) (lf 140754334580840) (lf 53332287332377) (lf 53332287332377)) (node (lf 3457297) (lf 8560172046994641551398) (lf 3457297) (lf 3457297))) (node (node (lf 101715094462601) (lf 7895990169053459496976) (lf 101715094462601) (lf 101715094462601)) (node (lf 1614019) (lf 1130531059349127182) (lf 1614019) (lf 1614019)) (node (lf 942187) (lf 7674728314962298044424) (lf 942187) (lf 942187)) (lf 3408207)))) (node (node (node (node (lf 1597579) (lf 3440987) (lf 1597579) (lf 1597579)) (node (lf 1279038238836817932) (lf 702645109585575960) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1630279) (lf 1044920335634071572) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 90169349013516) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624270987) (lf 105562780491792) (lf 13624270987) (lf 13624270987)) (node (lf 10920724719606016802824) (lf 7822230220953321111580) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 5436432455) (lf 891802896575283236) (lf 5436432455) (lf 5436432455)) (node (lf 16040960209) (lf 118757322850326) (lf 16040960209) (lf 16040960209))) (node (node (lf 26939175837705) (lf 783720904101576748) (lf 26939175837705) (lf 26939175837705)) (node (lf 64325255864357) (lf 810743595270570030) (lf 64325255864357) (lf 64325255864357)) (node (lf 8117540287063797563540) (lf 1130522266879852612) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 15638143161) (lf 17181638744) (lf 15638143161) (lf 15638143161))) (node (node (lf 7822230220957885309060) (lf 963882476215304259) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 2056383) (lf 140754333794312) (lf 2056383) (lf 2056383)) (node (lf 2056413) (lf 7674512142180183867400) (lf 2056413) (lf 2056413)) (node (lf 3522847) (lf 140750776483888) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11074084997) (lf 3342691) (lf 11074084997) (lf 11074084997)) (node (lf 999903581552459926) (lf 7527046284777389129752) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 44535120453641) (lf 891795194289283094) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986864231) (lf 1153051256375050252) (lf 7986864231) (lf 7986864231))) (node (node (lf 112709673787531) (lf 105563317100568) (lf 112709673787531) (lf 112709673787531)) (node (lf 90673421238059478307651620) (lf 6420241643651337650206) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6510223433) (lf 891803996086911014) (lf 6510223433) (lf 6510223433)) (node (lf 7852679251) (lf 135250937036836) (lf 7852679251) (lf 7852679251))) (node (node (lf 114358941237388) (lf 963864884029186092) (lf 114358941237388) (lf 114358941237388)) (node (lf 134702322458773) (lf 954862082686779444) (lf 134702322458773) (lf 134702322458773)) (node (lf 12617969311018801217558) (lf 1130533262130511942) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 25636487230) (lf 9002758795676143108132) (lf 25636487230) (lf 25636487230))) (node (node (lf 10268893319) (lf 7822104113566684741648) (lf 10268893319) (lf 10268893319)) (node (lf 12953559213) (lf 972862741059141644) (lf 12953559213) (lf 12953559213)) (node (lf 14832803997) (lf 134149546344456) (lf 14832803997) (lf 14832803997)) (node (lf 3506485) (lf 7969885253729721565240) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4764917767) (lf 3211639) (lf 4764917767) (lf 4764917767)) (node (lf 125906229436549) (lf 1008911879848591384) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663051) (lf 2056240) (lf 1663051) (lf 1663051)) (node (lf 1908967) (lf 7969876223440722624526) (lf 1908967) (lf 1908967))) (node (node (lf 7527046280383705464964) (lf 783712101566103580) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 61026184060943) (lf 7527082316872943042590) (lf 61026184060943) (lf 61026184060943)) (node (lf 5839151123) (lf 138001863180336) (lf 5839151123) (lf 5839151123)) (node (lf 16443416757) (lf 15838576688) (lf 16443416757) (lf 16443416757))) (node (node (lf 46730922074131) (lf 98960878886964) (lf 46730922074131) (lf 46730922074131)) (node (lf 1107989974287270038) (lf 963882476215304264) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 9076798002144061571222) (lf 1044953871208480856) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3449251) (lf 1153040262869221412) (lf 3449251) (lf 3449251))) (node (node (lf 48929945346057) (lf 8264852992934283558928) (lf 48929945346057) (lf 48929945346057)) (node (lf 141300197728441) (lf 1130494775464869902) (lf 141300197728441) (lf 141300197728441)) (node (lf 123709890961617) (lf 882780298319101960) (lf 123709890961617) (lf 123709890961617)) (node (lf 3293511) (lf 1153035867104346182) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4899086345) (lf 3408255) (lf 4899086345) (lf 4899086345)) (node (lf 3825606695) (lf 8264852999531353325596) (lf 3825606695) (lf 3825606695)) (node (lf 12249124496039062568972) (lf 16846258284) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15906726061) (lf 17181081620) (lf 15906726061) (lf 15906726061))) (node (node (lf 87420906365063) (lf 774706001822973982) (lf 87420906365063) (lf 87420906365063)) (node (lf 26941189365777) (lf 810742495758942252) (lf 26941189365777) (lf 26941189365777)) (node (lf 64327135043605) (lf 891813891691561016) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896665) (lf 17181474884) (lf 16577896665) (lf 16577896665))) (node (node (lf 117110136283283) (lf 116561320345684) (lf 117110136283283) (lf 117110136283283)) (node (lf 516157) (lf 1130504670667014152) (lf 516157) (lf 516157)) (node (lf 123709622509781) (lf 5460866824533992112136) (lf 123709622509781) (lf 123709622509781)) (node (lf 3162391) (lf 7969930279830390702118) (lf 3162391) (lf 3162391))) (node (node (lf 119307280490633) (lf 7896017190651223769104) (lf 119307280490633) (lf 119307280490633)) (node (lf 1613893) (lf 1130538755930636302) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 7674737322161552801800) (lf 1990885) (lf 1990885)) (lf 3277139))))))
set_option maxRecDepth 524288 in
private def p32531 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x201e4388806a15b0fbc30b90aca25f0fc489746c38d8616d40aa84eea1bf01cc82d45198a32437a206c3ef081944be2988426a24f026c2da511380da4172432c1fd224d20e62aa91128a17142c2da47818b7a1482216c64b03630fe4033842c800b18fc33186eb10be219443587c910721e042fc8005036121264358848a25b187427f86d2a2570ae430d8477222d44a60ff9127807a023a884c6270a2a44223e1c87d0f860e32892c14703b613ec01c8172a24707fc890c03d0115447e37a83608a4f07d404745238a46166c293511d8dea158220dc3f70835446e2df8228a23316ac2d2855a8eff0e841784491807213ec0a3840d03621f34434877e866b0fdc248432d866a0cb41d651178cc619ea88ac4e70b69124602384910831444e2a785b4a223015c883510f90d620e42fc47598eb21f5242ec86910b944361f7802f081944261fb9108a2171e2c3cb4861855a0eb23e7c8610f9d158e0178562a213012c20d510787e2190c2978426a20b012c10448458a2a065a3efc7df0a93211432e45458a9215142da4845904e21122b1c3ef0c3a13e420645618ac2168c2b1510380e641a2880c4e30abd42b627d840c8a2718c428990ac82230fdc08850ff8c8614ec21350fd83f210be031808e86c7194c033842e86c30d841cc8362a1f700240e9442987f210a21a5c06d08590d1e1a58391068d43e60de85c90abd43de0c285bf0a4143d61dc8afca1e700ec044801301bd43c68788e7103ca3ba2878c1e303d239da877d0ef21e23aec1488eeaa1e30a5414e8eb2a1df36f46d982931b5943b67998ec1064639fa875c24d008a0982874c14f0329439e00d80c3201d439605885410cf20b0c871c8750f53214c3d450e18c6a09a286fc50f0b6943761ec835aa1b7053c0e950d98e8617ba86bc7eb10e21fda804d00905c943560a7819aa1a71d1404950d181320432867c0990211433604c80dea19705f486545f18e8e17be2f885990bdd1f1e1c687cb0f8d432e2df8ff2845b084c11650c981320372863c4e50d8d215e4358856a18b026408550c3865a0652860c251054e009285fc3d507c142f600b861090b3214442c50bb86160eb285cc24f0ca2184285bc1550a8a13ba85ac65100ca09d2430c86b0ed11ed643087b48fb31f644348766a1670a94178431d9a220c7461450b18a0242be439880990ce2022856c3f70082106a437c6110e5a1b142da475d90de1d74855c82b0ba5102e1f7840aa15321a43ec50a7a14e42a476582771d7542a614782831d5d429e7588edd04fa3b0a852c06301151b0e39686c2a1470fbc30b844908151b0e36185b49c930a9404e8108823b047409081191c91047670c811d1c4942860a78196a13f118423d40e5837a172412140e181c2002c072483787b620da84ec211079a03e411b4541877219e439b423f842a08fa1f5c5750b9d08862a0875f0f31067e10785d309fa08820ccc199001a067a1f4c24d007e18cc19c826681270fac1c783e88123024c0048090a137012c20b475189d6008c00a855f0aba194c216474f800e1d443a7443180e210c284cc5d5212f1cfc84ac87b1051424e416878590ce1e12218c3f90ab2194c21850918c4e105228bc50d0a2e16d2847c313075942362de8498a1171b7c393508986160d7240cc04b03351d563aa88190af910ae1fc842aa10f0fdc126804d0049421627185b4a10718b4247841490b70a94166477b90d61dea3acc75910b52fee5fe8bfb0b69420631a804d083141fe41387d488571534215507d8c9641ca83dc4fb14c541e60a883ac81430864050507790a2206283ac3f9085541ce1fc842ca0e3193c32b82f2a0d30fe483447658f3e17543b28834a0cb0e4c17b4795a0ca1e52837c68b05ed41b6257906b8ec21e6a806c8290ba91fe680687f8a0d3195c21647918b761e42833c3c704551fd63fa906590fa20a2831c18f02fa0092830c1790312009282fc2a505ed08ae2df822aa0bb0fe4218505b87f2195c21850478426411a82cc3c107cd415e3e8877190c21dc2822c2132089415643e87f4a0a705cc3e9877d90a21df2828c5b909291f063b287c0a09f21ac3e7504d9052203e43e880ea0971e2c41547618ec21fe23d3c8710f4d4126800882a9027203c43e886c8ebf1d7c40950478b8241161e0822ca0870efc81450418afa1f3c43588169feb17047fa503f842a0864085503d854a0bca81dc76310ed40e6051866f205140de03d8db0a06b064c2098526a06721ec4365031877e0f821bbc3771ff140be1b283a105f540b606a822ca057094412983aca0530a94169502780c20234005810aa04b1d843bb812a8f1721c43c5502387860b32120c10704811eee43887baa0430fec1fe85b4a03f13642a0501d81ae096c16a501b82b21b2429050198616405e15283c3075940561078220a0270f14808c1831fe5403e1168229078a066a41bc215037608fa088c6310835043e087801302211d363a688370bf14026804873ea01b214c441500b85ca402644187b190a61ec23d6c87d0f59401e0a78024a00b0854120500389c61482800c87110dd3ffe43e87949ffb22143cec8330f3921ee43e887a9ff7028c1694ff9877a0f827fbc3c3059d3fd610980d90f230f1c11647638ec61e423bac78b10e21dd2115c213030a08aa7f9c21304553fc633683a70b69) (ReplayFast.packedGroup 6 0x492607c869309621fdc3fd87610ffa1e7c44182390a721d02923c461247d4916349873ea487059c80a5241a216405291fc73f0ff212c291ec1911fe548ee1bc8092a4731f2444252378ffe221291ac8090a0148ce2e285850bd548c61ea83e6a45f1d1c91452238b8a488a90fd21f08f548b61d880b5245705c410e52298b164892913c10310d548962db85eaa44715fc2f5522182060bda0f5d20f03d5487e3f7878ea43b00fc047521b8ca606c290cc7c910ed485e3198262a42b11a42da521390ea1fbc23e5211819a08b2907c78b0f053fe61e9836b1ff148361b98092a4170124130520986e621a2903c3d104721cf4902c1a10dca0d7a901c761095d48063148262a3ff16ec82251fd84c609842fd800904e947ee2dd822ca3f301c483a51f787a60dc41f251f58eee1e6a820c1e709f600e4820840ca3e718a401f8264a00f01a480351f18b9208fa8f7c06d2169459e27f9166a3db1d8440151eb8c6a209a8c4c06b231147a61e083e0805700ac22791a0a3cf011413245478c6a151a8e6c049239947962e49004a3c7011409e51e18c6a01348cd433f809218cc19f8266a3bf204429e51dd808e105a8edc55720b9107631a804d083947660a783370335151e026841a8a87151c2a185b4a3af145484d51d58c4e209a8e9c04d2339146e025851a904f011c41351d188fa473e3f78802a39b18a48e5c33704cd4726039907ca38f01c483e51c58c960d2a84fc621213d470e231866ca3830c2c1af51bf8cae09d23ecc7d9010546f6032808ea14b07e485251bb807e43f28dcc5051012206a8dbc63304cd46d618583d906bd46ce2fd9072a36317ec13251af878640a28d6c0d1092d46ae0db8156a35306d486051a780c607dc04751a5807e01948ce51a38c5209928d0c4fb0819467e36f8522a33b1934314919b84ea099c80c8264a33318d4133519787360b4a8cac63504c9464e89785310eab1d543ee5191807e09828c7c041011946360c1849d878a17047f94497892e167424e518b8d0e1aca8c4c2ef10a514461ed835e8a17144428551718c2e45c2897c05f225d461e1b883e0a30b174c8c1c7fd105546061858340a2ff195413a517d8626431a8bdc2ad0c2145e61eb83e6a0af186c04a8035057202dc82b840aa14711c485151778c261f7a8bac393045945ce309865ca2e315247f8516f908619728b6c3d507c945ae2dc8492a2d305fc0ab4ff1806a3fc28b3c61d081945961c78364a2c701048b0c6270831457e2d285eca2bb0f047f9515b87ae08ea8acc30d02ad455e032808ca2ab093c0128f4d8622055a431c8631e9a3ce41418f42a2a71704114515189fe2d728a7c5bd0a3e16ac24a4f3d8b4a17a2720cf3d1c81451e1ba8360a267171c11e4f3da1fe3cf475b451b8a36044287fc06720e943960338850a18711940504ca1993e32842da502f87b240ba84fc473081540d601d813ea05b1c4c292500f8c9e41727f8c47321453cf62518eb490fb0f641ae487181760092435c5c7200921a63a3809290cf16ec114486390c63d1c13f8f3c90c70a1c14c8f3690a7194413a477d8efa001a428c64b20b912460ed84908d874084361483f80c241ca41ec213201d20ee10a913290670ee487248318e5e3fc2413c3f7228d20961f890fe82a3054486148238976427a3e5c5bd206908de108823684b317048164245848a0962111c20f04450876107821c843f083c10f440787de101a204c3ef0811103e1f7840e8473084411c4235842208d2119c211046509be123826e884f0fc4213424187ba09023cfc7cb0f3d1e4e3e587928ef31f2c3bc47ff90661ffa3f8c83310611f2641987f08f0f20cc3c3475b8f921d6a3dbc7c90f6d1db63e4876c8f73209c3dc4757904e1d5a3b9c8270ee51fbe42987ee8fcf214c3f347a590a61e923bbc8530eed1ef643387bc8ffb21c43fe438d90e20e323f5c8710fd5200643e88008ea721443a9430990a20c22410c85110c51f1643587c48edf21ac3b7474b90d21d2a2fcc83f0bf1207e41e85f8903b20ec2fc4597904a165a40dc81f0b2d200e41085969003206c2cb47ff9046165a3fec81d0b2d138640184e08f8b1ff427047b9900213823a9c7ff09c10e363e2838c86131ee418440078ea6001a3a5c74b000d1d5e3ab80068eb71d6c003511b8426446a8a6c64f0851452e1008090a223110c888434b87f20d2a870c24d21c1431e39690c6a16f0ff485b40e5842a039284dc3f7213540c61ea9030885701c4215508387ee420a848c3f721211e46109879082af085c0ab46c78e5a1b1a157c251055d09d6127827488d30fec23442278426089a114c213045108be109822e84d309341344267849a099a131c24d04c509961268264882f0fdc20b441d87ee1072336c72f0cd913be1fe84ee84c30934130423d842a08f2121c215048508ee10a823aa2930eec39a441987ee106220ac3f7082942061fb9080a28f122c20c514587420e6c1ae5143804a182413a514189c6156a89fc1b3004942b62df819a85af185c2a490ac85a30b441c982d6a27b1bd439350ad807242b289dc067216b193c839436387f2152c1b143358c5a0cd280cc3d920310bb612790b505d20bb489a5139905617423d1c7c90f4544de2cd855aa26b0d341d647d5808243f22a4c5490fa944ce1ed823aa1cf170487351319056)) (q (ReplayFast.packedGroup 6 0x23f65d385a10b660b6c020849b072a0e9c169860319020b7c02088fd123e327247ec041051e09dc47e84771a42248c65d493782262fea301c6031901248e32682748c0716842d98219042e421c24d82db007e0e541d382d30c062d8c1408baf04ea193414d8bc08c070ae4301891f88ee23f63498af88c072e041408cbb04ea193414d8d2085b70e541d382d31ad623f41ca83a705a6085c1ce82190c06337416f893705b60bdc179824f004a0fdc48f93231722248c5e086ad179d2e461fb847718c9247e16f821311ba0fdc5e28ca71a4a02bc23988951aa604d41468b9085b70b7c10b8219123e0b6c6bc82dd199a33be127914285b7247c10c82150226085c10c82db049e00941fb932885bf0b7c9938bc499bb180c47e8395074e0b4c2d98217073a168410c849b07ee009412782f317660b6c48f82df207e2f1216fc2b50572329a16dccdd05be0b6c6684cdd8b6616a42d085af17ba0b745fd4bb384320854089460391fa0e541d382d30b66085c1ce85a1043208546778bb319e6325430182bb09360fdc012824f05e632cc48f82e102262f8247ec395074e0b4c2d982170b42086447e8cef1766441c64a86030932126c1fb8025049e32cc13e86a319d5180e64a82bb042e086449b847719ba0fdc01286030831441e1ca83a705a635aa81fcbaf17422eac16d82b7123d35ae10b8219265523f66b58395074e0b4c10b821911fa0adc15c932b175534f6219899091fb35ac1ca83a705a634f42d982170b420864883849b11fa24dc991903f16ea4cae132824d0c02009249bc217043224dc49c8024a6474c8c23a847117714c8e5de84771a3123f61d38217073a086410a82f1123e4ca401288fd264624da994c21512722404991c0f917d211dc5d04b75a64609dc1468b74a647324c1408b70a6434c84147828319254c8665282771991441e1ca83a705a6086410b83f7004a180c69e85b30b42106424c9107051e09dc3518cc8a20f086410b908718a940fe09a903e9ad70e541d382d31a7a085c10c8ccd220e00941268d6aa20f0e541d382d31a7a33349918d6b84ee329a69ec5b3042e168410c824f004a0fdc300849b26422f1469e8265194d34f61fb8d25056a24e42398d531a7a1a8c6b54d3d87f234f41fb91071a494c862d085b307ee126c99082b712724ca4995828f17814cae2d085b307ee126c15b893926522ee423886a317794ca61fb847708ea3464992c28f0d463482990c60107ee4c8415c893908ee099464e532184ca2eaa491c395074e0b4c5e28bb326422ecc1418bae923f085c10c8923123e0092990c2170432093c01283f717724c949909327856e2eaa992c24f042e086414d8b63007e0094991c60104c94c861fc8bbb220f10dc49947558a5e1d54883531f8cae01cc8f042638672098a98ec0b504451a0e34b90728cfb19f43418610a637172437a81cf0abd4c66397866b0b694c5e2df809f013216d41cb822ca33f064c8cf5315838e07340125313841e1ff2988c2ab05ed4c3e1fb83fb092504be181807b025d4c0e15180f326054c361ed85c9039e08fa985c3db037608ea984c5c9037a08f2983c4af0ec22052982c5c9037a08fa981c2ff079e1a4c804530187b6072c11d52ffa5e6412c2e952fd89864bee979904b0ba94be63bc8834a5ef18c428d841b25eb03541174381846e0b163ca85d285830b141c082c0a5bb160c96e52f3876e02b411152f19fa2382421c8fdca5df159c28246698cd211a2976c58525154bae2e285850bd14ba626c856d0a09484e90992b8a5cf162c2f752e58cb61c9a305c60b0dc50be6319826885eb0be41cd82f4a5c7061488d52c1878a4b02970d25d0a814b7e26c8800a5bb061428f52dba28a0bca96cc5bb20254b5e440873c85cb1a4c17252d5819e08a2969c7430bd5402e349900b0e814b461ea82f2a59f028c113483385460bfc41952cd89d6055a965c03d01194b261ea83c1258f0df43a383e4a58b166c2af52b5a56a21ca961c3d10e7d4b060c18226a4db056493652bf87aa0dda916c3b7245a1b443c98879257141be073906e8f671ecc17252bd8c5e098a3d9c79d0f654aee1de91f6a44716dc9115047819e411a95cc6790e7111f6230847ca56f16442f552b590121412959c27121b94ac634292af8cfe1842956c08702854aae3649148a30f0f4c8c352a98b164a2a953c3b50da21cd2952c3c7019a089c0ba8181010a430493c52a388c2200294ec0c925394a861ff851ca53f1644945529d817a009294dc30b06894a662d28498a52f134c0a15295892a4a4e316841aa5231484947c5ab09314a3690c8478a5171d0c933528988c211e2943c18b0a414a162dd87911fe6010c060817500494a0e3188418a4f70f1c93d528189ce055a93fc27b1ecd2036138810105e11f0640687c1065149f63c9880ca4f716ec9085279819a089c16982cd030249de3178266a4eb0eec3378736a4e7060c1a25271877e48c2937c4e30ab949b63648344a4d7033411352698e8a4982434c37d10d1499e26985eea4cb17142c385ea9e7b3cf424c526383160d12930c37d0125497e0308112a4bb21dc3f885cea4b704fc0a182cd00c2487292cc68701a20b4a92bc0f9047141ae83584b0a4ab0f4c929c37307c149462e38836a49f0f4c1b983e4a44f0f74913524d9ffa08da925c6530851) (ReplayFast.packedGroup 6 0x2ebc60d80a700ae098c3ed87e1209e1dbc3b680b70172020c140829703aa12843b3840909e205a45b186408ecf34a43b38be88c831904604918917a1098e16f805518ba2e945d78c1b014e009c14b82628ecf462465d426384c61d9c25084a30d3616cc1d385a9073a16842d78219042a0bcc49b47678052193413a835105b21a6c2508641060a312a2f9c4a11a51098e02b8029050232dc3b38769010617cc3e8877104c517ce0ea8219042e421c67d8215081610242f984f1084e2d8c2948c0f03a6075c61c47678ede098e05b8be52312128468640558052317416f8027175e306c053862305620ad402a87690ece413c854876b0f6a1a6c10c8217210e35ac02487cf094233fc68a8c1504c6459c6a247cf9a521904686916704c635f23dac5b30b5216842d78ca11932015c5ba835106a630bc4128cae8ed70a5c62e41638d3632aa02acc5d1836058c02b805500a632fc62083510e9f0a5c67f416398ba0ad401482df174a2ebc60d80a701060a0414b8163197e327c67f8351239a31040eb8c1482c7317414b8281056a085c10c84a10946058c8438c931956247c1778bda82c7317415a8baf05be306c05380270b66168424a869b02c619066558d0d239a308a0b1c1e502b2084c55781690d3619046b140a78b66085c10985a104322f045c68d4f1a7200a45d2843f07e2015c3b587b5056a32941269087092a3484557898f1322029c0128049183e058c3b4808305020a5c0eb8cc9177e34220b1d04f0e9e058c20447b597822e346a78d39174a1dac02b843f005216cc10b82130b4208641468ca5049a421c24a8d21155e2c444c880250092096c60f8b3d02ce05c404187cf08111dae10b821908e634848438b80860b014c0eb80830ed61ed41824c1b975e41f463c4bfb8c460e8c2d786670c221c5438486c6979f1a6c5e44bcd8d36009a16fcbaf05be31e25e2c2971a112efe1a88c4697670bcc5d94bb9805200bc5dc4bab851a0a5c64c402d805a00a45d54bb7a15214a42134baf98ba0a6c5b64ba58246047c5de4b91809643a2213c057084d2d8e10b82130092065a5aec66721712c5e13e8c948fb320940eb87d895f3085c10a854d03a527a631688fd89121062320c5a10b5e40b45ae46038c0a1a2216fc6a9004f009c62e42db815e2c42013cc7d05b60e541d382d3004e180c3208af90b5e1684020803d0a3e16cc24d82df057223f423b8b1513d2306c58b90b5182927a627d8c7491fb16bc2d08041007a147c15c88fd1a3a4c9468c932302422c4458a89e90af2021c51f40b7812a046405b4b178b6616841ff843509362c4257cc60316d919061ca83a705a60b6c013860316da0b7c0208c650b4216cc020849b007a00fc15c847715f21902580c6510d0609d2320c4770b4216cc24d8395074642d45888c15086e307c38983490c812be685a8b11162e2a1e635843718f1047658b8041007e00f457c8213150e4c848c4811d147e059c0b48b010dbe2c5208ec087023a27a258bc041007e00f43898af984262a1c1ca85a1074616bc1a48525160205c458a42df8b6616845b18041007e00f424d82df17560a3c5e08af90d464c8c3898ba5177216842d78bbf0a3e13ec58a4af9974a2eac5dc83950b420e8c2d78bcd0692149457c46038c062e9a49ac219042a044c1778281175d180e01382db0c0624d458b829b17ea2ecc177828119912c5e14d8b171a4201345c0c28d19492c5e08f84390f6d24d685a829b1a71180e1468602909f1c4c28f46418b4216cc24d82130b5e14944278b01150e2c543688171184d180e301807716ea0ae416d8395074e0b4c2d982170b4216bc10c9087009218a424d82970c82098c29282811976302466a847709fe2c52427c6a3264519061408cb68c070a5c013864705720b6c1ca83a705a609d432086950c051ede23b90568c830e541d382d30b5216bc64c835106a630bc657871f1946157c29981df06ea290a301c011072a0e8c0248629240242e430186d70689180e1d185af06a62f3a013c2db001e00441ca83a705a616cc2d4839d0b420e8c2d788310c060bcc5c0828d05360a5c3db8027195635bc3208d0c8f6f0e8c2d78bab17822edc320c6290c9a0d4c5fd40278b4216cc16d85a90b5e20c41d3839d0c060bcc5c0828d05360a5c5c8849b05ee009c0078011072a0b4c08f864118f21edc23b91c51a291ede15c85a90b5e27a43db8cfb1a2a0d441a9905b0e3e157a3dbc2b92256213c3db8bc48c831904690861b225611dc21c8847909a41fc20546418c820fc415c86630c9a2c5c64c8cfb0c52186c89584770c22211c49a86bb0e992c5e32683a30b5e0d441a98b170c522fee3088bcf84c61b1a58bc5a9083e16bc2b28c9d185e32bc23b853b162d2e460078011074616bc0268ca5179e32625c0c3a7073a180c17985a10b5216cc2d7883105b6003c00883a317222e041ff88fd051e0a2c5c68b7d179f193431383530c221c543634b8197222d8c15c83a7073a180c17b8c81043208545c0912b109e1edc0858bc585b204541824b91874e0e7430182f719022e4409a86b320fa31bc2508c6a9723086410a83a7073a180c08582f695f313fc1918b0291fb23f4026804116e123f65c0803f1939180e30188fd18a9247e5b88b75053609d43268ca491fb23f43018b75051a0a3c13a864d1719))) (q (q (ReplayFast.packedGroup 6 0x420419ac33505992f767f9822d0132418a5edc2cb0c5e099c0c7822e97a70f4439e4bd187761e2c800901524da45225e7c169179b0eec80a4bc98926125c2d580a30a4a056410e4bc58dde1bcc33e4bc18b7213342f34bbf882a170497b4bbd83222eee36f852097730f1c9424bb3819a4b025d7c8290ba52eae06792e28443088411a4ba787360e3c16740a7846e47d40964095812a00c40534ba5835208d25d0c5c70e9217b25cec5d3172b425439e4b898ad2407a5c2c4610b2d2e0636f928696eb06ec1ed835a96e30e6c1c7868705a52d8e55280af16912cf62e0822c962f02bc111448f8a6a1ff2242c485091e16d2580c3db047d2abe26c93070a7d2a1e30b85490ac5263e020808e926f13448ab493580ca19548f0474f842e08643a7491f923e34d469884471a29247e48f8d1d0876346248fc4350866352a47ecc6518ea10d463548a98d0e0372422c3a3073a0d6a3b5c01921791d9e0f2907a8eb31d644db816913891d660b8816d135d1d3e1268045004916be13882f082e7412439b416398fa047608e816302e616bc165802700e604740b185af0596009c0b9806b0e9e0a6c5fa8d390956128c6b7869f1a9d1d3e08e816302e616bc165802700d633845f084ab094633cc34f8ce48b5f16bc6758295192916be14d8b8082c7058c5b6412182420a7414d8cd882432f14675411d8d36058c5b6811d024233cc14b8d0c8243058c3ac82cb16da0474013812100e61d3c03584ab0b5d1d3e3a78ce08b5f2f9414b8be0823b1c242d781630eb20b2c5b6802700de01c40348121023a1d9c3b584ab19c20a0465f476b97c20a045ee45af8b5e0e8c1ce864d06c916be3ac82cb004e00248d1862304ce006412683a30b5e211419c876a908b0e741d1835e824321140908cb2908b0a041428cd88ed71b1c95742cb808a0b2a3acc1630eb22de45b8816305162df438d8b9c8eb31d6464a8bab0e3632c23acc291051a336438d8cf884c7012c13145b38eb244b2182c1f501110b2e31782cb04c9058e2d98c5900ca0c1462e80270ed6058a2d9c30518c209fc62e430586ea0c14422806100ca019c0318c31186a2f4c62082830b652116013803b011d1dae165876a8b67311c08e84ab18950c1618280090076009a182c845060a023c0d085a90b5e018403280671152047438485651c8223f413b8cc30b662f7247ecce50b662f82454d32119d62c5c6594845860a18bc13282cb074e0e5492d8090860b024409b802700ca1aa4182483f8e3e0d123f0c3a7072a084c10c80dd01c2011416747d9826e00ec04647cf842e0864127807300491ed619b852082270024089477d80d6044a3b7c3bb0e6d1d9e679828119a117ce03991be8b6712942518d4088130d4c2af430598ba31e41418c5884c7085c109884482e705cc659829b199105ce140828919d5048614b8cb6823b005c00c864717f5029e3be81728053009c62e8ba70232047c5eb806116d9009e01380290d56323a02ac62d008223f2016ca8718c900a601480a7005a009a014c26300aa029c3458029049e0b7c135811d1a2a128c3b3411d8432085c02a824f023a009462e80a723122e9c09085b30b4200a416f849508e604fc454411d84c6317408e80550052029c8c4803f051e2f6c2518c9e84c7015458080a6823b009c02a85b30b4200a412782df092a029c34d918918ba2e9c1d38217072a0864690847304c60fe4012803f007a0b346528c1f056a047458884471abd098e5fa84a31a71029e637802900aa093c10b8219014e00fc01283f90609029e62e802900aa1024053824f05be0e9c1ca82cd20d216cc2d0849504c617cc2398b110866112469c45f38be63452320c6010c1a1a22053c2b10ed6029c320476b807e35aa053c76b20d2029a3b5c41f04c60ad42508caa8c832ef415a8eb688130e9c1ce80550c9a00a413a82f7107e0c166378c6b094232020b1cc5505163182053c5b30b5216842d78bbb056a328202acc5d014e015499085b30b5216842d7907d02c50b7e10b821907ee01040124163997e09dc65040a7814e31bc2518bd6814f015462e80a7179a4c8205cca0b139202d44f340a7874e0e745d9405598de086410b90870b66168424a824d005200fc0128055174e086410b824d007e00948438c6508e634f202ac3f918d500b634e8d5a80530e9c1ce8219042a0b7c60d80291a620c146aa802d05e6044c2558bee805b0b7c0148b89183634c40168c5d174a2ebc0538057042e086414682971d6e340c84391cd06a20d4c68c8c191886356421c87d8805310240148c5d175e0b7c60d80a7004e02e402a84731776058c13140b98812317416f8baf1836029c01385b3042e16a42d085af0432421c34d80b909420a34655426384c62eea016c217043200b48438bb8805300a4204cc1b170a0c142508b94860b31740138baf05be306c34d80a68053317460d85b3042e16a42d085af043200a421f844b1a2a421c05cc28d194100a662e82df175e306c053802901722eea131c4a11791058e2518935174102e601384a1179d015668a869b0be500a662e828d18ba0b7c5d78c1b014e009c2d985a90b4216bc0148ca10942058a014c05518ba0b7c5d28baf1836029c05c802905020a5c65f8cff0c9a09d41a891cd05b231041828c1481730b7c10c8217210e01540148c5d174a) (ReplayFast.packedGroup 6 0x348617f8b0e8587348416152e5839e4b72816d02d05794ae62c09002a05b056481652af8b92090a943c2a305cb0f3c07982e4a1c716f424947c98772306487187c8a4ff1d8c4424d259a4a4bca7b3c3d706ed0a4e1498f66a4231e4c957520fa50a0d7a8cac5ad0b3e147a7a3d1951b663b141448eea9bcb483c0f94d5f9abe3d1c93f8de49e6f039c0954d5f9abe0a2414a8f36a3c305a480a505b80c201941784e43837e4aca198c3a106620b3a6eac301165d357e6e3827d1ba933e61e1825b23c10f961eb83e499d717240e68242843f0f44185835d25ba1b940d0905a824b02bc10f402980520f640924cc38b4a03040504c5d87762c5a5c6c27f1bb10b9e95c8798824b04941358ff9165e00a41e5830107b62bb41738cc2824b0dbc7fc802907862cbc1e5811506023b4c761828507b636c457680ef1986029c721879b00c21ddc6af918f024a1a1c9438ed496fb13a437686d719f100a65be92e51312263462e827104e631d4014422189b208825bed2e518ba2df49088aec96fb4b944c6898918ba40f410a8cea96f301fc5a7402980521cb43978610824304845c68b7905322df297bc5890ac14bd621b8dfea5cb0de4972521187a2484280fc3bb203d4b968188c5ca5bb0c2c1ad52b98f0a07c262ec36f18b939766f480611cb94abe43c8738915322a416652a5847e01a48025299878606340698226a3530224948803d044d433e868823a9e8339245bf8299171d39265bd8cdb053a33b26afce49219e0b4a62ecd5f07860f84597898d022a0c0462f8c5d06160eb47a0835f0caa09d403593011c8603bc5764f419da60c2c03782750c9a3b74149829d1d6236c412d91a91e81357e1e183e11abe2cba948c03b0115357e1e183e1131a04541808c5f1da63174761828506160d6c6d880631e8206d46af528788e62d52942c65500d609d2939c061011a002c084526d984e1dd409242e785ce1e6a8cad195050e0a146de51959d960a746d741eb877607ac80a432f865e0eb27a0c3c300c6465404442919ee637741488f40a32b096c8ca47b18786096c0c6834085cf1ec417347e180760b32014c1152032350410c81630052009433780d70fc1357e1e183ad1abe061c8605211854a0bc481e80e70d16484411b4783900e1e0a92dc27305e5490e1eb83e0a47b01948bf4ceb98ea1a5434b8c610e5a33aa90cc03d068d48467fe92c2a40b13f439a4c758d0a31d28f0c0d305990b9e34982e6a3b71bd40e7835e995f16fc657447588ea1cda173c0f305cd450e1858d7920321cb48a151bf8b7a4a428d0c0f1014d465601e8340a2f70dbc1e1830b17a1459e0488dc2a2870c2c80c83d90e5e324a89fc1bd040d44b636f818b068d441e34382d0a1cf442c58b50e1815a388285ed10b1965427e023851ea0f701840348204a0df440c2b050699ffe32ca82dcbd31ffa08d282bcbd3240a08d281fc59b0b56126a072c3dd01c940b612a834699e7094c679501187860f7496090110182034c2cc859f04823504012502ba58641bc11b5025a076309a80fd0010f16309c39b9017814619bc8d74d7d8b324a62154c72f05520eb26bcc3c304ba1b741a14d6f8dca4b926b5c1b9227d358e030808c99cb03646724d5f87860eb41a0825b21813566812879a9aab06cc9404d53898210842574d4f841a081c031808c9a97160c27190f69a8b028c8464d41842e0c3480b4d3d8776349480a4cff820e33fa69cc541243232aa69ac18d25e934a607783cd046d349681d91489a431ea43c74d1984b6432268ac06f04e934360bd818d004932ae33c8caa9a1313645c24d03a62a08fa65bc465196d33561d08393074e335267fc105004933ee0bb802499f30c3c36345b38b66307a4a3c343068a012413249439286251c3084cf3861a0092675c3c3202e40ac18786108f6742741e687b288fb21d43f7847c99cb17041174ce182f60092157c46308ca0aba66ecf0f1d6e09f47634cd19fe633441164cd983060d2266ad02b22f60eb2668c04301bd33361168ff300864332664c30f0759330e0778236990332041a44cbf875a40ac65dc2a90c2132c61e18cb0996f08fc8028069021932ce078823699630b3c195c32b075932be0c8822e97bb16fc5ee4cab816211f625e847c8f9319e43e44ca78552470a652c78b162d328e1e380d905a532861ed83ac993f06841034c9d855219b264cc79f170920961e28824992b062c2914c938c2231f4139835c99030e8416a46cb8d96443a63ec6ef18f91f2605882c28f571f243d545118616144263ec6f30c2131e61e28ff298eb0f0c12e82a5059d318634a86970c2131665d992a497b716fc5ed4a8788b22a1a3b3c44f0ecd315610993169897002c8734bbf8c622efa5dec5bf1779311e31b91729887138c96e4c41897611f23dbc1190f6d30e61e29272986b0ecc92140338066427a618c03923411ee61fa87b88ea70fd43a947c587ea1f12270c3f509c10c261258308985f0edc98e4c278776088a611c0670fb12be60388af88ac7113c2b14c1f8072459a60dc64f23b530661dc92b8982b0f1c90848258b7e48f202fc05f1049303e1eb886a84b3084c12c4241842a0902604c3c104551f3e1fc87ce97f701348ca4bf5809a43825f7c3d11ffe21ec5f24be987ae4c125f2cbd3046a1b940d0855e8b1b171c2c685ea97c3)) (q (ReplayFast.packedGroup 6 0xc36273830ca84701f40f846d99b623b741448ec2861f0c3c36c542188a23f3a650c21519414f6e9ed89ba9e833d0414b829b1a15507e6868ff28ecb1d9412c5419a8323f5421c8fe0a83b0944167541b886e3802a0cc44508a23f22a0bc547092d50562bd8575137d433699190cca82726e42bb8a04a82306842b0540f8ade2702863c4eb218d50362a38346a81745fc8e04e37856e0ad471b4fc59f8a0a5c14c8e0c9f8b37bc14d8fc4a8134fe435946258c4a18a41a15403a806105aa03c62708355016a028a5b0ae22d5aa02c5770ad22972640c04d19010cc61e18330a8070f140c68047044d33ce1e28cf3068a0d0c1268d0ca803170424951ab815e29ba8b4cac3185e29d2065c0cb00490c361869168a18f0c348d546038bf6180a36cc6d9218d04260058009021132fe1e18cbe99f7010c67d53ffa5c22a0a9fecfdb1fce111470353fb801e038a9fcc62d08294fde01e8cfb011d4fd603393f3807e0232162c2c504694fc605880ad14f10cce01f8d6286570ccc19553ef840a0cdc1054c818786011c0258c8080d301a403592dca7db09e475853eb898a4b829ead3d515ee0c0c4f853e993aa0c045684b3d819e2cf29f3cfa91c620aec7a253e58baa1e5411b53e395860c0c4ea53e1879a0e02480c9150a8224029efc83315854f762cd8156a7b715dc50653d98af601f4265845ca7af0ee457b52138cf20ee490953d586020bf44f253d39476150452c502b90f63ffc15283d920554d0e2df8c14833b0054004819c8dab1b549a153d185a6012493b53cf97f64af48758496a79b009c1d6539387761e2c8008c270e6e028c9c941ef835207bc5d253cba0661cda9e4c1bf04e20d829e3d0eb2416089a9e2c185045d310e2df8c42a78716fc116426997ea09a43178492a78316fc28f53bf81a606041134d35801634d2085c00b0012042a9dec03f01114eee00d801502114e660799398a4570ecc91553b981ce4c2a9dbc62b0dc54e9e2e08181274d498e36f92629a07172468153b58076080a672c3c719c94d5e1df83d526ad4ece1df924e957b059c55e53b18b9244029acc3d926b14ebe90b92bd21d62fd4905821ea75b00540cd53ab84ae3ac29d4c39104594e9e06a8228a74b06ec10353a3808e43329d0c6ed09d2156a9cfc6c90e414e7637686f1256121be329886e996f169465b539b82da4ba28bcc3c122f1328e3438ca2a7331a4c9bf5397876a1ce2399c00b0036066a18cc7330f4e0e3418c82bea1cf439c659534da69a40529cac01b002a04329c9c66f05a14e463c4938f9ffe4db29c6c31306b94e2e34f82d089db13b436353898a3e148436d8418a70f3ffc43d902aa6df40548a4815926dd4e163c5934a957b05b455e5383a69640ec9535381a07631729bfc461097a12c29bec31106bd0c6e43687890766405418d9148a6f70f5c9bcc3bf07cd4dde3258610a6eb0e441af537381ce4dc61ed91e4a6df1b2495c42e58f5e0b929a7c3bb269d1efe03e81ec8f0f07cc3c387bea41f4c2c0dd920f16e94db61e88cb2a6d70b349b4c62f26b54d9e152902926cb0b3c9b1c04526c318a4133535f86264d7636a90c6a6b700fc13353599ffe21ec82b83a120554d5e152934910fe1e5c81553558dea070c88f85f325ed4d4e31482d0a6a319bc24b534f8f16400480a832122914d361919148a6970ecc0b89014a6930eec3c59001269140ae1e8902aa693309c81c8736a68f087c8ccc04d23314d16006801501114d0e36d8610a4230eec9088c26a6830b4c167933f808a46da99dc01d001e0372418c8310ed54cd61fe83f70a3943860228043068139860048196822f398471a81171c0d42f6850926c9a430d14024834299c30bdc179806b21892de6009800901bd036e00f801101b50b8e1e8823484b30f4411b402986de00a210fc5bd093616ac29240299a420c2c10f802919c24cc499d8d3904b100a699d8ce116f200a41714ce180524cec5874b79a676087c0148837261616640738b0f20264cd45bc8aac84b326344c4825916a90b8e1718a5e843f0dbc85e8ff91a420f64185802921c22bb41e28029266a34841ec8115043e09c48d48ce11b6143865768b0f20ae1e249798aac85c701ec99a81151b620b8c8708aaca17b3fe45768989131a34841ec830b217a2ab410983c51872218499450bd87a200a458790bd25e54cf61718db0a67734841de90bea6730aac06190c2a66f15cc5ad533586062c3a999c68b01ce0bd2998c1cb25654cbe69c8b54a65b063412fc25f068d4cae128824f05e5493696183d1249949b61a0932104c92de60568b7924d94ca618586dd0dae324a430c72f10c14c9e25b86b2a64b072c0e2802499931cb46645323808601141a34d2186de3482842c5bd2109476e6de8daf04fa36b269ac0090219338603d8a5e85c74a4401d801301b509ae2e083c51a6908e611c82e3034209ac1ad41ef8f321e140f74259904a0f1410985c1231a09646258ce118f1348699193031a4126961ed91da934326844d2802483231b7c2df8190a3cf4c848f383409a4300a46908745161d4c8e6908745165d415e1e88fff10f6415a990c3410c660d1298ec7eb100e11ec2ca850099430c2c6504d218052024c7718d21165d08862b682208323064495c531785660e32983c3430c5e251a160c0b10cf20b02157c2af0759) (q (ReplayFast.packedGroup 6 0x348c920d18f049a18d488791eb99960a0467651d9828a0a6c14491d9220632f28ecc24d0c6a443c65a51d5849a05145c1863510df443c5bb918f171e1e8e1418b7a828b0fe439785b10756169c1cf859f074a09343d1910f10de05140388364828b0514228824d0f46443c226844923aa1cbc1fc85a70b3e16c41d5886f17160e7c1d2842b06c9475612683f9221e0ea42d883a50b5a00fc9fa826523aa43f48948157004a4a74050813519ce0a0c66251d599d20a0c66351b3a25208041a247a3828a1134228804f8c6618bc2fd861707de0e7c1d2834b2366013c038807300ce2ddc5c58b9317322da431e8f87172e198c17087a317361c2c1ad47a3848e1af42fc826f8f4609ba8c9c3f9075216c41cb824d1846023c05082d3004a3db41304145a31e31ea02dc247062e023c0ea83ef075216c41d285ad026a04dc5fb8bc30142016c01293f7028a055c610809521fa13ec6b0518f849a18a47bc516d94c219e451e510f8e5e1cb41fc94389faf1a4c5964fcd8ce2000c8874fb3809247627ccc437183d3e2630b845122193e0602683a9072e3e027c3c72f07520e7c32791ef05e21a627c0d1eb13d20b4a7bcc72f0e5a0fe49bb4f55888a114468b4d079a0e11046804e5d874a0e7c1ad4e17886e31b270ace15087a112468b4e159a6610dc68d4e139c2610dc2208d1e9c2734dc2268d169bfb07d486a4d8b8e5e1cb412683f70c6a18426b4c61909f211c42034d679a76348c21c8b8e9abb185c30a8d2c997701949f949378fbe44ba49ac5df0a85215e318900290971d141bc916c90630f0411348178a5e190c37546bba3b60a541448eae8cf71e2c80087f1033f067c8a4461f82d22f34825946a848b171c1eb823e806f00dc30f82448a9f0ce499f4527a32614c42fa857d0da6215c40b448980c600f429342918cc21bf432487070e0212240088009001e153c02580410522490413a867b18fa1aa435182ad238619b4a19909085231c04a3884890a9e0104384804d052119ee33d86bb1fc610fc7f446bb888611547ef467b9c1e382c21d8e0485230a4414282791ba515566b48fdf1f9a111c7f1454f891251c438387010a9e00fc2aa92411ace0a2c33d45558912153c01f8707001251c438085551aba359a33dcfad1f3e10d47cc45558c9241ca2a7c649091200243838701126e1aec83985548913198432487010e0e24d424486fd28e219ec35d854f0aab3f342278fe28a9f1bd492544898e021c1c32486fd0cc251c449a867b0912383c7f191c9050a3e1a244c66108321c0438386490dfa51c449a867b0d7611542a784891fbe3e948e482811f01153e330841b083216f4a38870110961a8c240854f052e3e7a2a7c6610c92492c83e86ed0a9e1554418484b852e3e9235dc7011c0a1c048e48ddd28e209fc6f4467b926e0fdc20d841909e211ac6fe843b0886385c70591d513d21a8c6c58e131bd2385415c86190cc619ec42588590516374c126936104ca0c5c1e186d305a61aec65d4dfd9c1e0a5c7d64937926e383c21c8fd6926f10d42218dfc926b1c1c3808935126e3c7c72cc4351dfd35a66b48fd708663fa26b4c41f087651ba6b3cf551ebd357613c828b1ef23d926adc0cf092d24d649a89378e023c2c37a90e4926b1c043839471126a3eb46b38d6904fe0a2c7c391a51ebd24d621d89370e02356c6ae94711cba3adc49a8e591f0139761458fa49cb309fc7d249378cc2106403b94710e0224dc35184d1231e358c72e8f890956396272ec27f1cba12ac7d9547580c2022aa39c1df0a6215f2a38c7010e123bba423c477006a211c895546f9fa610d47ef546d979a2a92a35c5690ba551a62de849a9efb16dc28e4f799efa10d47bc54678b56167428e52cb8b46179a0cec19d259551962de851ca8c7019413a52418dea437a730c0151cc13d661dd92409eab3d6421a8f54a8c344c42e84d0387ae340a801c5b70afe400aa2fc5cf20924522a2ec5910be14d46415878b2002309c3b780a326a1442e5e6910b0469516e61a910b1749516612b8eb6a8af192c214545581f241aaa29d2a70da24ad2a28c3b32029513e0358922a48b0f3c5ce4d5590be1baa625c21318950f961e083e4983705e46aa458d879e4912276c5b70b190c5618a84ec874f01c460d4395874e058c337839505a549261e89248a4f30f1c93c449187de1242a26d44d169615dc52b544d8af615d452d53eb92ee4fac497544b8dea156a84bd0970ba551262b8857b0aee2d826fccdf908923832a23c3b90e6951161db8222a887070c88e512d8a822a0a863c58920b93e2e1bd912c9edb05dc8634b8d971a3db41408dea971b0a5c5c64f639bbe3d8c1428f8aa1b740ec2a0406f80de436aa20c15904053fee5e88c2707423feaa1fc54113c950f641585d4a87701c482e54398cae1842a0ad05710d9503e0238418a7b70f4484c4fc5a81e26ec2b88a0e9f8350549ed4ded9bd610dc6f64f8d9f7610e47e0429d9f8a3e9c6f1829d1f1932066408416a83750646fc941b1c1950de038823ca86b17ec82e54338b5616742905431876e40525cacb950ba950be1cc838f068550b60589212a85711dc712542982a6065aa0ec24d283934661e182cf1a320b4a6afcd5f065633b45bd8f41851232d2724cf411c91503e2bd940ea84f01aca054caf878a32baa12c4771321) (ReplayFast.packedGroup 6 0xa6460647df828a09741f48bb718f50b5e02a814503f631ec31d82d684bb051463d81fb0ace16b42cf851d00aa18ec6ae825d1a5a1f7c8978c4f102e0d4466b828319ed205e12e88168fbf01543ed904f186230a43ef8817983a34423efcbf3066e30b43178513241509766ae863b03f6015449b825d0fbe205c65c82991969205e143828319b51f7e3ef8c33050630da3efc03f234d1f7665e828319bd09760fd8d5d0c76159c2d6859f0a3a01543ef825d225e1f744108c3b09f234bc35e8816987714c42d3841f0ace16b42ad805516c109762d3841f03f6159c2d6859f0a3a35743ef855b00aa30ec1a88c5104ba30f261dc1fb0ace35743ef81450e4d1f7e31d81fb00aa0d4c1ac87df225e30ec14c8c368fbf18ec02a87de976f331467e41fb98ee341c5db81fb19221c0c6898c458532317a60ec29919ed2ede0fd8c8b0e1605146b0863b1ac2355c68f80550b3e16b401f83e90a3a35945db8c1d10ca0cdc0fe93ac976f185c5db4c2d807e0cdc0fe8a0da68a066a123c29b19bd07ee6738c4518ce1c5c0a28c2d03f6091c2788fb3190e13fc6024247848e185c0a28c2d03f646ec38b864307e201542cf85ad1bfa2fcc2928a0d1c272e645b58bb78a92307a506d10d141a2edc3e64dfd80aa18bc1a8842717320a2466b44278c2e1af432e8843209e3e2420684071f9a2e4a123c145185a07ec8dd87170c860fc402a859f0b5a35cc5c7861d0d7a37f43e690a9084e14a47098a0d0a4a2fcc31783511ada332c123874d0cc635c43528d76941b298c2c9807b09a62832709c4f109fe3ecc6104dfd8c3a015460f910d184213c47d94c2d98f6015432186170cba2104854805f185931160a28d6119ce31146abcb8b053633a2673cce718ed35464238bc299cf339c6834d33894e2002683c14518f5339e67386170c86051402a865d108242a402f8e49237630b2673ccfd028a348c662c29919bd311601f8d1f0c2e190c02a859f0b5a0fa428e8d650cba210c420904f21523e6402f8c1d188a0cdc6fe4bf38092472a0a2c14517e61ab432f862900aa1cbc3968397073e09343088ce7114a4d8c03d88c906f60f8c4b74bf397e60e7c0a2813319ce19341d486a305e6331462f4ce78c521cbc1d4872d072e093430886a900220b4c1324cc5a89e0a0462d4bf38d46320c2558bd8828b1aa45f9814517252fce314872f0e5a00fc8f98513011a197c3b5451387520e5c28941459706186c0a28bf317361c045cf4bf397322e0c20f80550b4e167c2d686e5173e1c6428e8b8b0ab6097627c852f16c105165c18055067e1c4c5b58b8b0e2a1bf45bf8b9b0a5e410202ac25d17e646642a38055028a20fc8848c6d16de110c63b4bf380aa05146368b6f0872319a5f8c5b10b3e12541658492907f0e5c2cf83a50b5a1b7c41f852084bb097463d43779eaa2e1c21b8b8284bb051402a8c6d088a2dba02ac14507520e5c01f8cc500aa4d84130919904ce18bc1bb8d3b1c2a384c12e80910a2704dc169425d80ca018c1cf83a504020974680437780aa466401f9361198a018c032814506ee476409b809118ce10dc21a8d61040239721bbce1519cd01566628061028a015400c872f0e5a09341bb8e1517e234cc5f68d3b0c52144c3084bf1998a051402a83771c2a0064397872d049a339c31487b58cbe18421bbccc500ca01545fd90811a0e0ddc03080630f6a02441cf83a517e210ec5f9820106b51ed61bb8cc500aa2fec6c590811a0e02441ff839f00ca018c1d284a30956355c3238c7b04ba1ed21bbc145198a01545fd8d8b2102341c04880611a662fb41bb8d3b0a27191c2894d0787520e5c92c4513894a350a0ffc4a117f901560a283a9072e07fc048813718da144c21b8c6717f601541694d059f022fea289c145198a0184032806300320e7c397872d074a0934682851317ed3416636872f0e5a093463d86290c22191c2558c8283ff0e7c662806300ca00640a2872f0e5a0e9412681ff06ee34ec289c6290c2219241b24377998a018c0a28065073e0e9412e8d0104020dda12ec36706b507fe662806504ba110421b87b506ce0a1c1cb83a5198e32f40ff85128f6b0e5c1d28377040207fc67e85138a260d121bbc1450b3e16b47098d070a8e0fa43da425d998a018c032825d18f619241cf83a506c909761cf83a9198a018403282f1010a0064397872d049a1844314825d19da0ddc9ea4cc5807e05141d48397011e33141fb860104ca099c68287d905a6354470986a91ac234ec21a8d229aa3023c1cb83a523661c4c6a6cc7b1c2e0fdc6334d05872e0e9469b8e1523661c4c69d8ce79a4610cc6a84cc5807e023404783a90b620e5c1d291d5267e33146a69377233133162d883a9007e02348ea933f0036023c0a28397074a093469b91290402331494e91e704c1331601f808f028a16c41d4808d23aa4cfc69b820121fa0e7c05080fd23b2502c6628c67086631b2662cce71a0a09fc662533f8fb204d405051d5807e023c1d285ad049a00948ea8d4d0fb247649fb81b502ad353601f808f028a167c2d68d3723322e042a34d37a67e4fcc69b84331a994fce22384351a654cfe68b8d1b0876347a8ecc3a9072e0984133862f05a5475687e912902ad05160a28c6723b247549fa83a9072e4cfa9bbc51323654cfe5fd9259210147660a2918f23b2))))) (q (q (q (ReplayFast.packedGroup 6 0x91e0018bfb0cde0ea41cb82d305c2091c6a142e180062fec9fa80d12101091e337800317f60ea41cb824705a50b7603081310132431404490871ad633ec0ab424780062fec84080d127ea091a143c00317f619bc1d4839705a600bc6c59199231e191c14391630a8e0344048818b107d07fe25181fe850f2e1c12ec4a1172d017e93f858c80b72fcc3c0405580ee0ea41d5839f1c920a6c6af402f8cde12dc0018d8b005e463c027c64f0d6500be0178c83094231b2017c0031b161944323802e8007017c881800300be463c017c25d23d5000e02784b717e200bc02a83a9072e09340018629231e345c5c3803f23e64d841438d3f05a611c416e8d430eaa016a16ec72f0e5a191c4c88610850f00bc8c786a71a91000e001805e80b712945f64003849a000c02d8287172618bc887833685af0a0c5bb4287850e31fc1fc872f0e5a0934317910f0c22193c67a828319a50a1e12682871a4e18bc88787dc850f015431b804f0c2e1974421904f1fe2019c01f83f9096e2fc41268287059618bc88787de850f0e5c2cf8bc705ae12945fc405b80060fe402784b717e2015439783a90e5a0e7c1268d6d1a460b2c3178bc3221e184467684731996193c6b882f305ba2cc2001c00318f6319c01f839f074a016c0338363011e43f4100835e80b7016c033824d221e18cc32b905d227a169c2d683510811016e0278471007e19bc1fc84b717e20154397872d0b3e16b412686b30c9e1844319805b19ae0a1c663851d09f21ae43a28b50850f335c033859f0b5a44a4605852522a1016e033863d05060a1c67b8cdb00b633a40fdc201011d016e0fd8d688007016c1fc804f00aa1cbc396824d171e2e5c5c186130c9e0fbc23886110c662e64170917310862104827885d214635a4203800317161b2c2fb8305066f1e8c5bb43058c9e01cc82e85290a961bac5cd42e1971e18f431c8b7717360d4c72442d7826202648648089004a05d47f941fba09e210c8b9405b8cde1a2c993804f805e0154638805b0cde013c0fd82d71a76348c5c7861b18be308c6a882e085af463c5c391f30d46144c1238d4283f7013c01781fb1a760b5c38d8d4885af00bc680802f052e338a0fdc04f231e33b414091031995013e02782d703f50bee031830483f700bc63682e103f62e5a170d13b19050b5e0278c7105ae00bc6a186a51a910b5e881825d85363d02027c04f18bd091e01f868b00aa0ea42d3839f1976358c0468cc117da0bec03182e113e6090c0788ad2809f31c402d866f00be013c01f806727ea04d42899193286a0992027c04f05362e0a027cc7100be18dc02d86130cde0154423824705362d942a78b990a920fbc31b8055183e2dac5f9804f09f2109c5cd828306a62dda123c65b1c91017e0178c6c80b700bc02a805b1a2e34fc3178ce30d5234ec1238b87007e099c18b82991a020fa419b8d4700be305a123c6a91a76051614d8ce280b709341fc918f028a348c6b6862f221e33b46658281171e00fc03393f500b6099a0fdd1031f0d05168818c5f0506316a02fc617183e16cc82785f522dd00be12e82d7028a2fc402a872f0e5a0934017805f0c52191c3b586110022468c133869b07520e5c16981fb08e226420fdc0110b3e33c41239189199e0a045c981312522404c864405f85ae18ec238847300be35b41658bc280bf00bc16b863b08e6205c02f82cb03f5017e01782d70c7611cc02f463b805e1d9c31d82cb1786128c40b8ba28c771d9c017863b19da2f0c2518bf72312332c1408b8f02620cca31dc02f0ece017e40b84a30c7601545fc840b17c60a645f3835306a22ffc5ea917700bd205e8c487df008a24dc65a829b102e2dda49bc04505120a0c5bd881780c204c404647df976a0a0c5d8476785ae1f7c02a876719d91f7e3ef82d7028a2fc402a80a307520e5c16987671ada0ae458847df85ae00bc02a869d0ece35da205cbf717c60a0c5ef402f85ae05145f880550e5e0934250802f1af60b2c3178689179611cc2058d710ecf18ec8b8440b8e5a264432f92b0805f128416b80550c3611c43b38b9700ae00bc20587d7209e1db442187df19ea048c14b82810106343c66991cd06a230940eb8c4c8fbf35c431d91728ecf19bc250814517e21acc01f83a9072e47cc9b084a317fa0b4c3aac061007e167c09890c920264ef216bc1451a361d9c69187551a4e1a6c16b4755828a346c16b87550cde1d9c69186290e5e0ea43968397049a191c308801104ca0b4c3b38d230c520934396872f0c8e1844008826704ca462465e876b028a2fc41d4859f19be0a045c18131277a404c68c4755828a1d5468d4767828a346c25084a31a562fac8c487dc8eab128c5f542d7894234aa12ec14518e1091e2518bf883f7128c5d1414583f6159c0a280550e5a09741238d23171e015c16b8633067e465461086e30ece079427d833904121d546858d75050a0d6466542d7828a091c691825d171e07ec02a8d7309f2158c3e687d3215241dc88894731aea31241ac91ea848f097416b824717050b5e0a281fb0ace09743968e4905ae18cc19f8339232a1b8a16bc14503f6097431d8e490c2e015416b862f17e6384c14d8a8719ed0b5e0fd814504ba18ec72483f100aa0b5c5cc829b19ed0b5e27c8a87173e1c142138b9a84bb051412e833f07d231ec3ef82d71822) (ReplayFast.packedGroup 6 0xfe41fb8007006a07fe1f684fb03fe23f463584330c2d13ee1fc8c6d086e10cc0028c7a83ff13ec1f683fb07fa152c0ff85db0bc216d20ffc3f90f4600140ff454b87f60ff42ee85e30b6913ee1f683f91e161d9c21a86171e3d0fb62a783f907ee319c77f8ef118ca10ec2a58ef4806b00d41fb83f91de2001c3e780051dee110477a84451b6a00640088ed5011e0fdc10082991dc900d600387cf000a00641f68439086a10dc7878f171b7a1f747758035014604dc61391230f161e4c73c882b10f2175c8a4832109f500d600383ed086e1f3c0028f0f086a3c5c21c8dbd0fba3bac79380230032004400f8e29006a205c3ef9123214a022c73c8ea103aa051c2fa882b0bae13ec45889a127061d2c4d545f58bea4d3c829861c8fbf001c3e7800507da10dc7148f271e1e3b7441f82b90fbd20fe00383ed086e1f3c00284391b7a3c3c09a8e4d1dba3c9c7148817006a10d401180190022007c05b87710fa2187441585d709a2268230ed0010bea452430e840e902f11dc3efc6ab1e411f7600c801103f50fb600383f90f9e00147828f0b089a3c0c1fc871d1dce0a6476b400587f2001478086ad1e1500163ee83ed0032004421c84350fbe3c5478f8dc305221c4c79a8f330c3a1af435186a9011a023c87e8f2f1e5604d40ea8ea51ca6016429d80048fbf1f7421a87190d5a3c323eec3f71dfe1ab477947cf800e0fe41fb87670ed61c643d18ef108763bd23d1c44708663c0a3b5c3f907ee1dac778843d1ded1dae21984491e091d9e1fc83f71dfe10cc785475588a24bd23a5c5bd0c1a182430083fb0c1e0fdc3a5849b0d92349434389428e970fec1fb83fd0b7a149424d81590cde17de2fb8bcc8cbb436c61746338c66317232dc24904960e32323c3bd1095185e30b8c6f18e2152c78a463b87ba08fa31bc3bd06160dac5e84633815e487a2a7c6330a9e0fdc2ee85e318ce3194810463387ee3bca2a5c5e10bb640822a4c3bd07cd13ee458802912d101e61dd878b200211d4613403189862242003c0311336001c27d899500f2152441585d5096e152c25d89908bef40ec3b74079800e0fdc77a85f710561e2c8008079184e1dbc2de94248bef00c42e9899a89f700c44cd800707ee13ec77a90ab0beb1e2c8008bcd09fe452227dc3f709f63bfc3a2896e8063001c9458031132216e426685f482971b240ac8d3c8063229400383bb043600441fb801f08d602bc58b80dd0f2621e48a486c9006226543a18e3309f638f2018c3f707fa3df2003c0070296265426c80310ace17dc4c88591132a083c4648bcf04db1e4c5c2414b8b1600c203cc3f707fa1e2c8008bcd2292056436485248063001c2b385f71322083c4cd85d310561e2c8008bcd184e30bc8a4876f0062028c23780a9126619bc23b86750ce21ff426c84df09ba26542c7888707da008c00c801107ee007c4648c3512c21b4c8d7885519de023c3a680790e95001e2b385f71322221c10783ed0046006400883f7003e26642c2899b0ba620ac3c59001179a309c61791490ede00c4051846f015224cc33784770cea19c43fe84f70d7e052c3a98995103a001c2c188c9186a25848d78cef011e01e603c826d1bb1185e2f28c8f0c7117de30b84b70bee18dc31c899b0ba6517c319882b0b7a1e2c4ca84ff179918e62f285d90bbe32448104637896e1684319899b0bca323a319c3f707fa174ca2f882b0d921e2c5e6815909fe14944ca45f78bee185e1fb85f50b72266c9a885d28bef17dc4cd85e50a9d17de25b83bb07ee175ca2f882b0d921e2c8008bcd184e1dbc0ac80a30cde087c4ca938323c22584464837b06160d141de896e8beb0fec1fb930f092a19bc05185b3a04a1dba27dc4f909f634f22a7c3f71dfd152e1fd83f707fa16f428e90e3092a1b2433780a324211526800878b07ee45245e686c902b213f429189948a272e347b1447189fe103a213ce351d6e0ad47d0440ba34a1aa4168434f869e44d2204c06510c9101e27f8c1f0642414a1b1c3c124610cde2dd90c5060b171c2f541ff83fe3c5c786843d1e050b86782828f1dad0b7616e8e9d0a663c2216ec5310a5e3a8a16bc2d71ce613e473d42d789fa13ec77d42878946394212ec375040d091e2c7852283ff07fc78784411e0107fe229843b1e0905162db85e880ab013401787cf263d013e8cc86df0a8d00be027802f18e1013e6828002805f00bc001919917f642042a3805507520e5c0a2818b009d05161cb83a50dbe0d1202ac0030a8e4204017863517f60ea41cb85ad07d22fcc3c08201009f4964048402f800600bc02780552482000c6c58d3b0c9a338c1408cc080ab013c017814500064664027824d0c6a443c32d8054809f000c0178635049a21bc5c3402f8006362c31a83f70e5e1cb4017864d2172000c5fd84b723164202017c0031b16013c0178bfb048e191c0ff8d6c848f00bc0018bfb094235ec0ffc6872101013e32d80032332015419b402f896e000c6c5866f005e0a1c0ff804f170e00bc14381ff171e2dec16b802f03fe000c31a83f70e5e1cb485c825c83ff0a1c0018bfb0cde0ea41cb82d31b160b840ff8651048e34ec67182831981091e0ff800317f619bc1d4839705a60b746c58651050e128c20541ff80062fec33783a9072e0b4c12381ff05bb000c8cc804d07ee0e942d6824d05b9)) (q (ReplayFast.packedGroup 6 0x1ff4073853526e2261a1f1c3e3077a1a94306860924621a621f1c6a5096e0f8c0028b8687c71a941f1920d11890f8e1f185670d461a9425b868b213217541bf8829105621ec800873b0e6a1b949cf43e3806a0ff447183e312b90ff601886a5096e173401180110c1e0ff40ca83e312ee4b84497934309a90f8e35283e287fb0ff447593b310c90ff625b83f707fa16fc29286c9076a497439a460f8d4a12dc34586010046004430786e30336235c47b897f22f2246246bc16d0da23a6244ac60d0c121a62446c5cd09a9125613382ce87c7183430483630d3100c601883fb07ee0f8c5cc85c1111a500424a869d1f4a3fac14782cb1d6d22361f180310d4a1824306869906c61a94002896e87c700d444680310d160fec1fb90990baa0dfc41588eb20021cdc33790e311ee1d141b983e2911b00c43528035000a23ba018c3fb07ee12dc0189401006a12fc477433782060cda3e7c103200900c644687cf0d0e19bc34588d712c200c443f90010e6e0ee4261889480631a2c961803091af237446b83b927964b0a446c7cf0d3a12dc3068609111a250c34c810307ba23ac5f5823a97db2fb439b488d8f9e223434e9179150d2fb61dc892e97d7024c918839306a20bc24a1c3fb07ee250a5f3c3fb07ee51a2176c3bf18de0bb25f1cef328563c425efc02f059d219601a886497ab4b0c48642ed8bc20bb48184bcb87f235325e1c03511ad04960b4812486ef0ddc6b34bb7876e0ae41114bb189ea1ff248cd3db12312406414882b10f640049618900922b00bc1d48397059d224684c85d506fe0f44415889111ae329448a49438b82250a5d1c5bf266926660f18e6a91932664464476b8ed60fe41fb8ef31e0210dc78749998ae22662002c3f7000a3bfa4d0c3c71341238601a88e097370fe41fb8b9b25e210dc5cfc4451bed2e6e1fc83f71f8e1d547ee4b9987f60fdc351869b28012e5e8c185d0972747840b48de4971f1fbc4174b8d884212b25c5c4bb0ba92e1e930896e970717342c94b77930e10844b7488d898622325b5c5bd0a492cc638486b8950f130c4504991897612fc4c849ad805e466a4d5c6df0b1e32524d0c0cd205123f60c2858f11f915761fc83fd0b1217242ae499ba69649f42824995810207ca468c8d11f1a37c206cc3fb07ee1a1c06c498d9b6e36d421b8dbc92d3247c4c647b381f21eca4b0c3fb07ee17042688943819e12524a0c66f093524de2008ef2923f0dcc8694911877a0de492148fd87ee0ff49e0486f877a21ba469c5c125a923466f6844508a23eda458c4391b79221e7a48f3f05023742437c30b06d60d12432c8f30c1a180400883f7003e038c34488dd0a8219e443b8fd91c7e1fc423985d690bb1084785485589764b82002c3f91e16001421b8f2689ff20ac3f59288832f0fdc77f80230022065c01a88f709fe39fa425c3cf212d03662e080d9093521064159001254d20fe26485d4902f06840eb824301ce049a3efd0950b9d1f7623084bd2491001e00388ee8f471184a16474b851e09dc7c146398c72234c2b989ac8c7315bc2bd88d08c3b0f5c8f2455d837a15722f0c3d521650fb61f6874b087618e430e80050bc118761f6874b088218e430e83f70d5a3bda3a5c3f70c720fe4778463987da10d4226844707f20014782461d87da0fe478583f71cb1185e2e385f58b7617aa2f0c3f907ee17847e584531f8d1786220843b1fa117761ee93048aab25dc200897e881716647f943ed8bc21804008855504ce00641f6808f0bea0dec2ee8265005e023430b87d9026a1a8c013840b0c3a09fc774461d9f0a12ac72b4617802200641f6808f0aaa177430082670c120dec30b8433005e0fe41fb891f1f86466c13f8f7e8c2f18040088609005e00641fb8d1d1f72466c13f8f748beb0fdc77a85e1086e3c5a2f0c3f91e0517761fc83f70bba17d47ce45dd802200641f6808d07f20fdc7ce85dd026a1a8c72d84ab1f5515561fc8f0307ee15542f085f59f4e10dc7ca45e18aaa0fdc2fa85dd002200641f6808d07ee1f6435484d105a238c47ca85e11f5117d62aa801907da17d43ec86a927cd17d61fb85dd9f4210cc7ca455587f20fdc2ee85f50d521a9c2aa45f587ee3c5c21b8ef48bbb0fdc2fa85dd1e2d17d62fa86a3002200641f6808f07ee185c21983750c39185e75b828b06ea3f0a2fac3ed00320fdc2ee85f50c721f6416886168c731ad438d861d08663adc1458fc28c3b3d441458fb88c2f004400c83ed011a04d430b8f5d0956395230bc617056e0ad471d4617802200641f6808f07f21084a2189408beb004400c83ed011a0fdc3598fd51eb63fb43ec84d1056e0b4471c85e188ee24e22eec437051e3d422edd1310a05153ea0c844308b2113c7e544fb886a11046fd43ed87ee0fb427d8443086a36d22a5c44d1c0513ee1f684fb07f20fdc2278ef089f70fe46db43ed87f20fdc77a8f03087236ea1f1c3d307c60ef495388e2866f0f7480241ff89423cb2001c1ff006a000c2dd88ee8007000c3a18f1507f23c2c19b803503fe0fb41fd83fd0b6a171c48884a30942493219bc7431921000e01a81ff07da0fdc47784cd09a626444528d3912660f1c3c883370752000c64886ab059d0cde0ff84d3114a16ec31c801907f60ff42a585b5066e171c72980f112210fb610988ee83ff0fe41fb81fe806b) (ReplayFast.packedGroup 6 0x1b66271857f0a3916be00183d9054a0c2c80c8d4104320e54870802500d216ba31cc3a107260d02065c003017e032a304c003018e21c2300ce9b1b66075c73843f9a80a0fe22aec0030c5e2d72013c0030e9e009a1fdc00d21f50fe65ac8b5b0ada297a1fbc6a502790fb636c83ed1b7a0a0476543ed85360a0c6d743778b1a3ff484e42ef86da46d200cc53909524612003c37526b100161ed81bb06da4702001c007000a000c48683d1042225bc1f6859112d2163c4bf8589130e13642b39185070212a484b4003800a001c4b783ed0b2225a42c7897f000612fc1f5882910f64c2c2c68103129d0046081930a8007001c0028003127a261a001c00711c20bbc4bf8377121a0f44001896904260014304860107f200640088569058a2e741ba81a10a761b941b08c6d1e063c2c8cd8719011a43ba1bbc007000a15744c3800312d223842b485d31056400441b859920264a9c4ae42ef91fa001206fc4d90b9e20a443d880f0e7a1cec29e83891a6503662ea8035a71e20a2002c0df01b2159c01a8007118a23ac2b88577130e25fc0c88ba312ba1b241da873510ee1fc400285d481b300d400388eb0426174c414882b10f6400400280d90b3e16fc2e0897f12ee4a9c970895d125e001c80c8766800b00140038a8681b3001c00288a1118a0fe400c801101b2022c4b78b7700fa36da06cc0070ba620ac80087eb10523ffc01a88eb0426001445083f9003200441fd83f7116a408464880d9125e2fb42a0866f12ee5004356808b06ee25ba06cc2132042001c1e380d912ee0bbc31c80a3112122d600385c926da24323b5c6e51711170e414855590f616322a2c0af1c35144e08183dd20bd00b61b790568047129484b401f87ba4882002c005000625a447988dd07da159c00386010046006400883f7003e25844c8897f12ee15542e788ef10560f1c06687eb100e089c0ac85030b2a11e433782d120522fcc0478cef0a2500160018969006a23cc46e83ed0b26159c1fc83fb07ee23dc00285d30e3a1c0c38c8829105600b43b58bcb10f6400426888b50b864a9c2a291b511c523ce46e88e12686000c4b4896111df0fb42b3800727d5238601a800711d52376003896e8ecf16344a740058ece001245ac58d11c122463378c4090c70f4c431436b86d64222320c3d52079065e06682cc800f001c06dc3bf24a9001e0018969091e224406d9269000e12dc01a88dd0772175441590010c82150439a866f11e62f9c3a28196912300d40018969000e134425b848f11de49a445a857b0ba220ac80088f30a822372431c36b2381123e1e0925485d70f445d2429380f60c0c053427990c609e4145828f04ee3dc213cc2eb04f20a4a1f2c74507c900c69c3900c800f00c44488007000625a425f848e92074dd48c3448f8cde123c00383ed0ace000c4b485cf1056190680087370ede0ee446e448f8c82123c00348a58eba1cda247c3fb07ee50044a183c10b820fb4001896900323fcc89184bf07f20fdc5cd86a7091d001e00189690c820fec1fb89330772001c452803511de5004337873710ee1fc4480c4c30ba923261e09186800f411c003464180621904448489585760ad47d148478c36211a448c7450d6921963a291788f9f0f3c34980f3247d18e61d48bde8c1b10f422b8df487fb40cc2a043e38e8617b21f0c4d902da514a196c28d04ee0a3c6ed42ef8032009c8108397075200bc16642ed9e723d0c1408dc885d73d8413e8f8e83fb1c7c35c40318062037e0018968806300c40fe80df0d16219445085d5170e25dc41483fd26e24154073937e81bf1d14930860d0c121a6417683d703fa21941f180310c1a180406f82eb0d3a4de434442eb803e004406e83f717c600d447940df85da0f5c10a81fd0062008c008801f078245e48f4869d05de037c66888310b32167c2df900503360bac19642ef87ae08543008011122a0a941678cb104cd0bb60fe886507c600c434588911e2a31bc63883c10d4224047878ed921320f2c1e883cf07c2240c14182a5069e3b1a0fec1fd10ca173434582ed112a2e1c1ee87cf05de172431c88c8970f42641e8890c85db1834304869905da24663a28362920324042ea42ed8d162194018891907c618343048011003e42641e88bc30d3231c4081813f02820bb407149198062219434590990baa0f441e783fd121a253c46bc10326e10bbe43280310d16173c41483fd10f617245ea426586fa47a20fec6090c1a1a640fe82ef0206039c43283e300621a2c48c92bf0c02004476c88d704c92466486897704b2118483548d784ee0a2c1be8f6e84cb099c75b41fd90ca1a2c0fe83cb213107f601886090c1a1a641f1813f028221943008011003e24645c3826501c6235c75b8599202607f44ae8257125d07f68ae81fd23d115562aa896e970f24e449ec96f0b120fb248cc03107c604fc98588650b9a172c48c88d692730dc481849198c12183434c83e3028221941fc8c711e020bb45bb48d78c1a180400883f7003e09940718eb704261a246388ef31db23c4481082b70b7e24e449984011279219601889908c1f0f04927448f9fa63f7c21c8e0a87c712dc34593db07c50ff63458829105621ec82a873f0e760e244bb898708c2123c25643e387c600c425b868b213217544bb890d071220a4415887b20aa1cec23084b1095a))) (q (q (ReplayFast.packedGroup 6 0x239a00ec92b049e190408e8c911229003e495824f04a2093400780170c8204741df85e1122a0b3434e827a802f09341288197110e239c484824f049a4e4c43f879718f9003e495800f04a20084126801d002e086c45488c1272620ac176879310f21dbc8a4866f0d920b447fb80dd12b206549c1897b0b7a313c95c898917ce260a176c251049a309c61a80a32046256200bc92b049e094400b824d05da190408e83bf0bc2245416690c511521a748bc42ed9256230444e88e7078e5074176824f001e005c03d808918d609dc196871b1bb931ae127824d1ba637143538c6a85db32c4007801701120bb2658c24f001e005c126827f05160a5c0448dc499231a746484197878e065a495c3bd125509ee1278ed1049a3b04098827b1b850bb6127824d05da09dc1468dd6995b1e2c654c82b120104761ea811c994b0ecc58b4c9f89de485264dc509216d325e1ec8364992b161c89f4c938d3e0bd2647c37526a917e636786cd0bf1322e3c5882b17cd321e2998bd2990715bc2e94c7f87b64b922f3d2c50bcd0d261a4871706811bfe38586ff068d30c62678c4c97831d0c5e042b7986238ac6168e1f056e388263ec25926664b0a636ce0f1d5a075c74b4c518b8a157a492c1a10a7d22e62e2857f0bcd221e127825107ba31da1efc5770ba50ef61e983bd07be005c007808e87bf434c92983df24c10ef6636874524a6024c1e083bd1172093c1268c51110d22e649292611172093463e49258d92003c010824d24c2065463f90ed124931fe1268e83056e3a1263ecee3056e3b02635c2831b9d221e635888698ef040c1784c719e760a0c7ad4c6d849e003c00b8c6d18e23b0c612827b06fa023c6d84c71849e003c00b827705160a346d78ec506fa023a636c24d049e429c00780171d5e3af475882810d4e36b4930808e823b094412983bf283a04741d6499b89b2266a635cecd04f636fa632c4190a3d31861e690e691530efc0078251049a0074454941c98bf1c7c35d4c5b8e86185a62ccef91de2315e2558e4498a31c5435d4c4f8e863122626c5b91e791aee35d91db1d9609ec75d4c49849e09347608ed104ee3b8a622c78b20024d3c9a68eb290fb093c129887c987b06841b08c3b8dca2f4a61bcc9f05c530ce2db858b0bcd30a66148c331d1e112c7444c33887210fc7454c299b3a366c2198d9e91b3070c88f48b9924a22e40b388d8984b30946144c31985a3af415a8ede985b0aec15c8eb09853093c1268eb31d8a09dc7694c25849e09349f68ec2925f0bdc49782f0984704b497c85d493b312ec4ec4c1d89f637d2608c2f726562582606c01300120372605c9ab21023e2a5f8c01300122fc2603c30b06da0d122cac47b0b2a140a5b9c5c716e52ffe1ee886a8967130421084b297fb15bc26585d697f306a42b882c497ef0f74081823a97e70f745e54bf18b8e25dc07f823c8f2b4db43ca890097db4be4096431d863a4a9a3eec2110fb92fae80292a51279006e00d801515fd2f9e2b885d2893f127c25087fd10fe1cea3aec75d254d2f0e9748bc317492f8e152905f05e240a42ae82cc97bf0dec1034bdd8f1640049b74b918a422e4428e4bd58d2642625e5c5c710d6000c11f4bc78f1640045e6901b0e692f16a2a909c933705c44cd4221835208825e1c8090f312ee637a81c325ed2ed604c804300052eb68028ba3871e08b25cdc60506de0c2c30385fb11ed2e661a38bfb043d2e260369074970f125c5fa8eb6812b2f3404a8c2696ff136429f4b7b874a0e5c01783410dc52dde2e2914096e716e426785ec867b06d40df80ca85f30114163833d05f1000e001900696bb000c6814b3f8006507a57fc00319e52a1e0018cbe9323000c9fb49878006343236ac0030da925fe001932492ef000c6b5496f80064e724b4c003265125860018cfe92bb000c66a494f800640424a1c003228524f60018bdc9267000c5e2492f80062d72486c003177123f600192b091ef000c64948f380063182477c00318f923ae001931491c7000c830467d800619f2470c00320c52376001929c918b000c62c48b580064552450c003218118460018610804b000c0124871a0e6181423447b5826a358a3b3c36f2111155626c945286bb010420b41f583ea21c40178c4519360a3c66d431fa2fe0d7a18ec55510d907d663d8c9103ea1c646488871063a1c342cf85ad06ba189c28e876719d233dc18f8b7b19be13e42278b3e8ecf00bc3b38b7f05162dca1aec701073e0e943da824f06b91ed6001872d0e5e1ed23b3c02f051a0a5c64d431d805e0e5c1d2831c83eb31ec4388c91005e0e5c1d281f5063b1c341a141f5992221c463d88b50e32018c38683970b3e16b418e86270082458c20d852103ea022c59e90e8863b000c1cb872d063a00bc39783a90b62167c35386ad0cc2197c16784931142122430887671fe600749fd48b5992221c438088b4863b1c6418b870d063a00f41cb859f0b5a1c0445a806303ea053c874808b03362cf48b1851c863f00bc66d8c97063e33da45ac3a5073e0d7a18ec02f063a326c6568321180d228657f89251ef234da18ec31d063e0c8c6084767805e1d9c64b8bb5057633c2448c065225121c64388c5e8ecf00bc44887671951224615b82b5178d21c64388c7b051e00bc62b48718e3632423b3c2b917591d3e2c987170a49) (ReplayFast.packedGroup 6 0x3b82015c02b1d9e12840288f1d0e3e00dc6e080511e3a46ec75180531cfa051c02d8efd007200cc77681d9080e32c2029c0371b82014478e91bb0056014a028c02b1d9e00dc6e0842d1e12191431483170066016c77e805100c63a8c89787db0ef6449473e8053a39a0d82028c0371b8218a401f802b1d9e023c1bd8ee104fe3bb2019c0371b82016c77e80331e3a10d42168f08806700dc6e080331d7e00fc0288f0900ce192c863808e80a300dc6e080331d7e00fc02d8efd08663c4c35187b509f100de0158cc080670a1c015cee100563afc0198cbc805700ac0198dc119123b8408f811b1c5a3944022806b12d500ae01b80331b82016c77e84891cfa00e477080571ca2014401587d70eda020c14b844f196900ae7708053194e00cc6e084891cfa016c77e8c890c3600ac78e87131e6211c460f828d08ee10e475f8e2d1e120114039896a80af00dc0198dc100b63bf42448e7d00724714784843900ae020c3b4904f183e3cc43868f3480a73c4c01980b700a6195a05bcf131b82048c7704053806637041a88ea300a6016c77e844b006e122473e803901061da48278c1f168100de0198dc1091239f40f181d70a1900ce02d8efd091239f401c8c8912ba3afc2488e2d0ac6394401b8ee11ca238b4789805b1dfa11cc15a80b7027e1dc414587d11dda00cc8a584471e3900de02d8efd00721aa4794847705763b8405b80370ee63c24426913b22563cb201bc2bb00b63bf423b80390f6e02dc21a87731e3a1e8438980371e61158e2488e2d00b63bf4644895d1d7e188403284891cfa46247708f2d19463c4c8e286a91e123ca423b8847225610d44268f1d20fe1c4c2388f308923019401d87d9092204c48ab44919ca200ec0328f130afa3244751805900b63bf4644895d1d7e188403284891cfa107c21984911e3a07ec2b1449185ba12422b1cc8912ba158c75f457d9912257475f83510ac73bb41458ee089f33314728448992e612246e084f90a52437c16e83510c29122627c85291122439478e848905b913e631a8b7b00b63bf41a88ea30ac61f4c83b871f0e2a3c74798844f03be13e42be456380b63bf438f87151e3a158c7984b7b881237025a0c7151e6118d631a86578c2a370231ac48900ca248c1ec91b506be00f41278065062200944918c8912ba3afc4488f1d00b63bf48ab80fd16f6332c20f84350ac22d0412b8b128c2b3bb414b8ee08a4f012c8b0450d999e3bb214dc29b1dc1128665c8ebe850f32e4767405b80b63b820ffd1031d9d016e0ff8f2519a63afc0268cbf050e3944030805b03630a64250405b83fe32fc6698ebf0c6a01342a390810362016c84582668363334c75f854709e206c478481ff1e4a3c7422082871ca232fc0308635009a143479886150e4e469c133808f1d460c5c0ea8526836332fc0ff8f250362195c6634cbf997e3702143c2871d7e334e0ff828f1e49333e1a88ea29997440c78442878c6a01346448cbf1b82332c0328055050e26b2665c1ff1e4a331e1418ece997f07fc14d8f24850f3c243288cc483ff3b840ff8f09085a37048e48cbe83ff07fc7288287198e3c4a143c1ff050d331e3518cc589563cb20ffc1ff00c201ac6e08cc19d9e0a0477041ff83fe25ce78e87191e6912860fd8eec83ff3b840ff8ebf094237046448973197f0a0476744a18ace013404786291ac6151c1bd842d1e12128479686a10dbe1c920ffcee103fe3c4c1468dc100821ed20ffccb91d9e3b841468dc1085a46240ff8f08997b0a346e04cb5996a3bb265cc2771dc132d638f8f1c99631c4c7984ca78d523ca2250c4a109563c4c09a8e5099471284648d07d1e11322e377831306bd14160b8850485231c94148872a9903133486c4c6b89c64c6a5d1c23d047616645d14c4f8832106c24384810a1216d25f1c03f2379016e1f4805a9793322c61a4bb985a22e068cc849696ff05c42aa4b7b87b20e44188831311ba2f8a46ccbb9220623625bbc2370baa12949614b3f9d0e075c6f74895912a38ba4d5c4d11ab5239e1b788e693132ecc93c49838e5a2dea4bdc56916fd11c601c847089f7110c27d46138c26445a3aac4490ea925ce01791d292d700bc8ce48b98b6e22e246cc37511b10bee01e82fa92d315fc5bb401b801a006a1b5c3d306d51b662db86d8806f0c8c01b432d87360cb24aec02f234918a6314935a92b3093c88746818d02329a4a1c3bb26dd24ae2de8bc891ef0f6447b490987664d32473c3d912d12306108924891534fe4640489d878a2cfa443c36f12851d8e1e7900a8c83163c5c045e1904a500a195c02f065511f61bd9262865b0ea44ae42ed86261b1a13dc2a51945094e7c58bfb1355094618881b521b904763a4917881bb1d249bd401d81a2441a007c92b01b6003a00bc3b50e6d003e007892b003a252c00b83011139005e12682d1283a0f1c47380d112e6313c4c493931056005a010c3ff10450076337800f1256007405185b311ce033444e830112950076337892b04a2093416683c70786239c4ac93930ede20ac43b8763186a230434389730042227494f8989002f25ac26285d4801f24ac007801d002e093444e80dd283a0f1c47393931056313c480898881bb2274128824d0cde1a1c4b98021059a028c99d847d04a6093439b8731076a1b2466c895880430ebc1e387372702)) (q (ReplayFast.packedGroup 6 0x23d41fa83ef07e6206c40485010d92140c0ac87e502d205c4a2e886f11792abea2e88ce92971f9447a8487132223e4a2e8169119d23de10784b911e11f9647b88c30fca494448547e591ee230c4a58211090e261447a896d0ad60fbc1fa83f107e61ff44c8897f0fca2aba4a5c8f7118625b4260894a955f0684402845d0a0601dc1ba944092a306840738aae91ef121c4c288f711d2083c47a816907de25b42b583f50a062544402497f87ea25461f9880091ef23d4243898512da15ac1f783f512a223dc4bf881091ef121c4c288f512da15ac1fa83f111ee14fc48581a10b8e2c024a8c5bb11ea05640b68c7912b524c61fa83f1176923d649888f512fa23a424389850b1625b41f9895112160844945889f01e22fc46a949518b16316a47ac9310e8e25442e3811d245223d24a8c9310e8e254430788d492a31d1c4a8945d0c1e12dc49883f107e630ec25780f1196130ee1088bf1913a1fda4a8c9310e8e25444b092e711e925863a3860e92a312dc1e8896109a608444a888a3111215cc0d4899092a31d1c498848711f2269c08e858b123617bc1e884b712c2499c456493192a221a449849519262083c2438951134e264c4668bf1127a245c12281a1132124f61e8893d174925463a3858b2452171c933820f090e0fbc1fa83f107e6254448d890f116e223c03e85730ffa1f94260845c92a3121c1fa83f307a21ff43cb936d115a2e944444931841e121c4b6897d130a24c448585c712a2230c2b9899103422c024a8c5b702631d0c0984931841e121c4c283f307ea24c44ba85970f261ff43cb83d1174a230c62e894a9263162c498890b07a2121c4c2820f07ea0fcc1dd87fd0b2e1e5c3c98ba511860b8c80a81a102b209724a5d29f113d24c62c585c7178124361e8820f07ea0fcc3fe8597129621fc3c981a1186a259461d8862890f161424347cf87ea0fc41f980f1121917c696184a504b1121e24385c50be2121c2e292d312da16ec474928b113e131c65345f1978225d2243c5c5090e1d1c2fa448787de121c23585f10e8e3c7c77f92232122105c793804108b2370a2f8c5f1090e0fcc476865d126232241df8749114648c43e789508be312dc2f84cb189a6222a653c3ef07e618ca27ec4630779121e3a385c507de3c7c77f85eb244617bc2438415213626743188e7f09fa3cca651c3ef07e63246946854099131d1c933499187ea0fc44c84c7181f6101c46942dda74e0b720a2c58b0289312626685ee987b07d42da4c31a0aa12b25cdc7e71735309621490750bf6002420c4c1f88321b625f9c07120e52fc65f885790ae6269a5f8c8cd0ad6233a329c65306952d061fa83f316811dee1e3879101823fcc069877a97d70fbc1fa92a70da242c24b0c0f112c12f2e25c8f00976b22748ef4b9b87de0fc403e845c96f7019c0454b618b760f1c3c887b51fe52d7633786ae934b0c2c4d24b41a46e16324c8c89d102214fa4c3c5410cf221d43f7847e92ff201c28149778e924de24b9c5b9016d25be2e385bb0bd925861f883f320da08da4a7d1cf08f524ce10883f507e615b43fe8932929708441fa83f30b2e1e7c11a493d8f321d7c47b4933902223da486d203100523f691a881a91ef0fd41f881a90a7d23ce2e4926e91df01ec1b481f28e971d2c63848eb8c22090a473c7d7148d238e083824291c3175c97c812e808b0a941c88311059e40a4022802491bb20fc8258ca4913b0fcc1fa87fc912b4a9c43b87f107bd224623082370f2e1e6c3f587770ec211ec0938439095d221e3049175014121f671b8894909b05d430448478b8e1f6e31a823e8faf0f3c2618bd48fa71a1c82142859bd20a147b547d180924d823dbc3c704590c1608182f482631644182405b82624a42007c00f00b51ed60078bb48f43003c5f8433d801e0cf23bdc00f17e51dce0078bca8ee3003c5cd476d801e2faa2d7c00f0b5d182600786088197003c0654003801e000a3b4c00f16b91b56007889c8cfb003c4c84657801e261a322c00f0da918d6007897e8c43003c4bb461b801e25ba30ac00f11cd184600789608bd3003c4a7457d801e221a2b1c00f12791436007893289f3003c47e44a1801e23da248c00f11e5122600788ee85bf003c16f4471801e23aa205c00f11c51026007867c880f003c47043e9801e23721f1c00f12190ef60078610804b003c01242dd8b7217a42d28bab019e4a54618424f84ae3d5a126c4611aa5003e00783e31891003e126800f1849093643e824f049a09e43808c48801f003c16e82b107790b7616e894a87c7093c126871b214d0d5e1138229071e0d562cc823e85bb0bf400742d78a5e3e7a14dc3cf20110a361e28b3c850f42b411342758b8a16145e041ffa4ba4a9a0d8c4211b6d048e79b8bfe823742dc2da40b78b8e13341f140839ffe21ec61e82e280e70fb438d8ee31b860a04768405b8b7e238495c40578d6e199c35c40538e8648ca028c35706aa0eb2019c24d004a0aac45091b104e900ae770802b1e4a016c77e803308a2370421b8f0900ce11340288f1c8073102c11f403380563c94019829b1b8100ce0158f2500663afc1478ee0806700e40198ecf00ca00ac792805b007e3b8414c81b11dda3c741f491a708120b7429182d70ac22d82028c28f036200fc75f4039806607fa01bc311259900ce0158f250506) (q (ReplayFast.packedGroup 6 0x1b941e988f082231fd4088847f090e0d543f68811114e12ec1f783f30b9e4b84415880b112520461f783f312ea13242e792e1105624b4405c7eb078e4b3c23d47ed86aa11744c54355890e11741f783f31062028c1aa88af13461fb4404c4bd08f51fb622e8c0913520fbc1fa87ed1012140436486d110de259a1aac4871062028c60483ef07e620441aa88a70976206a1aac81509860fd41f983551016244a1aad15d0b320fc41f9835507ae254480248159062028c451481181460fbc1fa83f107e622ac4ce84c908f61fa440788010a7e08440d088bc890f060c0c2845d090e06140c083ef07ea0fcc8c2841718c5121e24389a8901708445cb447f82221fd44058c0920ce08ac9718391071e031c05d8811014611741f783f507e620544d1891d128a084433c88010fd211fa40ac8f51045204e0da81bf0c11204660d89530c4208ea405c7f5022223f44088175030205641f783f507e6204c28188051016203c3f7893b014603344a58913102a23fa4a5c0cd0176028c4a9862122b62aba49dc1750302117449d8955123924ee0c18175030205641f8897b0342252c493c9531745204e4aa8916902311741fa83f1102226a448b899d124e089c1ab83c7034224ec29f88130a81249e06380bb1602208a408c45d1022268c48e8927018e02ec580898a924f11741f783f52582089c4b383c70da2251428090af183120465c783f507e2208c9608227078e249c408853f03420d5c5f58904924f0fbc1fa88072002140436889630a82249a411c0a3018e02ec0668b730c422fdc411897492434ee414d482387de261c4908823247216324c3c3ef07e6261a5b9c3ef07e62dca5c7c3ef07e620c405180c7017603345808b7391fe261c4894b018c420d5247ec1110fea084422e83ef07ea0fcc47e92c11766028c40087e911ea251440a89a2955f0fbc1f9892d102a25d247ec21111ea11744d488fd12cd04463fa845d0b8204445d580cf2026234c9d381750f9e2abc48e89a912ce084447e4aaf82b223d44a547cf845a0e3c4a9823b175a06e43e7862092ab4c2c4a9c90d01f600924a5c3f5122e514c48241118fea255447a81111812242c0c2822b274e252a088c111115646345f5889882232abc2e08111122e3fd49d3893b12fa4574822817501861884499930312a504464aa85c1231a4e9c1f78b0111fa1b44631811119092c061f783f512b645740ac850309865182557c8f512a925fe834882892ab11744aa891d042225fc4d488fd231a259a4bfc45d1812262a4aac45d231a4e9c4b38beb13520614115894ba5c60e440618c1b0c4200941c7858f127b41ec11d493387ba184411d48fd87de0fd41f986d111f91fd63fa8933116522de47a88b69267123c4614925921a0f6c2df823b200a07142d28609110e1f8a486c0ff260123d61fa83f311b708448c247f58fea06a446d88f70dca23d247bc3f507e214f4498875f07124b5a47ac8e911aa0dcc1ed81a111e30d7c1c8925491b714a43f287f50352123c0d0890b07b608ec1fa83f107e646145c48c68917b0d5448b48a387de0fcc264881b8ba62e3c23d48158cf211fa3fac7e507e20fd429f875f105a174a3f2c45d0c1e23ea3f1c40722351f3e2d288868edb03fc638460f88ba123c4c545d187820f5c3b6448797d6259a1aac3d706aa457223cc3f107e6130c07985d10fea12ba22ec7e511ea0fbc1fa848708f2083c4bf880508ba183c2b589910a0614040d0815902e21b24122886f1209183e3f288f5121e09140d089910ada4944463445d890e23d423c820f113a1e5c4bf878911ee1f941e88ba508ba231c9a592bb12bd117623c83d1090e23d4107889d0f2e2e944bf88050fc6086c30787e507de0fd41f8856b08ba2644498850300ee06843728159117a0df41014479890e23dc3f288f508f21f3c476856b102a08c449e84cd28b9205647687e507e6235446d8c0f16e62054073888b0ec2354a3e7c4790b72121c47b860f0fca23d41f783f5023a457482381590f9e243c447856b155e140c45b8b9b10151f3e3f284790b7245740ac9047090e183c47a83ef07ea08444bf88050a0615ac3e788a288f3121c47b87e511ea11e4478811d155e244c49988ca88f3121c3f288f507de0fd440d821108f21fa43f6880f1012236c2dd811d22ba243c0ac856b0a05236e3f288f507ea0fc447688d50ad62494122447991ee183c3f283ef07e611e423d8679014647fc46d937b11a9206e47b860f0fca0fbc1f9897f0fd211e423d866f0cf2028c8ff88db077e465c9bc4487890e243447c84870fca047448d82110b7645740ac91ff014623dc30788f507de0fd41f9881b100620243f7850308f6159c624899e921b23dc30787e5090e0fc41f9820f113a1fdc25784ad01ce1a2c349895507aa419491848f78e8e1f92307c7e50e8e12dc24388f7132e183c24389970bde159c2dd894b11d923de25b88f70bda171c307890c955f1f941e091f68c1f17b42e385ef0ace1f94a2e894b0c1e24f646a893d1165252e3f2820f126226441e98373249e1b940d09374921b12dc3f284871236130425c88ad133e411c47c890d155d23de25b85ef0ace23da45ec7e511ea22cc0b88863117923de2dd85b911ee12dc3f288f5090e0fbc1fa83f310362024281894b0342091458088f911aa51740d488b29603) (ReplayFast.packedGroup 6 0xf740dd8375191609cc1af888f89f20112445c6930976491a444c4bb08eb11841fad09d01f21a4c83540dd88ea27741fa8a1301ba273408e8a06904716ec09840dd81ba281a40ac58b178103761fa8a13102a11d406e89dc902b0fd4509847513ba27b432e8a110feb16e42668ba087eb1fd44fb8a0712320fd440a481b89220bda40ac7f513ee281c32389ff24c227344e08c350f1620ac7e285d28feb0f3c34987f5213120462a087ffa0922e2a3fac4bf141d1fb661787cfa0962e2a23ac47506ee27da23ac4750f9e246450347cf940e27349ab89ed0e920dcc9ac47498f1221b45db876e8c1f1d241b14475940e1d14771402d87b20c2c01643f58e8a281a1f9c39b20ad0fc60739308870720a45c543798f1220a44368c2708ea1752148c74526f5039607283f507e6083c3ff88772556183c1c1837906fa03941f883f507e6083c8c285670ffe21dc3e78793262620ac3a2829113260eec0cf460f87060de41be83f101ca0fd41f993131056175425b820f230a159c3ff88770f9e1e4c30790150446056405191490e6e11d4364866f28661fb484693a512251fb6072820f07e60fd41f8860f07060de41be87cf0f2640540ac9313230a159c3cb8c368c1f0eec072437981ca0de41dd87ec86f30fd41f983f101ca0de4107860f23091fb607283f10f9e1e4c11180a3202a05641bc83f507e64c4c41585d5096e083c8c285670ffe21dc8a4873708ea1b2433791bf11950de61f880e507ea0fcc10791850af615dc989882b17ce159c1bc83d11326265c635890e86f30fd41f980e5262621fc39e86e5041e1ffc43b92ab06f11f964158b8a86f30fc407283f507e6083c8c2857b0f9e1e4c61a83830ace1d14392837912bd0e0e1f880e507ea0fcc107918507061f941f880e507ea0fcc989882b0baa1e5c43f85f112151f960dd87ed17ee039410787e48fdb0fc407283f507e64c4c4158901113d1f965a0894c8f9f039410783f507e6165a2e8c7230cc20bb41de45338c8a1c8c330935f077913ae37886ed07791176155863487e3117448f898a87df134409f40e581ca1f921aac3d70b921fd430e4225a74e030c06a862112790446112818f08fe1ed42b1806d11e504362e484710485039608680e5097e23b2072c10d022223e42ea882920aa0d54073887b07de04341fa83f30b1a200446f821101ca2352088c5d5105241543f6868b06aa039c43d810d07de04441f8852909d60e2410888d50b1a1cf446f86e50a6606ec817827304e2417461f44eb913a20aa1f7c10d116604442bd88ec81ab030c06a80248707230c2bd896c821b044408683830ade15a42b888c7132630244b643cb91a6033c2e093a702ea1f3a1c1c383079622b446784eb134e20545d5899e87070e0c1e583ef134e13ae2ba899687df233c1f78c63104a419c4b2893f17ea095c62943cb8af6265a1c1c3f507e620041abc829120104361c183f507e60434115906725c6352c1c783af01461b24982873510da21dc40087f104222dcc0678901111d04361c181110ace13ac40881bd260a4c241ab838f07960f742e8881b00da043404c822d0b3643e4372873d10fe221480087f1254e240444c481b87ea0fc41f985610dca1cf443f8c690ff920462ba85671022404c2cc859b121e0fd41f9821107a21ff443f879717c920464088211121d20461fa83f3100221b4953895e8ed3060c7b692c10c12070404282048bb70dd4106435786ae4c240c0817512a513ae1c183f507e6264c4be8be9122e08444008829097e17521c1c111070615ec2bb84eb091e25f2275c3f507e613ac10883d110021ff4414887f0f2e2dda275c96d09d6243a23fc5c909c616fc109823d200a2eb4238839f224d0e0e23f88cb0bb60e0c45d867919450e0e088838311124d0c307c8cd0aea231a2edc47f0976232a23fc3831112411c461438387ea0fcc26185d510522004646874511850446088847f0c1e20441c185db261a22da2edc3f507e646142c48c7288f30f1c9354357837a4c14984835707320e3c07f8ff327ba18221c1c81107de0fd41f988f508f246142e983831056400439a85db208e318c63985e12102314c8eb876918020c8c48245db8ba620bc3f383ef07e2176c3b4888f27b2243a2edc1590bb60fbc1f88c6318e6145445593d9132511e623c8beb09e20fbc1fa83f107e646142e985db105e05643f3895b078a206c44f93d912d9206e1f78b3d18c64774113447992fa16fc47a881107de0fd41f883f3230a174c1c1882f114a1f9c48585c908f225d44b693d9113e033c3b68bac88f319bc33c892d078e11e49a1889e88f3228c051902908f2253240ad06725c6028c4c3893e902323d448d88651309176e1f783f50bb6174a307c60f08fd202e3a290588ed317241f783f10c3a0f5c4188099047e1da40238ef50a9a3bc23fcc4e30b024c6a3fac7b5047d1fb61f883f3095917460de858903062f7a275c5c90ba1121e27581c702f6456223fc45d11f6044447c83f507e6121c23f88db11a911fe44588e907e20fcc2e483d7200a235c073847f11bd121e22e88fb02220fd41f991850ba620a482a88f90422235422e88fb09864dcc1aa447f8d2616343fc84b486ab0fc41f984ae82230444474835511aa0f5c3fa88f70dca0df40dd890286ab044447487f504222644498837d0342)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7060e182ee836f07040db48fd8fae2b5a46ac0c111a900863ca802091f725fc2ea45e1963a2cac47d8b2884572d449538b34804308ac9868ff515ce20fc41590010fd6178427185bf104a16043db8adb01460ed439a86c9004214722f0cff515d223f456d8ff515ce28bc2f08ae500fa10040488db491ef17241ee9005047e071c308422ba61a23dc56d83c704563fd447e48ff9082175247ecae915ce23ee9539049107d23e627185bd0c8106de0db802491ef4a6447b48f593e20f3407c88f491ef060c7b692c1018200940e0858917bd222e1e7888a91eb27c44458a0291e701b401248f18416081c01e8d6291db0ecc873434f869e1fd424882f291d30054004819a91c700f450648df84e6325a46dc96b05e923560698024903b0aac9988afe8d8b1b140aa84ee8c670dbc8da44ed80f60da40f84225903a000406e822509da21a41818b0c89db08940008869044a235400080dd0b2213b457583d126da18cc3cb8aab0f160eec8738c2716a6028c2668687189918ce3a185911fea1e442f78b53014612dc5a680f1112113b63a185910b8e00e427685ef17822aac5ab84b7169a2d4c23084010c65235606e881d06022cb2467cc5d209620fa01cc3dd054a0f1c4578039126618443108cc3200900e60d98175007123361d98222919719bc81f481d903a0892463c40108f5230e0c48206917b06ec41b93a7116724cc2d181751e9922be1e393be87cb0df41f24225800249a4112482187820df485f45e98d7e1d5a112cb5b1042000406e85e9115e0f742618901105640044598b0d25f6511c55586c9231a2ce49538b570b1e061497190f709ce0892459d0010f160f7413d8687029a2aac9c9934916722f348a482c707224e0c0ac86c916ae163c10f8c1b0f021044209861109ca124482f45e9904217a400048598baa41242a045e996b603745a985e915d613242ea8829271e03722f4c83f10561e2c8008c5d0a822aac58683c70bd208ac59c92a716ad208642c8820915b1e2c7fd4859a4d20002410c0dd11862d6a40fc0f101e62b6205bc4bd01e202da40ec7431dc51b4e36988590ea51fd6396908e8f7f1d6c072477b8dd620843a945f98b761dea072c0e50bf1025607280948d970394365475b81ca1d6a3abc0e5103d1d4e072881c8e9b03943a646bf81ca1d5a307c2a70c69000612a80dd0002297435f87530c1e1fd45128a3726da1e5c3c58c2725e6028c3e98a428ea71afc0008a5d04aa0374534860f144a0eec1ea864714a61d4c51b877587a2439a3a9c5c7245e25dc3a946bf8002297412a8a4f01ba1dd43fa8a3701de258451282590f2e1e2c97986be8eeb03745278961144a29a43ba8a3707ae25dc4198a428eeb0eec6304753948648b453546bf81b6290a000c001241209522d9c6d1272d005e32383bf0d0e0a943e993650d71000600b800104a913d63ba8126881b039c2db858b05e20bdc28e86510d2a1912000c0dd15560004575840d16a60ddc59684f5161a4e4497944f58d0e0a944568789186a309c59c80a3235d10365758c5d0cba1e245868fff081a40ac596440da13a2baa0a6c3dd042a1a1c1e182a518ea46bc664891501ae12446a08c10800300042668aab0b8e03743a18c81102a159c5ab8b4d179e05a403e87890f1a21ec3c281ed034216342608b2d1d2a382c1ee88e32245000655580dd16a6039462e879310f2452436480af0b6619c433a878d0f0a1e3c3f7878920aa21ec1078981097a11845c2864308f6135c35f881d0e9a0ffc27a87cd16ae1d4c2db851d0002056c0a685670f7e1032455c1692215227e0488dba802f09544b08016823b09648fa8126816f356412c401784aa005c06e84cd169a130408e4017816e095444f8aeb16a6037400b84bd023b03743a18b4d012201f4705401787a22d4c25b8b4d01e234e4659811d11222c343cb80a3078e40048148caf0cde005c59c489f96a6037405b8aeb165a03bc84e879b0ec23f5c9bf411d969a2d4c5ab8579080204743ddd1dd2136219a08eceff0bca3bd205bc25501ba171c08e87bb07ba2ffc11f8b61161a04742dd8d39016e2d4a3ddc255023a0374596811d0d224c0c5864691878e227a12ac91f16b6247c12a8a5c84d729942ba8a6a84ab22ac48f88b301ba22f41358b0d120220bc3bb882b20021eec414905510f60a941e383dd0986260410a827b16a6118445b8b39076a1cdc39a866f0ce219d481482cf122a028c12a83ad060e190c07286cd076a207c072807b06d2049c19280eb01da05ac0ae87568c871a4439d8643095922de15283c707ba085463a8cc919f2124417b8c11020e041445b8d4084d703941dc89011056400439b86730e6a20bc3d2877705b2130c4c0830304d62ce403d836904ae04b414f82a101da18f413785f884d70ee4480882b20021cd469c8b530d9209ac1e2830b06de4a6c998801b0cae184499c48bd9186037245bc59f0da922ae48f8a5d123e037445e8aab118622ac4808c35116e20aa461c7d7165922ae3c5882b1156174a45ecaab25fa2c3245dc829105621ec800873f0e6e1a2c5ae48b3923e22cc5ad48b7a03e2ce2459c0dd123e22be3ca8aea915b0f649c348ab8af62d32453c74524e1228e1c8920e913f16ec8fd8ff30086026244ec743245122661e291fb0b7631e40c6809987b6211c04c886a9127) (ReplayFast.packedGroup 6 0x8406683d10baa20a47ff8235034220ac80087eb172a1b94108819106de2cac8e0839b05a619bc230928917621cc2059d1490d7a02a6613876f016602a433886750bd1101633a86cd0ef5100e20284030bd100de01b8608933f29d461a8ada933b296442c8a3a932730bc61a8afc92f725ec42c89e493230f3c5ea47b98f721d5a4c6c5c31715261e0b48b36921711c411f448787d204fa23fc5bf0b9211fc0638bac847b00f409c418d8b92121c0c680c70176254c238823c831b1724243818d124e11c44a9890a8fbf1f7c2c6418d878a0634113497f95ee02c4594497b8fae25de57b88591651246e25d8a02921740141cd890b175923d61da90f4915b1c1438e8560804f0a9401347cba00222b2142cc7f039e509c9b8428180421f2c9d9419b83363e447b982811be5066e142829703350a5614a8f4a8dc71b8c39148ada4ea22b2447d08117c20b3a37bd0932845009e13886f7004e0eb237bc31304e6223a195c32b0599188e31193528117138c45486f70115236e15380a09153010401e851e8def018c033926e89d313a437b474ba206486c1b04037839200da37bc6f705d909f63a58f451eca09f47d347e58fca157a44fd36505a51f968e3855a8fc307746cb47cb8e8a0082387d0f11b2e36cc0f38dba8d030a9482d808d007e1f820cfc7971ffe1e2c8008829033d184e10b90788b071b6c6324543981a4a4224ace911c0e075c755419b84fe3772084d3bb0212066a246c2d30c5e0b3219ac27103a2447a141c02511aa028202ac459089a37da010c02100aa0cd44e383bb050616f450084bf0baa2f744154283866a280c1418021138e0eec1e18b8b105220ac43d878b200216346138737207227c219ac0550042160c19a40c58922236a02ac05505062df40628c750922264c4c840c5804203144e389f1140a06de2c6812587760492062c0550b06043c4cb8e5280ab01541418c75018a138c5be86df0b0212444bf8283018a01541e18021036e0cd44e38a0307334d243f24335898612520dbc581054a17241ee900511ee0cd468c40c580aa0a0c0628a050042271c1e193491056174c2ba8a00818b0a0c02a87cb029a00843438915054a261c8d78c7507862df4248868119c20ef41cc839d0cbe1acc261841b091a120c2ea882b0f16031445485430e1e22c40ac946c818b1f2c02a828318ea2df42488681098613ac34391af018a0a947fb898708d60ac430981b727de4fd42b04613a89a184a3e5c4c3050601542e681f509aa31bc80c467b83161b7c603412590fe19ec442405591b21f2c141812500aa23d44ad89d48f970a0c092889f00ab138c1e186df0b02246c3c094650f96043c02a489f824a130c2e6858111ce13544bd857b1e19049609289f1282621262e185d290870f7c8258bce824b0494343846b056251344bd84cb0c261c7438c88a91e8e43bc03f85f30a8e2632309cf0d1e321a943568f1b1e2e184c4248843188e01fc44f4125898600844bb85d7105220ac7ff878b261a04944cb825892ef25dc2bb88e6824b2ba453a8a2f024a2b9a4cbc0f101e62b4246dc2a5078646bc1678d190d62303412d88da93271a1c34086b10cbe0ef24c8cb7d18ea1244446898b8d6e1ad432f84f8930f0f0c80e43358786096c19a919e930b0c2c37a83d906de07048e083451a424282487c30b06de2f42454c589012105fe36e86610e5501560bf890f06161bd41b781d10686158402a911e8c63105431888a892971a9c32f894a92271b84489407189c6156c038910092ff1a1ca328681235e0ef4245865f0d65246e2e482150b021b7c27187810b7a51943e581f50a32246c4bf458392b60a0e01085cd050628044fc89c7097e1754415878b269630d450289b90b061e2c9a58a0528a2056480083b312121cd45ee86c90b7a148c26a90811d6d25d625f89c891fb148c84082d08507130c1418021261a12562ea882b0f2a40043c58a75119e250c2de8ae68507130c98682830b122612141c021261a12544ba88fd0aea3c7c3568edb1e2e0a3c75c807f050636ec65d8ec891fb1e5457444959e1a23f44c384950d1625d42ba909907a22ba224ac68701ae0a948c5849526c233841684987930e3c3247ec9750aea1e5447e498792ea15d44bb49858f2a259a4bfc46508e2245e2c093b10de316043788916892b1a1c1cd838f0cc2035c24a497d96962a949a58b3292f71f5c593497796a2233c554497596962a944b6d3831665259e56d8ae9112a28ba06bc0d7177125965788577146122c64b28967086e22c24b3cf0508a236da4b2cef11dee11146da490f921e031401247598eb2272c4df816713f9258e3568f4692bf0b4c1688049114119ae335809f08d124ee0e881c90049008649d80211fea173450089f914060ed426285d5105640044a687350b021b246a589b90af61354786493b9fea064449d8021140a28045018401098a173426a8ef292b70dbc4d24951897626f2252c4a50ba9253650292a713f125164a28c42929719b41de4945a506352a49fc30b06c9243e4878024927b2fb42eb493b878e2efc454470f8e1e1c741a249319af22a1a197c02f065d24b69788755173e3f1a475c3dd11d52476274855e8dc717ec371491ba6321a0248bc4e30c8a13ac489c41128c9243e45090c292171674050490586220d6a0e1c4e90d8d)) (q (ReplayFast.packedGroup 6 0x30401383ad05e2041c02240b38042000c48f8225016615c42e9882b06fe20b43c2853500670f6c1b7830b1af20f0c10a82a9091247040e281cb0342422403d81ed02b24a6c1a086df1306096c0198ca08a6b0f6c29a88dd0ae20ed445286710ba620ac80087350d9a19d447284c9105a1e1441787771052415443d807b06d223bc0f8815d02d606840d5823b08c2190c0738757024e029435f4535919e2a621bfc78b138e30d48bd89f8816708943e7899d119e275202ec3db200a0dfc11d402d89761f7a001c021005a000c02e85710ba620ac80080b30713040c19b8bf706ff16644868925038a182441e8139007a08a2059c9190f9e284202ec91914260dfa001c02d0042123c02e80b30ae2174c414887b000612ec2c68976800715c42e683c7019a4d0c60a82270b320f6c4869005047e03ec00181c5007a257c0a186ab0b263c7a059c0b306ff204458640b3965a0f3c9a194051fae425a02ec05d0ae21f3c03cc5d30b862b4202ecaeb11122cb2016c0210da600b448f8aab133a15c42e9882910564004896905510f6040c1ee905f0d16118425d873f0e7612b41c48535100100b648f802d00ba02cc5f38571105220ac3c5899306de0c2c3c5905510f6083c1dd8223114a01e45e8846f0726200400f868b0e7614d425640b38fda2c3202ec02d02060f7410a82a520be1a2c02e8be70ae220a4415909710f641543c5837f0e7630d480a86e902b627dc800878b12ae02cc03c8461084a12b202ec98106f2118425d8b8b10f6415432184ad096220ac39d805d0f164004059815b179900b60168a0717ce20a44158fff0f160bac8b44a078cba2c32016ca0717ce20a4415902b0059281e575902b06f127de63a83c313b3332424846d380421b4c48f8aab151e267e2b88848933b2aac4c6ca750f9f0f445fc46d38042247c3e78be70ae220a4415887b0f16400461a8c2f131a0eec4948af70c3e229439a92450ce219d437386e90da5263648f858d22f62c723e7c91f131a2cb2016c78b185e00b4561917b133d00b63a280db24761f3a010c02d123e008452c44058afa0eac20245e98bd2355219ac6f507b2084c1e2836f0ee20c2c5be8633066a21841de81c90c2a4c8499680250686229e155832e894b129412c4021923e00b4010899d114d24f603d8303127926761408b0914064dc419d80e700f60c0c61148a7805a247c573802110eb280c19d80d88043247c016802113b20084016891f10ea1bd41e8899d114e2d424cec577112a0b144ce8b34914f00dc41488a693b3235c5734875923e21d4140802d14062c2497e8aa6937b30d459a48758042235c48f802d10e926760d0863290eb2a9c573884316a221d4453c2d30ba921d62c084e3105220ac5f785990d95008e1e880230701156653c8c3515bd153651f89bd25f628821c1c5590a9a1c821b1cd39137100b6986802d070628bc010802d0706229c51486790a8221d43f7874506c6285405a8c4087ab063c5068a06873301fc6e34383870600b425d80210baa20a4815899c870700b401083d50e8a41641c18811142e26941bc438387aa0a941c1402d873200b44fb89d90ba927de01689f707320a044159001091e150456149d989922762525c3d92175065e152819687330e645c54a1384260f1c15280cd0afa065c24682270092099a1ccc02d13ee0e64010882b20022846109854115860f1c15289a10afa065c5ed8966941f063c506c17d10bf03f40808024805b0e6401680208f8b100494446eb805e009a016cb8b105200b4414852920561bac4088afc8dd720a443d92c317a618fc7ff82e30346084423088010d821bac42f88950f89281e1ec82f5262209c4203403787b216fc7ff887b270e31f41c982ab04e2101c01b822e93ef00841cc8a0713ee2b0c32e8a7493ef2e2c414882b20024d641b789f7225910161b78404940f00841cc8a07171620ac3c58a75203e267a503cb8b13ff40ac41449f790561e2c4c94831a5c22b0a405d35910510e6601083d510160e62195c2a51062033419547cf986a30bc5604383a70e0e0a1bcc3bb06f10e660108399114e27dc4088a6e8733191c32e839913ee2b043e78c3493ef1d145c589a510510e661df839881c704fc0a0803b01c527b6073888a93bb15d40ff49c98af627224e6d05907363fe441842c3985e02d4161499185fa4eaa418c3c1019a065c9e888308043264401089cd149627749868ad493bb1d141e989a5247641643c48b21186a2a4a4e6d30d13220f3c1bb8aef13531a4c25f9098932312ec4c849a7816246aa4c8c021132250f44d390010a8226a24e0ca2b0af62b4a4d4d30d01b62afa4d3c5d510521d144d2c3d306e6493c1c8905693471b94837491ba2065042370c3bb1235097e370819304bd246e1da8a7282bf057c0f6433b8986246a141c8a10505005e3a28016865f0cec19748598b764ada423c3db108d0f862b683e083f701940fd477b8502089202dc06100b51dc61ec8770865740c415283d5072a0efc195473187763112365c3bb17b917a630c86ca81bf15a406f45af87ba3042202c3c30b5d008601082d3897612fc5a441a782ce442a010c991261a14a45948949148e2b441e89099172a175431f882910563ffc3c59001046a069c0d180b3151e008458e83b50e6e1cd4338840480432ca442c8af7078e) (ReplayFast.packedGroup 6 0x4b7c3fe8789100a21fc3fb922b0e8212c425a84730a5e140a2b1c2a513110a0e0668953124e06e4141455b830208a22acc1bd0b12082a1f9c3a107e514d62c792e3030a204c1034187810a00920bbc177030e0092125cb0f016a2ab2124c24904961f0a288d0d719551416915927d0a0911ee29b84b4883b0eec1dc8a16881b15fc937424189c615fc2db85c704822ffc08288f7080e427c3f143f58d261eca093c46109722e32091c5c9121502de05b9209083902de20e80b7024629641fa8a2f0a2226e42fc8a1d015e12f42308c5d0f1e1fbc23d83ff0f12083c40084d70eee0f741528a57080201fc52d840d024d0fd652c851113720f441fa83af078e14d21fac3d10422296428889b908c212f40788cb30f2e1e6c3fe876109ae12bc20f8a57112209341fa4535a1ce2872288d227145e49ec50e84d30e860b0c1e8821107b2101452884610a221a2c34a849109120c4c9ae8a5b269605c43c4910b10f620040d0874109ae14e464586c714ba1c5c6284511880a29441ec905f1316039c3778313046e4d743cb938514b5108e14b8dc287eb028c11290290b8a161430d855a8247048c52c42c38cc21a1435c4123883a02dc523812313721d0c1618a2f0b8e118425e93990fee1e2c3f58c5d143a16ec3db92290146295c4638a5a858726e423084bd07e9048e26982c3145e171c09142c3948e11843498bc50972295a0a2c3bb178d048e3a1922914ae0b0c52d84b9126d02de20e814514b2108c51d89b90606108c4dc8a3b016232ac25e80b70fe628bc3bc812289bb0e4c1558cd08847108c9768a690e8629841b1885c884728ec21184258cba2872211c4d30b764bac52b836314ba10845e5436386c610a2161d3f921221ae20bdc3c518f205ec136c609045905160a28a5904da28e469c89b484db28ec41989b8828b296420e8a3b05864a2c2c284d30e8625bc2e3814514b6287452e84d9041e09b461742c3948e0b0c1bb8a2885870ee433c82a3145e108c50e82fd0585108e3a185bb2466297452b84610972230220ec91f14bd0b5620e82d486630cc49a043f79fa23f9c2278e0886c72e241b143ada836153c60e436b943a296c0b88a5086c7193c88182f4865f0cbc05880af142d0cbe4d780b5136502560a3809484df0d8c52c40e581ca2a740b68ab681cb059c0b48b4280df0eb407283c50426000c010826f0ae22f9c3e78829105620b443d90010f0a01bc488830b06de0f6c1b58a0300662c24a2386c925360d0c1978d21133e2074594436b8712108a037c02115ce191c06d8ad5158e4914a2386e50d92218c1b5806f10dd09be7fc8b5281cb000c01083f701ca123c59a40e597ce20ac800882910f61f3c21284dd091e08ac58483690ae20ed4452867317ce20ac8008735091e0e2c5018971105a1e1441787a50a220b6412b830300f613b414f82a1035618f413780e48a232f9c247882910f6108a26ec48f15cd109606d8ae7004e108e2c68b2887ef123c5a943ad88462f9c41590010f1620d42b883ad000600842128317122225c4553820f07762f34613876f229205640ad80a30c321b241ed836f0616243c060834707262c2497982b30ce6280c22e8b290ee24cc4081905d003e0bc45a48be3084202041fb8e0488bb0f3c92287c70dce1ba40f8442588462f9c415878b0006247c4de8aa688470eb4001802116a600840018ab9084630d44888b4488471e2c41585d30af62d7a1d6c3ad00062f9c211882910563ffc3c584250f9e18dc573442585d61562211c7cf14f10eb6010800315722d4c010800315e61d141d6923b16890eb661a89a50f110e2e486892501f6158c3f184070722031c304863525010aa6368939a804f0f6c1e38215004d03061e1821507b60dbc185929b1a420d0c1548d79065e122406040a9815212b21bfc0a3102d0d1607c93e0864b040c19b890d17ee16642d281c5110e1b52184c0cd078e4a643db8227121a167c0bd88a1194102a6212842309ba02a212dc45d194107c618487528183183c28840a587160c9203cc6c10f71000e06080a5078a0084001891f044a096c264821300f21f3c2b8883107b60c2c1b7853510c24cc430a8d21068a0d0c4538afe814b0084001891f044a096c03c84c90ae20dfc97084c9107e20a443d905508c2190c41f882b200220b43c2882f0eee13242b88929076a229439a867101ca01ec1b488ef03e205ac0ae81ab0eb602941d64535899225ea1bfd2e115f9096e001891f0042089403c85710ba620ac800943e818301e40108003123e08942b885d310561e2c05984c9119e4ffa059c9e5185e271a03cc003123e02cc0608021044a0f1c10987cf0ae20dbc18587b11af201e41ed82a9091214440e581c511422354650859f0f6d01e6109857d00f103060108225018220fc416878504b60f1c10983db06fe009e15280270fea1a1427c849124b50dfe0108225018220fc4168785105221ec41787771056400482a84c9078e15c41bf8b1d0bc225242df83b5114a1cd423086430ce2039403d836911de07c40ac815d02d606ac117875b01460eb6075812686ff00844cf822484b70f1c11287cf0ae22b6c4b385bf1fe605ce0ac88ee81831f3c2b889d5018227e445b884913e103063e789d50ae20ed419d884913e2009c2e7866f02e5009e15283db078e084c81482cf122a))) (q (q (ReplayFast.packedGroup 6 0x280241ac65724d90b5e7d682d71f6919ee33d8a248947398c7f184a31fd11f2e15590c28f6b195c1134769993222da3a9c9991b550d167fc83448e7f15bc518434580d21cfc00d8a2f031a0d142b78a568e7f06344cf80688d1b0954037867b8cba290a2f4c141027e021406545018b02392a279d1c30779136e0438186894b1ed4105418d9ff20632153c4bf0fbd064632f8408831b01a400d8191031a2bac4448b5284ab01bc534418d832201a400d82a71112008412a818d181629d423fcae9041e12ec230858d0fbe21fc80087fd09e64522153c37715cd02561dd8381058a174c825809484ab0a049ef89d4833f0eec0cf419180d20ddc0c841b786ee01a20c8c01b15d6006c03481b7032223e45178a7515ca0a9c2bd8254880725942ba857b14690fce5648575158906de00d81b700d10e362688936836f2ba4153838d036e29d21c6c18d145e170c1ef42a78fae275212ac4d1035e0f0c92c80d1054e04fc92f8142835f2b0c26883bb0ba612fc415878b20021cdc5db8ed8818301bc52e4069818201a4074c0c124d2030400d825507862b44074867b165503a60748bb3151e049496183c306f61f2c3cb882b094903a61e8821112920f0c1bd89f10ef615a4a3584d9173a425c16283811056461418586e70dd219940d781ad01d2201c4878a8f0306339461c8b29055f1b24201850084ab095406082af04a62caa157c3d10422323c596856928d6136484b8381105212a4400425580362b420c6c5890ed1025602c8095202903060608a4500362b3c0c687cf16490636060818d148a01bc12a9047115e2a3212ac0c100362b3c3ca89ee831b2c74060cff9148e006c0608ad100de2a3c4218b2b0b7a1f3c5968b270d96259a060cad100de20941e2821112922cac1e887cf06de15dc1ef8b9d212e0e04414882b0c7e0fcc80080c109521a3492c918515ee4f5c26d94470bd22292091c4c313e103064cb89f08037048c00d892500d349a458e401b923e006c0918b1d148e01bc0348a47051a2a3c5968be710564004421914916561b241b780c1106901a61468a8f10862cac2de8b27097e1754019c6cb1055006e48f8123163a291c03789f1148e17344ad82550ae22f9c415882d100e40043c2803306de0c2c1ed821515ee4f5c97f9447114a2a3c364866f078a1704412801b25360abc595815909b2140c1ff849b00d20352091c977024606341c688e5050649a459a847f15310e360919269071912b64519186871b048c0c6838d15f911fe23f8b390b1a1a4c23084bb10fe220c98987df0ec212b223fc9ed26110e360c6897708fe2a641db820f060f0a8c1e786930e7e21fc1c6830707b61d4a23fc3cb166a0ff61fe858c8247247c0c68a5100de048c1e78693212e15c459c8ff515321634421887f11ee2cda091c977031a29440378a510b1a048c4428b390fe22f9a091c3cf0b1a1a4c43f878b20022bf42688a5121ea511c39b86c90cde048c54c91e1288a425c5e68b370146159c0ac91be82472cf446989ab08fe312c1c7804b0245260e69a9474930309e48c88f4692ef06344bb8373031a434c4bb497b80d64c024bbc7d713f1232e613876f0146232a0c6c9250319127e10784d90ad2037c24f853c92e315a497f491199062802369c5690d1f15bc5a5418d8da61a3c4888971143a20941468a590b9a06341fc830910aa28ea4b8c06f051a256c55585710b1a22143f885cf128312fc552406980d24c021aac5c122ba0d5411646d392822444349858d10fe220c44287610fe21b4c0108a5914ba12ec23085cf262612b629584ac8da71a3c4a089110776163443f90010e6e22143f886d3097e295a369c66f0b9a173c4b884d10b7a0c3448686d2855f16c415749418b9a01bc48883cf0d26163484b887f0ae215ec4a0897192b60fe24a0c5bd0d962d3241ad0010f160eec6138bcd0e6e028c0ac866f17311a3e3eb86930d1e24444dc468f879e425c2bd89111401117636f80c082930f3c15183b7041e174c84b88a5105220ac41a868f0cee1f0c3c5865b08ba052480a48af90862c8c2de86cb1056250458f428388f2305445781750b3a0a0a4b3c82b128315ec2e9493781a21a1ca0b801c925310448714927897e50f2492c3db06160db4907430d838a0c3248cc56f143d242e377935e91ef16f436548e589a203443438b810039231e874823d808608f2409d3a711a62cf40ba83911c86204a460c4d1019e04fa45bc3cd24ad229e2df92b9141e4ce40074891865a0bca437c4d1279d218e75b92bd170d21760da937c8fe70ed436887f309b215ac95a4319876a400418c48498cde35f241fc58f06ea0822418c45f07fe250240ec66f1a89205e2e08c149027009407e93388fe71b4439c447f8eda11fa3edc3db0fb513f624b908d082213f23d9c0550f651f8e1c8916480ab1f8c02a83f68fc7111c22984551bf51f1e73b8e6503be365a3dcce0927fa11046ff47b39bf2381a344c04b0831044e00581128c1718ac30586888f634cdc5a7431f863e0d6a3bfc00903290b569fc82d48ea70dd4907474181fa4c4236ac31102f24a02338c4d10ce11b4e065861a8ce30f6c486823b0ce204fa33ad0eb232204e2338c1c5019518de5fa92bd0935186e24b849908261194012460f84e60ef22f0c77f06c914be23092de896b1184107817109b2) (ReplayFast.packedGroup 6 0x15520f8c56903fd067e1f88aaa831b15ec2b78a5c82930cb43364147817e17a408080cb255a0092002c14703e2067c18b8089000a063400d80e90292094c2b4825e82930c5c04485d3105640042a0814915ce463453a425f8ade2bc20f8c19f062e00140c6801b01d202240f88253159107c62e1946a833f0c5c002837701d1051e9348088800b02241298005011204960c183c504260c2c1ec8295180d00160028089028e049495f8ac2824b051c044812515120dec40582890ba504960a38089257e2c2c092819f17a60b8c37281a105dd07061dd878b2002481480a4147800a02240a381c1257e29d20e0c1f101124afc32e83b7028e07040028ae709a20dec45285d30cde20ac3c59001288a50c412f80a302b21b24a06849683e3051c13580050c8e27520a3c1c10112051c95f85d3105221ec7ff83d1173a0b8c00c8c7d0dca0684555910325ed051e0e085d3105640043c588291ffe084418b83b7288a50c439b82b307a22e7484b82e3028e07c20e0c1c1000a02241f992bf15d10fce0448575257e2b920e0c08907e61074558856f03822aea20ec08907e615a42ba81c115650fce1f9864701122d2c2b781c116ad0fce2b385690aea04940cf8647169a0c965e982e318fa1b9448d42898aea2a12135c79504d5070637a81c084d70a24135800525fa29ec2ba8a76851300141f9826b800a09ac3238a7484d7191c97f80051585097e8a4944714dd05de4d393f1158d055e26188fa800b022418581bb000a0db472188372616168c0828177040e080c0ab8933007e1bfa059c0b3140506be7b48de705123eba044c089062e10141a24089835e09ac412854d04be15bc044806f064a0dbc1858317068a0f6482b886d083a45b439b4325946628a432e8a14861f00845348811148509ae18b83450c8e06bc01085cd07f2097e18b8345035e022403785d3105220ac43d9001061e0f44162846517a506be12f81af04d61b7c0448317068a12842b384a307b20c2c1b7877120ae20a42ea84b7064a104424e86ef26b9128e39f8a3689430c5c1a2826b035e159c5be84e312261276248830b06de1dc4250840909270cb48e1426b835e097c24988f904d5124e18b8345066a06bc2b38317068a2df41b7877103261bd44c284090e4a1c9c1c986610d4213ca00cc2110ba620a47ff83d1212e2e7412c801905c5097e0d7825f09262094a26449384be06bc2b8857b01122b9418b8345289a16f41ec830b06de415c3c4886d154a250c5a641af835e174c4148fff062e0d141e88b9d05c611960d0863287df028c1f743ad84e624fa0d7c25f011206bc56185d310564004a2386c90112127441283c50426174c414880f062e0d1457483d906160dbc19a826f15d60aac32b827125661d9c0d0876a835f097c2e9882b0f1602245618a7525e627540d78ae483e318fc80091490d7a40041dd876f2292196c3e186190cc607c21a1c0e712790c3e519854114510a7633d8a68817f0aac07e8465017e0282137c30b149600bc1a1425f862e191c1a241938ee21b7436b8615065a102424891c281130c5c1a28089042a15f2044c36f0112064c0378317068a1b7c2e6825f020643344578caf09aa0a7212fc317068a09bc5fb830b062e0d149988089061a1dc40c9826f104a01bc36f83dd042a097c01282ab0e820bc434a83590a661a84352908b0ace43f42e981f5027a20ac52580a30f160ebc1118a2110aa285a12fc25f126e0bc417b8359061d09be0c9806f062e0d14323826f14750c3e187849083270dbc0c943258b7a5194a3383ad0925064e18b834501121b7c1ee830b0ee20c340c98611200a168c49983dd0c6a0aac232931105e21a541ac82ed0ba2102425086a51251064e2de841303260c9429283ad89ca1022197d41b075a153c27d854a864b104c0c99323043d0a76037832e81130c5c1a283dd0d1a022400f829d0042040c17890df0d1601bc41a83250a9a2524251873b06de1a9c319c6e50c65128e2e686a30d42164c47c84a2929301bca358a6714461974520473b905221ec39d46a7853a0c5c1a283dd0d1a022400f869700421a9c08182f106b22e0c393468d862e0d14044838906de1a32446c70516611a360448317068a20d43468393074224dc85e8bf68d1b0c5c1a281031291153603780210d1a2892044c29d00de22bc1b78951111a0c5c1a283dd0112041c2a6905a911b0dbc14e8021044a01bc2e688af111a164c47c8fc31f420a5c7034951853a0c5c1a2864700de085436489510afa28ea4a8c5d510564004a23454d926e0c5c1a283dd07420e4c15282ab0a9a42f411d4949862e0d141ee86dd0dae124417b82ad0c29251e83891128d4f1b7436b832d0922007a14ec317068a0a742d7c1030ce1108e21f8fe0853b0dbc14e80911dde108c771429d862e0d140a6830b06de0a7433087010d421a9c356870d0c66251c0e291c30b5e128499182ed10c3166c947429d92b60dbc11280910b9a164c14e87cb8ae223e214ac8610c2907367d882951bd1043608183dd255e07340e3810d01961f2a4a3c3a10726189249bc3a107263482487d1a3068d18963128946811302249de92188fc307643f048f98ad215bc531483587ba08541528c7507862764289454d86160f149988834865f03842a6832f1c4923de01f91e2915f130c4a848a38986)) (q (ReplayFast.packedGroup 6 0x1dc41f40338066061c4f2835700d6061c56183d1006641a44f24187800e00140358033030e24040c388291ffe4db441590010b822b6c953944715d21b240c2858f1a9614842918ae515d6135c1ff84cb06ea10842b7882f0fce20a4407853d1ade116a0c3c9d5030e06de43688770fe209942ea4187929a511c3648a011a960c4411240fd91b2089204ac4bf13b900ce003806b000a2eac469817500662b0c57e8b0b254e21b443b8fff0fe242742ea8af7096e051a019c007175601ac59e8393075e234c0ba8159274e033c00284d1006621bc073885f012a03f40c383771655061e36892a710da21cc7ff87bd046e0e1412b832681fb26445684095836e2b6a019d0c3030e04ea003c06b040600cc15f800701ce0f4416993e4806700cc1018337012900ce1018095038200cc0038203012a07042de84d101ce03f4080840b07a209641c087970ace1e2c61380a3229e104c01284e70289070604a80050406001c07388f5041e00141e8825907021e5c7ff878b2002309c0e0934b16160c6c98b87368383070459b409580d6080c0028adb158602541d984d115ca12fc2ea882b0f164004a2287371212028c3378b86867701a49a58b2a840701ac53a800701ce0f444a093e4816706d436a4007870e01ac003833b040602542ea882b0f161e5405943b7800a0fca1c3c06b000e080c04a83378f2a01ac04a800513f20acc9a58a050b7a163c17784bf11450bbe1e882ee8407271c3ca8a74812b2b0c97e89d4800f01ac04a800704050a5633c886d052a2292101c33704060dc41bb87ed16510dc65478889154d001e1b8809505a61754003882886e30254035833794ea0afe56187ed15cd080e1bb8af6812b0afc0358203012a0cdc019c5bd06ee2c9c25f83110baa00cc596433795a20c86572822b879e26a204ac20304560afc04a83d10b7a163c58384bf05df17549f29099105612a40a284d7262502562de81d5000a0bbc04a43118ade0062177c005076e0dd49ac886f0f1221b43a48257202a1cd41908f42812b13c44ab8b33097e0f442ea8095105615bc3658b38857f001454c825f9282097a115c06b14ea01ac561800515b6134457284bf0baa20ac3c59001288a2424051822a85671e2c41585d504ca1e22144c56f11b229f2104c375037e0822115ceb7232204f2101c20304561a3c46c8b568457080c2ba822b000a25b2115c2030aea2a92101c203000a174c415878b20020a2459b8aa916160ecc115886f04ae1cdc5db8f4485130afc00285d310561e2c14482b3154d0afe2e9882b0f16001415f934b15fa5114051800509a221bc57e85d310561e2c1018427097e25f215fc5d31056400400292a715310a261158288852b3ffc43d8c8705c5080e002856704060afc2e9882b0f160a5215fc203154e159c2e9882b05674004896429584562c2c144d34b15f908ae617943116a205c459a42038ace01ac11585d3105220ac7ff887b0f160a242f88202851321ec7ff80050be22b6a132cfff10f617c2115c567000a13442eb882b0f1608ac132934b119a028c585826984ae218a132c00504bf2a0c268886f28b108ae2b380050bae20ac3c58a9915fa0fbca22420394ea4d2c57441bd8b1e06142df90f70a3e1b6ca07406b80d6163c0de81bb26160dd447841cd9d4e3e842988f9a82f324cc0bc8206831306242098246837b01ac2c7812a83671184909412b80220dd412f40c38ade0a9a035c1b30256030c03583e5037906ce095806b03660f9450241bd96564c0c58540c3837204aa035c1b300d606f415980c3098615a40ff801a837b01ac0d985dd044a15a4061841d037906e641b81bb06ea06e42cc8181276a08a20dec12b07ba130c2e7882b20020994002822b0a822bf2061c0c3097612fc50540c38ad207fc00289e310aa27ea035c1b3025600142e088bd00d64c249829395071e08b406a806100da4c141c781bd17d2156497b88ad0e124f549e381cc80d704ac0d9822509b215a445e801b03fe01ac0ac945280d712dc45e93a70b8200148a98ff301860e3c3108cb70476433c134806b00c241ec62f8202837320dc0dd88b2836704ac0d98837121a0f6c1ba8599241e0e44188826c83670cdc5fb81030b3216940dc81b30c12221c2ad8024825704ac1448295057e001497e8901160620ac1d9878b202a05640dd83710406464439842bfa5fa2c2a14ac28908ca0bba095c289155211944e58005098624041eb8a9f15120ec4414882b105e21ec3d38777037620dc98584970b32169407386e50e7a0c0c12b838702560afc69c80a3185a18dc55b428988ca0a249c1801b07ba128c14a81bb092e1b94112946b209a127a251c00517d227e41f9d2fd15f90a56002822513f225c457e4289852a006c23284a307e62fa4144875c8947271c4e1869317d20a24425429588ca177411285dd08ca0f7414485d31056400400281bb254e0a5224bc37112050a5654c829506e2037c372890288cb00441ed846506e212b212fc3db04bd119624b801108ca2cac58582a30d26163449084a190f61d2224bc46524d22aa2232c01108ca4e0c00d4465a4d211949868aaa88cb004400d841d908251aa1f9ca8326062a3a1f8c01100350bbe9348a0485674c34112429589862712144c569044909ae2c68a8e84bf06ec105920f010e0c444aa42538ad2) (q (ReplayFast.packedGroup 6 0x1a44fa8895136901660108225012e06b49348058835b0084112806f063626fc20e89b6812f01a420e89f480b3281400383c7004208941e8821128d613642b4882b230a0e041629245212e201c80080970cca01640d686e90dce25340c18a0311360abc603437980d2291c44a8b2a85370a6c4ed4371a0ce001a1aac9b9112a281219dcff5000d0cae20e8a048043008414080068653001c51d92ff14390c7682380a8862308443b4430f84ae0c0c1cc42d78ae21bdc5fe42d384ae01ec0488dac854f16fc9e2429d8f1a1e14477429b81e62b5a14ac4292496181c3714289a1d6482c114426b87ae47c2134c3b104ae0da4194425f86d609544c3406da0ea47e4036823a84ab059c0b68aa884a71b448dc41fd95b62b9456184bf04d106f623092df0fd21f1209dc1bd25c50306060813b03fa0c9c2b880a90ba620a47ff8253208e0bac56d4253818204ec0fe85710ba620ac800878b064e02a426887cf15b629cc37087451086309c8a4876f01b62b84364866f158224ac5db82bb17ea3d2a0fec0a90276006c1d78005033603042b884d1123e23d42e9882b0f16400439b866f15322bf461382bb01462e1c25f8b32827703042b883e10ba607f409d83b51056400439b866f0152411c067831709a21f3c4728ac315ca12fc11bc87d170d07fe5e4898c83fb0ed406085710ba620ac80087370cde02a426881ff0e8a3c7c0fe809283ff03042b885d3105221ec5e480a904d60ebc0608bc9062e097c054413b8152411c0cd838b16560a9c5a540c1923e00b40448a51018200b4517831114ad030605484d1018204ea0cdc103118104ee05485af0276066c0168a1d148e0a8c054867101ce1a4c2c684a10535066e0168a3a827700b404480a909a2034434380d7027e35f45b88953038a08fa061c0cf09a223040308142818302a459e8393071e234c0ac80cf005a094c06090c3047604ec01e863481831db452d40a9818202a4016802100de066c0618a4f03fe0cac18741ff853a4d5c51240c3805a02a4061819b8182123c016806f0152066c1888a6083370304054806f005a0f4c06d925506e60e4482b886d0a820de450b40c391120952060c02d00de022452880c114b202a41da80c3005a01bc0548a59033640ac50983791439030e51d829527a502a648f802d00de28bc05483570185067e20e8a5a818702a41c580c2815300b40378a2f033602a4016806f033d02a6016806f0a261a2c52c88bf0182287425d8b8b08c20de4415931320aa1e2c80084df0151067e52c84251475066e016806f03362e2c52c419b905221ec2c68a46818700b403780c30042066c527831d14d5066e016806f0186066c016806f14b200b403781ff0976067a0ffc02d0f95067e0ff92e11481066e016831b004211e40668c15078e166401688e90b9a0f6c11f90d5038a012401e895f02861a1433f86ab0d5212243e5859323f23fbc16b828f1ebd062e5f182d081ff03fc8ad80630281030e18d801b145900b6934800703160ebc0164031854a00c2016c18b000e0a94061802d05a600c62ea882b26920e3c018418b8316066c0cf418b800e067c268818a833f030c01682d30baa20a44158fff0f16067c84e833a833f00b416985d5105640043c580070b1e0eec8a48737179a309c364866f02b2028c47e419b871a001a0c5c5bd01a21a1c472908d0b561902061c007018600441d78ae709761184016820f15ca062c57489dd07de08dc80b8ada8317001c06183af00222b9c0168c0b15b62e2c415878b20024e4ca2891492102056436482468187001c06183c3031649641d0847d0719062e18b83f101d200b4605847f15cd030e00388e5018503de1158adc8187236416980c302564c2c2b3858f01ce062c0ff83f081872b9456880c315d503d64b1819a812b12a407b80f510021d6c29c86c109c100b6003802d118a03340a18139096e039c3b2809483172cac4458b50812b001c01688c5019a050c25b906717660a0c04a8af111fe2b7204ac007005a419c5d9828306aa2b6c04a8ae8809f302c318402d87d649a4003801d009e0dc45388a7914ee0a24016404f800e00741f59269154e2a3c55289410fbe222c2b7819e803b1a1c00e8385071a034426891ad211a013c0c5858f28650fae9348aa524d2001c1d78aa7098a0fac4ff85d487d749a40088a74846f13142ba83eb080208dc415931d09ee253a1f7c4c507d6100427f43af8d0e00741c280d1235d030601080c0871316f430d42d5a3ba0b521c3c3d925b50cc61d0833085bb198416e42558042095202ac56700a90e16472886e86af00441c443558e8a27321a7c8af016d0d161e08354866f0044492432783aa022218dc317068903a618b80e880df0754037400388d6000a177c3d9069d0b76350894a857f133c16e424d90fa3ada0e0c4bf05dd061e159934a800f49a4003406b894a0832019c0f10499001e019800700d6001415f8b0915862bf4108818713ca13242ea8829105640041da92a70e6a2c2c364858f21ee135c9514187857e00cc584800515fa001c0c381c116161ffc9534187857e001457e8007161a10740c38b0a857f2044019806b15ce21d40028033166a001c46c8b53083a061c5a840a5814a0af211bc4c5080215d489c82038fd6201c2ca41c1830a310c88d80471289061e1ba853480ef) (ReplayFast.packedGroup 6 0xc2618083044a160427192b90b9251940c7817d0222421404586110902045a041c071001e006c037827b006a0ed42e9882b20021cd44168785064e020c044c11500de07549d7809106d201ec04440838a5204540ea8b07084201f49d7809111de0c8c1b18dca8007003c00d806f04f601c401a83b50ba620ac80087350d9220b43c281150b82000c11281732571000e00781d500e2006c037827b076a22942e9882b20021cd436686cf105e1f9c414905510f619bc44a85c100061f3c4838ac315ca19cc265842127b20ffc04180a30156126c207845f0f9a190c3a6408395ca132c4704035822a2254585803515d2020c11284c301b30d0c9b84083912a0ed426188a50ce625e42e9882b20021cd44168785105e1e941b4807b11de13b412b8303127a05ac0ae81ab05420a7c075863d0f7d00d601a85d280e30ed4007806f0036020c2b385710af6280405f819b01b22d3457280710cde1cdc01b886c80e3138c26880cf0b8226ac24c8d7d0822118c5f784eb10da01c407b873481b3003c059c1d52899020e007806f076a174c4528829105619bc7ff887b20021cd436480830166033c26889ab211a1044231800f00de006c0cd84d1019e09ec193848903fa45f43078c7c8167020c00d800f00de09ec1938a0113ca07549d7809106d20204044c2571b92374c38e8dcc81070ed4452866f0ba620a400d800f00de09ec44a832703aa0d5458580cf09a2066c4d58ae917ea0994126400f816602240078a510106130c059800f0112020c06c88651459003e2478083098602cc041811501fe08941da801b0baa03644158a2f20024dc439a92a7020e0414364800f14b503fe04180ff0996123c0598a5681ff123c0c185d5105640040cf80b30112020c08a8a3b01fe295c9d78091061d067e059848f27a5060e00d83d90166020c08a82a504f6009c1a785d510524e1c06d8a2e82af184499c84708167055c00d8007016600e415283c70426232456d818306da46040178a4a81670c5c003801b00720a941e3818707b223240d18059830a0a9c059858f00b223520abc7950105048e15283d90fea124415283d90fea40f413986eb09f20b3a04bc939000d020e04b8083063a00b400d8a5d11ae28bc0918a57097e175401b8828824700b40448a5114b606dc95340ff8112067c52840978182020e24789b90426006c00380391272020c04b857d13a5025e1b881870036084c0038939010615f44fe85690031020e00d80070072061c195809713a9016682d82088037247c09180ff0106016400d8a8f186a1e2c41585d5097e2c9a091c12301fe07540418059165a1fe41bc412381fe15c40e0815700b2006c0608083024627c49eb85d7114a0f6c415882f0cde40043f38735164e1b2421093d907fe0da407f807d0ae2175c4168785105e1ddc037805905ae07cc0ac8b6b043e168c1bf41c181fe0754041837882af055c07fc08301fe061c527930d00b1061e003802d0ef503fe04180c101fe061c9348a19136a4bf406d8a38830f016443280ff8182020c07f88e7136903fe07f818700b20304041801b151e27c4480882b0f16514459381590ade10840dd934f0b1e0dd441f874b1f7d061e04180ff06e2291a07fc0c10106016400d812303e22caa041c7d7010503de364800e81d320ac3c58c35112a2aa2041c0e900de016400d808301ee061c06084d101fe07042de85c30b1a21fc3c58c350ba608ac2b38ab304d6138c30e81c712a6032c45481428383170c1ef85d30af6163443f878b186a2ac20c3c5c30baa163443f878b186a25d207bc0e9010601640378345208e267c06e408381d2016400d80830b86174c2bd858d10fe1e2c61a8aa48107016407b838b010503de07481d50b8651342e940e9923e1f5c074822b14ad03a601680838456280203cc1bb228d01a66568c3480b301640168079010601a451580e914e230d43c5882b1382174a074c0790106016418e8ad0810701e402c802d063603dc04180e9030e01e41158a76830f016418e8079064103a602f8c34810701640168079045628c203cc05906ee01a4074808300b20ddc0c383d101d22fe403c8a97151e02a426885810e8a2a442bd84bf1fd101e602c80a906ee061c074831d019e070426884e300d20ed459385810af622942e9866f00f220a20e0c059063a0ddc1e880e917f22cb20c3c0e900d222541598c35152a0c7459540e9815200b40c38a1901d216f40608a4f149216040e04187805a0c7452340e980d200b40c38a4c80f335f45f7405980f2016403482c51456225456b806f01d22b4451589d101b62afc9d782d2858b01e402c800701b62b42157c9b113a630d43c5882b0ba615ec4eb422f945e2f2456d41ad834645ec53a40798fae01e20d1cadb083a2ba203cc0590456275a02cc79500f201641bb8069138626d4041c2b3186901e63ca800706ee036c4f8405980b20ddc1178795010601a42788211112e26d44f081ad076a0f444f9857b114a0e041628b9d212e19cc33b81a30c7e12a403c9184845f01641bb80830ef61e540d6c7cf1369055e7fa806e81070f440ab8007078e163c2df8185045e1dec1ba80b311aa082403289f3010615bc5d74097878e0a9c2c7818506ea02cc46a820900ca2444041882880b31e5402c837700d227d49c189c280b31e5402c833b06ee))))) (q (q (q (ReplayFast.packedGroup 6 0xd2002c38f047d000e001801b080a0012001c91f000e006c00188d7000e03040078b38802f10241de86610d65000e001800f002e210c1dd820f15b60acc80a8b3302ca056c2bd8071175d005e003800f005a2942001c0070036003c00180c11542005c46b8a72802f003c0018007005a286c00b857b1535005e001800f1532001c00d80a9002e2a043a283b907a213442e98023105222ec7f4871f26b1005e06887d2800f247c00b800700320082003c77b002e008401b868700360eec003800f14a2187c5f38b3710561e2c8009349272640548a482c702b21b249a34019801e0eda003c01b000e24e400c8021000e006c0c3803107ba0eec0078901105220ac407878b20024e4c9a4901522920e440ac86c906ea06ec8cc835f048e1b9424f8b368063001c007801b15b600c42658b32806f233c0078b348043003c4fc40198036001c49c8017801e000c54c400f8006006c0078567003200b4054801709a200842de80370af630d40b387890f2634f47ff887b10f21b243b7866f00d2138c19285210a3a2e44025810d032a2b9400a87450d721ad483e86950de21582034c0c1123e2d3201bc0a90ace16f400d802d006e138c0a2887f0f2e20ac2ea8325097e235c5184037818200b4532891f0319008600c801b002e4e0c016800f006e01a461a82b3004101a600c80a9002e4e0c268802d071a298c52084bf0baa20ac52d878b20021d14466876f05723e9201bc0c1005a5124535402191ae100a00bc0190152003c001801b004215ec2688aa5002e1d14542838506d2095c1b98f4e8043003c00c83b5015200b42b380030036030451280210e6a4a9c3648a230b7a138c50f92b928ca2e4425f804b0baa04344148a151ffe21ec63e89a317a5008643688770fe2175413280368033003c00c802100de020c044822500d216f43658ca880d302243bd938300d20252044c5710ade022497e8a3c812b4bf452040898ade15c4480801b10564d241df8a56810701bc007801900424e0c2b380030036020c11280890af630d40b3878b0f2634f441588790d9217543b784b70cde3f0450085bd09c61d145c886b505661a5448b82ae811326fc2de86cb124e26ea041c5291f8901be0108019001e159c00183b500de020c11281f5012a15dc2bd8ab10b7a138c48087951056022453b409583ea159c0018a1f0aea132c51185d50f2a16f4271882b142a022680082150b921cd484286c908c62e4448b4083800615c448c406f801e006400189c9135d008600c800f00de0084112856f0106022446e8a608113006400780211f89020e0378003143d0066003808306fa0062041c00f0106025404b80070036003c0c3856f054a159c05585bd0f2a022457240ab8da6061a04bc1870ade001c00d893914010256003801b1272003c041809511ba061c2b78b48812b001c00d8939001e061c2b78a0081130f74480882b0f1640040a288cb09ce139420984110c22206a041c00f030e15bc003801b1272000c552403586ea020a007c00f006a174c48f801b041e0ecc414882b0f164d2ca28816f02c201c461a802d145e030446b8a5c80e321ec7ff83d104b20b8c9618bd30492025201ac91f006900de01680030036285406088d7144900d60078003003600dc01a88d714e900d601a80370b02003c05484d100463c3201bc03700062aaa01ac00f005a00d42e940378182003e48f800e803340c400d400f80360f64038800f0ba620ac3c58c35000626e4194934f0ef60a0400c822f14ae01b42108f0b1e061c74773400f80e200dc001800f143a025c00180891505025e2e9882d0f0a000c50e801b07b21dec14082a503fe01ec27681a10476251c5528091036101c60078071001e163c1ba801b0006174c414935914ea020e0dd88c302f101c62e9882b06ea163c9a78ee8806f000c4e34035800603a450e400f8006006c2e9882b0f1600dc1d98c35119a51449a580a3001e1d6445292f30cde2904821836a801f003c00380030ba620ac3c58037119a028c01a85290766006c1ec88a5269e19bc00c81ad06ea06ec8149393072246645ba835f21be51c44be8cbb11a100de001875d123e2aa201ac77b030e000c2e9882b0f1630d4a28934b0eb24bfc520400f812e006a001c035063a000c007832700e2020c01a831d0006003c193806f0036174c41480c103362ce401b8ada810700d418e8003001e0c9c03780cf00362cdc2bb808315fa43d4452866f09a2066c56d8023046d020e40b806e80e315ec59940358006003c19380350af6247c599403580e221940078083006a01bc00d827b00060c9c0ea8afd21ea130c48088a5105e1ddc59993af012201f4181812f0576371a041c0710006003c19380830aee219459b40838106089401a800300e2003c037801b064e247c261827b01b22bf2041c07110ca003c01a806f003609ec001832712ae2cdc57e90f507be130c452882f105a037c33b86730eee1e1437486e70eae01ec49e812f01da03ac05586bf034a057a038c003001e0c9c038848f15b501c63ca8035801e000c193848f13f1000e247800f00de170400d83b500e2045400185670ae215ec11280b309c624043ca882b20021cd436494650a422b94209817d0b92055c475400380e2045400d800f00de09ec1da85c103aa084c2e9882b20021cd4364803503ea) (ReplayFast.packedGroup 6 0x6960d681a50ace4a2c2e3889d036e171c0d2831703aa06642b380fd02ce2f0407081b30af22c2a0dbc5c7034a159c07e8167062e0754122922f0e8e06840cc85eb0b720384048870f06ce06cc2bc89eb00fa07aa0d9cb110a8a279a0d2c0fd034a06b42c2858b123e083c5868b0b12e60aa4584852f100906c626989e4835b247c07f41ab82ce0a745e641a581fa059c18b81d51cee06640d285c71139069678f874501fd068e1e882e7046903f6541920901f9067e37a8968814b1e3c3c687a90f7a02920c6c6011b4a078c732415d82ba1d4c0f481e71b2905766d38ea903ca399a085cc0316da075c61540e9874a00bc1a0403381b64c34014803102b60f44000813b022a4db447680f10f3603e43b08213078e4e649bf80eb0d160a941ec8ce105ee40f4166848d01d2042c019400181b6057409880011fea03e2000c029006203ac0798147022a30d43c48fff20aa06340ad930d00021a4c259415d81b6051c202827b006203e40b38c350f121e347ff878526da056c986818311dd006e0b0858f003605920abc15700524e0c0ae419b8c4e18b435c4195865a0b720c6d09d01d5061e1ec86f9075906160d488aa8007000c55e418380061ec205bc003016d05f6001824a82f3000c6ea417380062bea0b7c00315e905ae0018a6c82cb000c5ac416180062d6a0afc00314fd05760018ae282b7000c57641578006277a0a3c00314bd04ee0018b548263000c5a7412f80062c12092c00314a9048e0018b46822f000c513411180062b32086c003163103fe0018b0e81fb000c54540f980062ab207bc003156903b60018aa281d7000c59740e98012005414387b681bf15b45c940d9820a211a06ac66f0d0a058c09140d1981a1f62067d02d04390306248832d05ed02ce2e3886b18aa1dca055c72d0e5e0ef2054c38f232d022608a8038803b000c5ad8097003a02a200dc4d90da205c410785670036141200ec003165e2bb4044801d16a902a604b800315da2cbc58782a305fa0fd204bc00316b6000c59d8aad261600440738b2f0d260f3c095858f16b212d45aa80030256163c59d8aad0766083c1c6800300222cbc1838b0e812b21740a34089842211842c6887f110622143fe87610f3a22dc34980f908f50086007822526120084982408380064cbc58740718916477202ac7b300aa01c41fb844b1fa901c622b942080df000c5878257167501a60018b0f0606282201cc00f01f900de64e83bc806709cc4d6401980062cbc1bb8aec801f0064092800e8033003c00c92c9003216446408019006e16ec00789f9166a00e457e813115b600cc5994039966a164429483c7054a419c59b82d516660d8c03740378032003c964806900321d0c42c85a30b2217bc266813b096e16ec098852906ea00e4038828901064f8c5618ae704ae00da041c08316a22d2c58580338a2200ca041c4d90da2020c044856b0842093a044c7a31691020e1088b09160e11848f6803280e3280c4f289d5140a280433c8211037901a600c8591001e0f1c03483e280df10042b584211f9101a61ec8375037e1a0410540598dde0bb200cc0190006232459d4019801e208400c403799561eac1604019800600645878a091a722d5412b80370d921b445ac8185275e091c5a7841109823adc41392e2807310a43258294806f000c0078a0900322c3c69c8b550b8206e457683d106ea0f6401b886d1ffe21ec39e86e52792217406a80f12752481a01bc3b50e690066001800f054a0f1c1ec80190da201645ac40198006003c13d8b5508c2282401c8aed01e20ed41e882110e6a21b47ff887b100208cc29c873c801f00dc00783c107a64b1a007c03725b2006458e9269006e16ec098800f00d200dc00c92d90b222bf44198c811669003e1ba8069079e00dc2c885bb25b200641e383e30f223fd48338ff3037e028c0ac909b041649cc03283610dca003c56f8ae115ba10042b584c70e7a080c43f400f81de2cdc59a800f166501a601b92d9003227e2014c003005100de2478003003200c4014803580062822018c003167500b6899823f00430e3c66640198032208c0018021165e0f9400c4021800600641f28a0907b606ec985883706ea039c2cc939500422c3c17f82a30ec61b9403c835f12f60e44868822c8043000c1e38ff520ce1edc7f98b5516b223540ac939909b21b4403087f70416201c9774019804221a401087430b2221642f7810f0b46133409d87bb005a00c44cb8019006a00dc5954035896e1b4401a8af7165225fc0d940358fba2c245a482ff0069006626687bb005a16ec1e38ff302b20062018c9f11402280c502856b080203e472f402d821e27545728ae715d2265c0074019821e0844018899700322cac593802d1651006601b8019169215ac725401989b2084400c87971a5100de3ee8b50806b15ac72d40319402280c502802d8ad6118426c825280470bfc5844021a4d2000c5768a09165e084407783cd00422c3c17f82a306ea00b49718b5909b21b443e48b550b82454c116815907220e3c01186d1100e0c643fe88310a0d00b60018aed0006028c5978a0900422c3c17f82a3076a0b943d382570579008e3cb87af047100860018b2f1fea1f745aa401b800613642b38253169e11bc3f940198da2201c80087fd0a0e11b42d9400f880215ac72f40078b1e)) (q (ReplayFast.packedGroup 6 0x1e9c3c580ce818b0f148c0405f8b7a0eec3c59001028a088c3b785ab1039014e48f813100be162c06286c900be247c0db8a010262014c07b814b102a168c2e38781054205647ac414b80a603dc06286c9123e04c402f85b7036e28041078b4916c63174230878f0f26165c3f784d72542071a062c0c500a603dc1dd805f123e06dc5008131102a13342e382a10f2e1e2c8008c270e72028c42440c5923e014c5a480f70776247c098805f036e014c07b87432452171c57283d10539017e48f813104622b94928805301ee247c1dd80c500be04c41188ae50b8e2d2c1078a5723c21e4c5e08294818b247c02f823115ca014c07b8b4b0262083c0628a5712e62f3c3c98294818b247c2c8813080bf247c02f8b07123e06dc0a580c51691052e48f8d391401031648f82750261017e02980f7123e08c45728215169606dc098805f07ba4c1452b8169270617dc599866f04ea247c09880530e86031202fc91f164e014c07b83bb04622b945a581b727062ccc0a5805f14ad052e48f813100a603dc984837b02960ccc2ac4231923e08c45a6805301ee0eec48f813107a206dc500827b246616e48738b4884f7247c3a1813084630f4402980f7123e2d2c118818514ad08c648f81b7140208c413d8797054109ee48f805301ee06dc500878b25e62c1c029891f0f1625f41e1836d06162f4407b41b7923e0a9c57283d10262014c07b84d3253e1d0c0db8a57169a1bd42c2827b117206844558b4a836f14a402980f7123e04c4269929f0e86295c0db945b030a0564599828716950a9e48f813100a603dc10792510b8e489c1ed930d14ae401459384d3169a039c34983bb25161d0c4b98c330ace2d245a5846102d20a5426c92df10061e4c4028761043a140c23984b0851b1f943944053891e014c15c8b4a80a70abc572813100a60a9c26785c125d60f445a688d302b20a3459986d117860acc15f8a56857304c495482a6856704c42c5859116962f0c52b42af80a625cc09842a78262014c4b98a0105421e643af879715ca04c401c8a57054e08940d480f10422014c92682af169615b426c87fd094e14fa157c743099a4b9a153c13104ea014a150d36d15c9014e15082a71692014c1578461140212f4593869310662f14583869115c90abe15382a109a6014c5938b4925da1d0c945929f0b162d344b780b71696136457281a90621014e15382a100a6489c572821125da4a2c94f858b169a02dc5a582eb0f3e0a52029c2a70542280401c80b7169212f423082af160e17e4572821126da03c43cb879b0f321e7c3fe87610f0a135c25780530b8a089414a85370a562d2c2c58bbd09da2cca029c2a10e8617e457282110b76014c14a922916950abe1538a011a722d22153c9610543123c09840c598ea2df4062429f902a02da02fc05f23c10a768738a00852b2d246848b4c850f16dc2c58bbb0503166c965427b8b8a179a132c4290c0e181413241b3836609ec74584571d1909ee228844b1d2509ae0578ab7015a2c52132d0750026005464f41ad835a02da0b8c6010fc2063208bc1990006045a0b5c5a50bd5045e05b8e7101630da401840038006045c092817102d5000e00180b101d9097e1fd842e84b3197c379869704e6196207bcaa501ee1d1c1b980931549095693d803884a7106442b8416806b247c01a424fa69640ec2d9417d82fa04ea126c0f90276197407f424b877203fa124c3b301f1091e05482f084770b0c248898a81e703cc07540b9817204ba0f8c635120a00920f3c029194a00c20e3c461101100ce0e38161006603e41dd820f0b3200d40148083006216f409d8b170f121e343c98fff20aa1e1423084bd170a4db40ad883707b6051c802816711de039c29584ae838f00cc01a80f9077616642cd80830b7a160409d8b170f122fbc986815a810700a40f840338072170401a81c70066020a0e3c1470b7e05940b083e1038300a401841bf837e071c0e081e71c0108e6838907283af3a740eb8e74846f06642859224846b070c18a81d284670f64406422f85d24512115c3d90bc1087e0b6856d11dd02961d880a504390826848940883ff07fc60f420384be095454c41ff8db2012c80140b5816a27aa091d1370bd502ae32f8661015502c60b48122815f02bc05880fc83fb2d440578aa883e705e401a41f1806203e49c1816483d3010488241b7969a06dc55241e7838e10f470641c7837e0704229843b1c05070622b8455084506fe3dc93fd08b2110c7ee40518be601442b241a5834a24b43aa860c837b2be408541b99d42075c73c41b39b36367c2248da2835b1f1c0d681d703ca3a7a0d6cdbb03b636920d2c92d034a112c2198e02834b37ec21f8fca830316748af414ba60a32540a5942e82ef1e842e385bb109a06044a98bac817306940d680fd017205dc2b385850b162b2c5bf8ac882ef02e4562874301fa059c18b81d5251617bc4e784cd01c205dc70d8e27033215cc9118aca81731d0c18b81d50366162c2db922924464a2c2f785a3099a08940d480b907f62e4487485828173038407e8e9f1c3a15cc16d80b8836703f418b81d5033206cc3a183d103724a2c2f789eb099a23b458a41b987a2059c2c28b1b036f06a488541b382ce4d2c3c4878d1ffe1e140db8e770b0a06cc1758b12836f159c2bc928b26da279a0d9c3691329) (q (ReplayFast.packedGroup 6 0x35c2668275044a06a45d2856d09b206143cc879f0346165c07e878506ce0da422f81ed15fa0af40ac80c481af0c0c03c8b0b000204549f18069031a084408a80f126da118425e87970f361ff43b084d709b212bc112841f0b8a1614a254079800204549f1806906064f5403c818d01e24db423084bd0f361d84257841f0326067c1124079899a04549b687990f0a09d411281a90b16049c57e829509d90006022800101ae0c0c06c807b022a01e457e930d044a087c3c182a880f3256c03c40d981ae01ec013800109e205e402282150bf2062c80c8199028204540488d9681af009c0bc8045016e13341818a3b0d0e053406b80d8804f01140a38115028a01a40008179016204540a2807b0062009c12480f9261a037c112400182f2011408a80e700d205140a38027016200c403d80f902ce4c3410781eb179a06ac11287930a5a00045c2813a81cf05e41ed8045042a171c0c385f9039e296c554818b00f6406459b814106d206ac0f585670342090c0738bc116a212f40fe41cf8b8e011414f8179030e0a942e3817f0402073c2064201822a01ec1128295022a0114048858b1b75062e1ed83970e5a062a0c3c30302f20f6c0228115161628ec03d820701fa080457e818700f3045411283db012201b403c4207848201b4112809100f1080608a81ab0ff20a541124187839e061c9b885c90afe0d2c937418b831624520bcc04502f2080408a874300fa459a100c301148d07f655481fd077613d458b41f9856636d20f9c85b071e417a0f4cc93054a091a0f3cdb7043a36d20c4d269010705e408a808901f201140ad83750076020c9ac878910da079c5e691490276056436481891a9d06769c8934a807749a401d400f801e089204dc09b0589047e78782b71de5023672382811c9900ee2c8808d0076163c08f8115028a05943688030823f01fc6df408d8ace04543648591028a02242c4858f044a03e40b2899b006100ee2c8820103f2045403481f3054a04541ec868120b6322c1c8808d06b60d7c01d803f0caa0ae2022d2510089041e6dd811f1c4d027e2db84e324de027c2da4045a4d205e49288044820b416c04681e9007640fc454404586ea04540a28089008a06ec003820b033a081a03cc1931b6d01169858105020e06ec2ee83dd24d20dd4034806d191601e412c87070e0613e4358804523124372169cda50a7636da165c1931c010b1624184688587134405b42c18012106a12bc3b904ae0da40b686d10f820aa215fc58b25250af65fd916b05964142052c0ad01490a8e2dd800f24ca0892125c64f287505f61dd83b901f9033e1b780ff01d6059407c824b05461b7c186890d0b1a21fc80080cf0ede028c0be866f09a20e2215dc0a920bd09f61cd936b015109de13b8f051e2e087477b427784ee097c1598ef084ef3c0c1118ef483ef010420b85b7271105ae2ce816a82bf09f466e81f702be09da15cc4f905a109de7bb8f9704ee3d4a029c44f00a50ade228805285671134029407f80fe014a157c4b900a50a9e225805285431124029429d88aa014a14ac57300a50a1e2b5805285031114029427b8886014a12fc44100a5096e21f8052847b10f402942318876014a115c43900a5088e21b8052843b10d4029421b8866014a102c45900a5080e22b805283ef114c02941a5a0e206920f8c1f704bd07961ed81f0836306c407f40b3831e02ca0f0c2a509b905060a0836a80d304540344177878a1ed20bac17502ed036606c8bfe83bf0e44198405da61601720eec5530d8903a61cb80e880f3224c03c416f87b21baa00ac0150efd057e223805282af057c0ab816e83a3074408082710455076e2bc805283b31bb448e41238b8a048a03ec07d00a5071e2608052838312cc02941b78aa2155c242418d86062c220aec15d036e0632089c049022608f20d6c205035905760ae8b3f03b6077c6cc41bf892a06fc0ed81e51b51044e064885b022501ae0358142837f3a4473481df1b3d015602a8052836f07640f081dd1b4106ce02981b310a230a20d2d0df22260bc20c9c42100a5062e152868501aa0414497412f8382036c014812f015a086c0ea8115060601ec99e8e2082ff0f74838823906c60d2c675414183aa080a093c19306de1d0c140817f00b21272040c08100a5040e058814681c706fc02940b98336106a008c91f0021007e45880528023489c008883502060f7480285990b46235c5fb83570ce2007c5fd816101f204ec07f817d01c6083c2308679028212dc90991d10d9213642928164803f004405c801f01c7489c08186710276004441a824b06ae05f407c88d702c20f745fb8159047a087431a87890e824154345812700a5007e31c8347003e1a5430a401181722fdc913810307ba00441ab81cb038a19c446380b7016200c407c816701c619d40378e8081c7417c15283e9090e1a7c178818b027102e61ee8103200a16642d188d717ee489c008835706de19c41a888c7016e0c1463b83a7054a0aac33a80e3017218d464986a3034a04dc15b41a580a604e4023874f065d05061ee8103106a05041c9801f05e21a541b78615068e23dc5fd90df06b2072c10a896b0e4e43f40b4414182060f748028141027e169c01d825a82d30694029414b865e014a0a2c029006904c62008052813f027c47940f790e605b43de8268819f) (ReplayFast.packedGroup 6 0x49a42b1803300360dd401e4033a4d20dec605804f006500f63948359041500e618583950d52193405580a91a2a322c498401b81ce162409d801b006100ce07680b2804f134c0004015802a088c62b8ef8802b3c8c2558e4c801b03ac09d847502b5001e881801e8003247c00a800d09e203fc00080070062051400880eb05fa033a003c015000e051c0738c350f1221ec013858d01d5009e0a38167062e03fc00880350206009c03780a4802b001c006845d006600d41c580e7007202dc00a866f0062059c2fb4015800e00340198035007202dc1c580e7002211743fc8015096e058401880eb0276064c61a869308c230c43c44015800e00340198035007202dc1c580e708ba1fe400a800901920b440268049007e06cc0b38030802b00cc01a8011001a117400a81cb038a18d445083e912a60284168813d08ce18a435986990bf6099a00ac033006a0f6c00a80fb017a090c2d288da802b00cc01a83db001a00e41c5801108ba001c3fc803d002a1f8c1b083650742077c0a8889f059e1ae48cc871d0a45005686f80150d66214c32886990bfa019420c8168802b513c4919161048600542d18599109e149201ec033006a0044446803d121a45fa01ec90d03c900e622e88e48067001c08a800d0ff208941ed806d0326024403f8db6800f003448587f907b606ec1ba858f025600d41128189000e00f415281a504b213e4019805b020a00e202dc03500be13540e6403d801a163c09587f90376003c0738225006a062407580f30d26071c0e087f70ff61e2c3bc8bcd007a04b2003c007001a163c09587f9001e039c01a805b015a03fa02dc189184e1e243d680eb250e03fa003c007001900f60ac8076801b247c006803d02ca00c40a383e1261a0582006c03d1ff20034008930d06de016c0d0816501d60fe40b084d90b1a22043af81930a7d01762c9841b0295016e01e8ff9001a004402d830b00020f6c10a92dd23820c7c64590df0caa48f40048e6101d224c402e86fd121d01762c980e302ba0b0a02dc3db050900f61ed930500b6000401e405b866e3d9c006403d923e025c006c14500b6003401a803d024a000406c405b807a0034000816501ce4c3411283f916fd00f60a280350112039c018816511b20314112403980fe064c6f0400d828a00d4006815702ca00c40ce80e6801b059401880350112051c0b680330da200347f98e7b04520f1c17c806f1cd9003600680eb006a0224399803102ca1b440a388e300f636fc19f8dad00de0f1c15280d52681003601a808911d2051c0ad82d901de042403e91211b1900160b281610062095c07f4001801a00140008ff500b900b62448364804305b436881db0f0e09a2000c00510ca003401a80010042024403f8db080430f2c0448034801b25cc002c00d005a09542e385bb004205d44338ff3018e02ec3108004805b003401c800d0112017401a400d805a00f40068144807b2264016c865016e00b40008115007a01841e3805b206d018605b8865005a000408a803d21e640da016c03d02ee018c01e80b7006a171c2dd80610132034c0238043005a053c3a185eb08561c7c00f414f9da636c40f18e6e813300d404c803c80c7053c01e806302ef033402e80c70131018e01a8691006a01842dd803d10ca43ac5bc93d5005a36b45ff83dd03c24e8c6da8239003e36dc10d8db90d460bcc1a8828b1b6500f6432803d02ee1e442dd8061051205ec031814f1b0236b415a89e4829f020405b406382ee1e4401e802d00c236c443391fb071e053c0318ed500a608ac76d842b1dad05ee0bb803d00c202dc4328001206d05de432803d006a000426a81c71db100f601e800d801a017201ec5c70b7647ec4338bad071e03ec3b9803d252d00b62dd85c7005902ce6f58fb705023eea031c8190a1e02ca030c06100c60bec948886680c3171c899823f00c20e3c8d441438b7e432c136405d90ca00440a1890d00ba05ec07d859902ee031c3ed414381fe03ac17e803100de3ac49008289242e46448fe85bf035e1b440b2405ba352016c9804039807200361e3934308f2305406682830b320c24474873307b64c343ed800d007a012c4af81430d52164c036814a834709ec12f821d1b623b748b18ed4833f079c029827b1de106360c68fcf1bee09ec7e3418d831a014c1158fda831b37fc10e8e0680f301e47ce41418bc630f2009c6890a3217ec0a0801320e5062e6da82a11b79061e1538ef682fb492c8a691f9205d05e66e18eff04563c2a0a6c67d0792184a0a0c5fd082211a208fc11f1b7104c66dd825f1b6d04be6de81f91b75049e77f8f1504363c2a02ac055243a057a07ec6f50ecd035e06b80fd1dee086c78240fd854208f477840f98b32166c14640ed82ca04c409d40e7923e03e206fc7090e2a19840e1849081b304bc07640d79e023bcc1118f0e814f071c05340c3817e234c061840680f3378c1158f9480d309ec10e8dde80bf12f409d403789f200da01dc001022a01a49f1807900760c0c51d83d1011203f40be90e704ea063201dc303022a01e400093e300d228ec01d808901fa05f406b8775031a13349b6805f0f2d035e000811527c601a403c8a3b011203f40be803b07a208949ea80d721ce063206bcb0b099a049c57e80c5850e2dfa03cc001022a4f8c1088069060601ec1e880791616)))) (q (q (ReplayFast.packedGroup 6 0x41d40b44005802200d448f8a13000a01bc07f8011006a000c75e80c30029006e00d8003005a1a5448f86150061006e001802d0d2a1a5c322891f003605b40b2402d802200d400386b50e1a1aca00dc317016200040ad816103060f440f74003803623640088035123e058400d8003005a09c413983d90cde058c003905d03260134157803f027501367cd8fbd05160a5c14c8eb71bfe25747ee403f8a1a025201cc313046a322a00dc003123e0f64337801b007200fc07f4039802200d448f8405142600e201fc00102b60ac41dc804d0e6e0c2ca0a401b923e00040ad8003005a09cc48584f9081203fc00d813a807b004401a891f000e101411d8a1311ca242c08b4003807a1a6c38a871b0e3e00b41a8836f06ea09cc0088035123e19bc0038003009a242c01f91030812148c05b9163037e31b414e82311c09000e0088035000e08ec509890b000500f61b78375002200d448f866f007a0134509800381ce000c2fb404d828e03fc01881650b661b4407b403d802200d41ec803d0d3a1d04388871d005a0d441a6827104e619bc003803f0a464a04012804120e6038a01fc011006a05641ea85f701cd00f61b7802d04e6004401a891f000e1adc02b9189007a437c01f890b09f20ef42ae819b02d201bc720403f805a004401a80070d6e00f48c4836f06ea247c33780391426230400280b6807b00b40088035000e1adc174918900ae0d441b7835304e6247c3378163007a1c8488e862b0c8a25641778039078e2304305403d805a46241388273002200d400387170b0213a4341840927f205a481a81fa805b004401a803d007e1a74333869b009a00b40e88683009e160401e803f0d2e00b400880350d361a74333804d03a21a0c027871709d2102400393f901ad013e1b78011006a001c88e80e326d2469c020815e805b004401a803d007e1a74333869b009a1a5c1ba83d9000e00041b1802d0b26242c1de819b01ad00b639080e30c5607c41de8313005901360088035000e1c2c244819b0c5e057a01fc03d002200d4003803f0e121c1435b403f809a004401a82f502020f6417983a1007a0dd40038365009e00fc35b871d0e2213a4196862d00a900fe1ec871509d200fa027c011006a0bd408082f30742000488981d302aa013c38a86c7007d013e0088035000e000435b871d03e2038a026c011006a0bd408083d905e60ea41d0903d007a1bcc12c860311be2e240088035000e197c35b871d06ea19bc0b181b700a900f601e86f30d2e0e1a01ec3d9009200f401fc6610d36224201ec3d9009200fc01e40498dde4e3201fc4910c5e09e201ec011006a0f6400386b705e640f41c383a107261bec98389808073039c0b2824f006100660008018802f198432f81910922124c00b4029855e04ea008c91f00220f440788029010601fc0534029822a00e403d802909aa017c0488db880530f4465987970f1600a40188c3501ce03c47fa80ff038e0a4a01cc91f028d00ce48f8a02803b0a540ed80dd0b8a488c2fa89ca802300040ad40078022134c26880070066000425b801c8067134c48f801109a204ec1fe80ea803b0434088847502e5005633c813a80231344008891f09a6001c08a8014803715049ac886c802b12dc0d8813b01da19e42308c908023134c008891f000e134412640118b7e00440998a0f0451004600a83d904660bc417b8695003600442718139018e02ec49d84071169006e2df813725c608a40c7808e8023004426985cb0b7e084c0a18139072e026c88a8608802b16fc109801109a2134c1c983a905560ab4234801b026e04cc0638ff302860f5413886a3002a05f42e5850b0a32052a00dc393278500560e8893b107201d2006c92300124d841b78038800f001c00e803d001a1aa43558032801b00341ba801c801b00f4003800d2206134400a86a50d5a007c84082d1174e04cc82f4015807a00740038033007e00f400e8015000e036c26884d3009246bc3e8801b041901260068007017a0b1c0b7403f807a007400382d1174e04cc82f86a3006500f600e8015000e036c00684d309a204d409b8375010e0e5401e895d007e46bc15d91b70d4a006c395403f826e0e540038135007a00bc152801d010e0b245259276803b001c006801d026a04dc5f1803da71607ca00ec4d1016e0034881801d003e4204013401d89a6036c00e83c302060e3c26880b7000e003488186a90d46417c09982d12102067c0408db30e3e36ea00ec4d1000e0a940069103111e007c354902926ce3fdc05e816e802b001c152800d220613441e389a1032e158c44786a917c6007a003c00d000e01944918853026a440c00e898f17c600541708eb4803b1344006800728c617ec032892310a604d48818375010e106400a8ee71dae0a64782400789a2003400386ad124600248b0910302f1001e26880072102007405b8027810236b46de828f1b61007600380db09a613440068027007a013c647801c800f001c006403da206084c06683c72686305411381390b3616642cf8113250a1df404e8989091a014402e400d801a3fe400683bf007e04dc13e9252801b134c00084d3007a134425b800c807f01cc07a403d807a04d409b81e8807b0fb435486a3207a0bd409980a88067134c268803306ea3d1a019d2690ac600cc1b38121007a15f400d4033a206) (ReplayFast.packedGroup 6 0x41d400482650432084c10b80a11cc2009200cc00700721c7c0178019007e007c131804a8033001c017809100e600e4385802b000e1c7c02a802f044a0b4c00c81d7050206e2039c007005200e438f803f003e151c1a886ba807f00bc0484039807e015401c924b21be0d8201fc42b0073015401f8007007202941124047800e024201fc03f01ae1c64093403f80ee015401780290062012c01f8047009a02dc1ae8170808f005c01a805b07f6106c20b85ff0902046a01fc031002e00d402d803900ee015401483db047e02c403c8481017500c6014801100e602243898707280e42440238031007e12642d182ed0321022600880af0172010404440b9802200a405c4077842a00a402a802f017a0feca038417009a01da05ec02f04c616a41ce85a1074600a4422835f0e0e1c0c32a80bd05be00fc0858018817b0024138841b2526105c2fe8699009a1aba04cc0991b7902ce078829a810f207c06e407780aa01dc12580b30faa00440444077805e004401480b30d5e021c8418076817716d436181dd0e4502ce21580d6815b047c1018186811302cc056808904b63842059cfeb1fbe0a047054089847a02b203bc3fb009e00fa02bd00f0d6d012e00b803500b6475c02585150916120462780890bfe01dc0a9805709dd02c63138029009a1052055c03500b616d40558c9b0bfe105203cc03500b6105c20a800b0bfe17f464d8469011101de0258153107a50a2009cc2500ba004c03c800b001241cc43885fb082a145c03b40af80aa02ba009c013213502be0149075085217ec160409f813e27a2056cfe504063812055c05100b6142404440a79c8e088c7264053825e014c15b82051de902960c98f0a811302242da803d002f0e5c00b40a1837a02da04fc00b0cd1014e029812e813b0fec0d640539e2e014c77b4099826208141408f0281170174028808a812f146c10640959c8a392c1598e4c811f0ef42488148803b00440214001803a0002044c1410001021e15f8000810b07dc0004083813e000203fc16b000101ee091800080f3094c000407783fe000203ac237000101ce0c0800080e3185c000406f848a0002036c935000101ae607800080d347ec0004065a4660002031d22300010186914800080bf4944000405d8b8a000202dc5d9000101662bf800080af161c00040558b0a0002028c5b70001013e2e38000809b133400040438bde000201fc5ed000100f62f580008073179400040358bbe0002018c5b9000100be2c88000805b192c881834b05e900a62c5800080431d1c000401b8002169c2cf80170bd616c41d585ad0281005e00b801b0052008400085910b1606642c284cd0156134c1ae90ff0eb230846098223182d008600080290036005c2c8858b033200bc1d48115099a02dc2a182cd180a00840724029800200a42c884cd016e01f45b740298002006c00b85910b1606642698759180900860578ba88037000400b802f074a0d2426980010b22162c73080012246161426680ab23ae008200bc0010b3e08b400b882500e202ac269801a804341d400f401b80024b640488c6716de0adc63d40198032000200bc0010b1600042cf8ff30bca001c15188e90b0a41d4000859f045a01c47f980430bca001c15190d511d2448c00b801e8033133405b4017873e0e94383871f06bd00563c8800080231d0c000400380f2000c0348f92800b067c6dd8f0304563bd2001c07900d2014c6f040018002247c00c4001923e00140a3801b002200d4003800307b20dd400080150d721c0c04a401586ea0f6400380170e260164645833d10c1000600d8011006a001c1ba8813075e000434a83d9002a02ac33086a1002e122439283130dae322c9e4822f07920cf49e64015802a004401a80070002006c1b18375102602fc1d783d901c6021426d81f5036a0944174814d04b9006e00280b706ea00541b18011006a001c0b08029032634c47cd804d1f7a09fc7bd4001802200d4003800307b21ad435987410e021c6438d86610cbe000442e84db003601ac060401b802200d400180070d6600b435a87010e360e1c13883d90002217400d874109b60054a2b871912160824014818c8037001c00b80cb10c20162000c011006a001c00186b30d6a1c0438d838704e200b41ec8005000202dc01c8016802b001446c8146800b004401a8007000a005432383d90dea0dbc202833501fa07448da81c90036462409f80cb0499006e0028011006a001c00186f503a21acc83e803e802b006c3308011006a001400a86f503a202c40ea907d0062020401f86a10922242c189816501be008401e80fe807f197c3308011006a001c00186f50d6a00b438c84e92232065200dc015002200d40038003000a1acc34586950d2e006c5098031002200d437a81d10002056c07f92c310fe4004953854102ca04ec32288a680370004073803102ce51443c4887b2586056a00ac0050006004401a80070e8a1ae435a809324620e4406f4005803600140088035080a1dc40038003123e00040ad816101fe0f4417587970f1600540738185185e309c0b2813b0146242c27e4015802200d448f8007000600040ad83d1080a0c2c1b78213104a0f140b2826f0c4a088435986e5045d00160088035123e00040ad816100620f440d481a701ce284c002800717ea09848c892010012)) (q (ReplayFast.packedGroup 5 0x1ac0378093001a003c35191c706a24b444c18d3522c20024002400f80160f5c01083e7072e0e4c2a4804d000e0a44035806f001a003c21580130122007a009c00b07ae00841f3839700d601bc10a804d0156027c33586b0801f03840278215016e00f403f859b00a201d4009800f04d6076c0838de28027260c042817f04ed003e6c48d8716ca097c1598d850026360a005c009001e00ac005801d0d4600b4002401d8012014a00ac05d00121a8c01686610cbe4e84047400f801a0134840802b016e009c026800d0d5a424429391610052018c04e400b802a001c005891f27d1002e48f8015001a013405b801d00fa002c25b899715ce2b440079399078e1fec3bc80230251005600e80150015008e0518068802b247c1e8800d009a02dc03e84b701e2047405191a1002a25fc23a8022803b001c005801d091e275200ec007009a0094019400b809a001c0058033003a009648f8007096e11d44f8401d8016001c48f89d48017001c006804d016e002c00e807d001236ec2a18e2702323b6a00ec29503b6021c059801100c5002e003810f001a013405b8025003a01f45ec8bd71b1a004c5bd90ff00ce10b4005809510e201b200ec025000e043c026800d17b22f5c0098e45005e3864606854320fa007415b8e4c805f2f5c0268bd900263914003803308ee393c354800901290096012802f000e043c006804d016e00c406e82950012392a018ce4700623634046827b0a024242018c35d00b2022a017c02f000e043c026800d1c32391c722854304563632017c007021e00bc012c02b004900be02680070066391423b80a70d52393a015c00d008d0096006804d016e01f4003810f1b1900765b38b69009a004c839907520fa363c3028d9301360acc0368d90802f181c5f981d8801f2b9c561883315a100360048017000e23641128017004a013400691630a4e176a006d2690062003400b80250d461aa446c8007001e013401780d1005600bc46c8017000e003c02680d1004a515c35186a90066017c813801c8057011401d90270575003600b80250d5a01fc35186a9000e00ac1ba926900624f5431182d10152197c0068049006d00c646c8017004a515c0268ed703463b6a017c8d9004a515c002402b91b2005c0129457000e003c02680d10009009646c8011004a0dd4394872b2496025c0a5402586ea004400b804d0e5600940209282804b236487f8276803b064c62c8e2308ee3c1a00cc0090085005e00e800980aa009400480390e3e1c7400b801900ce015a00bc0390e3e005c012c0090061006608f80ad0315005e06b800980aa00bc014805b006a005c00c90ff009a) (q (ReplayFast.packedGroup 3 0x2c027806100ca00340039103002e001400183830d6210c49db80f90672024435d40038006002c0278215009a0034003883b0c761d4432989831a6a020c2af942903590016005804f23de50dc85a4003872e006a000c0090016013c000804d0d5a00f403f805121220014007807b0c921aa400386a30016013c33080150005003e00591c7238a20ea001c00d01224e84001803727a900160268009001a02dc003822528ae0a5404882ca8003002c0268007000a002401983d700420f9c1cb8549052203840278215001a02dc01e807f00a201d43ac80911b4235fc0ed80b50001001600583d700420f9c1c9804d000e) (ReplayFast.packedGroup 2 0x110032003402680b701020004004800b002201c2000c009009a0004001800521fe30940294005801a01340038003044a0004004800b009e001402880110079001605b8295001e0b2a001c0010012002c027804d002201840018005001f0d7413b40058012000404c80038022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32531 : (runProg 6 (evenMask 217) (s32531,get4 s32531 0) p32531).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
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
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [12] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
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
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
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
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h16 h20 h32 h39 h46 h62 h63 h64 h80 h88 h91 h100 h103 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s32531 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3704,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z611,(R (R Z4849 u32 32) u100 100),Z611,Z611⟩,⟨Z1723,(R (R Z6173 u16 16) u80 80),Z1723,Z1723⟩,⟨(R u113 Z2509 113),Z6849,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u20 Z161 20),Z3883,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u20 Z995 20),Z5089,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1951,(R (R Z6334 u16 16) u80 80),Z1951,Z1951⟩,⟨Z2770,Z7204,Z2770,Z2770⟩⟩,⟨⟨Z332,Z4196,Z332,Z332⟩,⟨(R u20 Z1207 20),Z5434,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R Z2157 u46 46),Z6500,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 Z3083 124),(R (R Z7453 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z496,(R Z4529 u32 32),Z496,Z496⟩,⟨(R u29 Z1470 29),Z5990,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u124 Z2271 124),(R (R Z6716 u16 16) u80 80),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3430,(R Z7611 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3738,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z694 u16 16) u46 46),Z4912,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u39 Z1770 39),Z6212,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2532 49),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z244,(R Z4008 u32 32),Z244,Z244⟩,⟨(R u20 Z1015 20),Z5121,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨(R u39 Z1983 39),Z6368,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 Z2871 120),(R (R Z7301 u16 16) u80 80),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z369,Z4315,Z369,Z369⟩,⟨Z1323,Z5512,Z1323,Z1323⟩,⟨Z2185,Z6546,Z2185,Z2185⟩,⟨(R u124 Z3099 124),(R (R Z7474 u16 16) u80 80),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z512,Z4602,Z512,Z512⟩,⟨(R u93 Z1493 93),Z6030,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2317 109),Z6757,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3495,(R Z7660 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3793,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z774 u80 80),Z4959,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1826,Z6258,Z1826,Z1826⟩,⟨(R u49 Z2587 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z281,(R Z4078 u32 32),Z281,Z281⟩,⟨Z1118,Z5209,Z1118,Z1118⟩,⟨(R u39 Z2037 39),Z6416,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u49 Z2907 49),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4348,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1354,(R Z5611 u100 100),Z1354,Z1354⟩,⟨(R Z2212 u47 47),Z6586,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R Z7500 u64 64),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨Z547,Z4745,Z547,Z547⟩,⟨(R u93 Z1529 93),Z6078,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2364 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3570,Z7699,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z930 u84 84),(R Z5012 u100 100),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z6306 u16 16) u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u124 (R u120 Z2665 120) 124),Z7145,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z297,Z4136,Z297,Z297⟩,⟨Z1167,Z5240,Z1167,Z1167⟩,⟨Z2107,(R Z6458 u88 88),Z2107,Z2107⟩,⟨Z2992,(R (R (R Z7432 u16 16) u80 80) u88 88),Z2992,Z2992⟩⟩,⟨⟨Z465,(R Z4432 u100 100),Z465,Z465⟩,⟨(R u91 Z1410 91),(R Z5768 u100 100),(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨Z2239,Z6632,Z2239,Z2239⟩,⟨Z3335,(R Z7567 u88 88),Z3335,Z3335⟩⟩,⟨⟨Z575,Z4799,Z575,Z575⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6122 u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2473,(R Z6820 u88 88),Z2473,Z2473⟩,⟨Z3651,Z7776,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3710,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z615,(R Z4854 u32 32),Z615,Z615⟩,⟨Z1734,Z6182,Z1734,Z1734⟩,⟨(R u113 Z2513 113),Z6857,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3975,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u20 Z999 20),Z5095,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1962,(R (R Z6342 u16 16) u80 80),Z1962,Z1962⟩,⟨(R Z2785 u126 126),Z7248,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z347,(R Z4210 u32 32),Z347,Z347⟩,⟨(R Z1278 u27 27),(R Z5455 u32 32),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2164,Z6510,Z2164,Z2164⟩,⟨(R u124 Z3087 124),(R (R Z7459 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z500,(R Z4534 u32 32),Z500,Z500⟩,⟨(R u29 Z1475 29),Z5998,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u124 Z2278 124),Z6725,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3451,(R Z7629 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3758,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z719 u80 80),Z4922,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z1812 u100 100) u103 103),Z6224,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2552 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z256,Z4016,Z256,Z256⟩,⟨(R u93 Z1077 93),(R Z5141 u32 32),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u39 Z1993 39),Z6384,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u120 Z2878 120),Z7346,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z376,(R Z4325 u32 32),Z376,Z376⟩,⟨Z1333,(R Z5533 u32 32),Z1333,Z1333⟩,⟨Z2189,Z6554,Z2189,Z2189⟩,⟨(R u124 Z3103 124),(R (R Z7481 u16 16) u80 80),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z519,Z4655,Z519,Z519⟩,⟨(R u93 Z1497 93),(R (R Z6044 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2321 109),Z6771,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3531,(R Z7668 u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3811,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4969 u100 100),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1830,Z6272,Z1830,Z1830⟩,⟨(R u113 Z2603 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z285,(R Z4084 u100 100),Z285,Z285⟩,⟨Z1139,Z5215,Z1139,Z1139⟩,⟨Z2045,Z6426,Z2045,Z2045⟩,⟨Z2946,(R (R Z7416 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z414 1),(R Z4377 u32 32),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1358,(R (R Z5708 u32 32) u100 100),Z1358,Z1358⟩,⟨Z2222,(R Z6600 u64 64),Z2222,Z2222⟩,⟨(R u120 Z3310 120),(R Z7509 u88 88),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4758 u100 100),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1552 u126 126),Z6086,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2421 109),Z6795,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3613,Z7734,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3866,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z934,Z5023,Z934,Z934⟩,⟨(R Z1920 u103 103),(R (R Z6313 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2713 113),Z7180,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z302,(R Z4147 u32 32),Z302,Z302⟩,⟨Z1187,(R Z5261 u32 32),Z1187,Z1187⟩,⟨(R u109 Z2121 109),(R Z6468 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u63 Z3016 63),(R (R Z7437 u16 16) u80 80),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z472,Z4452,Z472,Z472⟩,⟨(R u20 Z1427 20),Z5960,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2243,(R Z6652 u64 64),Z2243,Z2243⟩,⟨Z3352,(R Z7575 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z585,Z4804,Z585,Z585⟩,⟨(R (R Z1657 u80 80) u88 88),Z6130,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R Z2483 u80 80),(R (R Z6828 u64 64) u88 88),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3671,(R Z7802 u64 64),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3718,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4870,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1755,Z6192,Z1755,Z1755⟩,⟨(R u113 Z2521 113),(R Z6873 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3984,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u20 Z1003 20),(R Z5105 u100 100),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1969,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1969,Z1969⟩,⟨(R u63 (R u39 Z2804 39) 63),Z7265,(R u63 (R u39 Z2804 39) 63),(R u63 (R u39 Z2804 39) 63)⟩⟩,⟨⟨(R Z351 u103 103),(R Z4216 u100 100),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 (R u91 Z1292 91) 93),(R Z5464 u100 100),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2175,Z6524,Z2175,Z2175⟩,⟨(R u124 Z3091 124),(R (R Z7463 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z504,(R Z4556 u100 100),Z504,Z504⟩,⟨(R u93 Z1485 93),Z6010,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u124 Z2287 124),Z6741,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3456,(R (R Z7642 u64 64) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3762,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z724,(R Z4927 u100 100),Z724,Z724⟩,⟨(R Z1817 u103 103),Z6242,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2556 113),(R Z6975 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z263,Z4032,Z263,Z263⟩,⟨Z1095,(R Z5150 u100 100),Z1095,Z1095⟩,⟨(R (R u39 Z2001 39) u47 47),(R Z6398 u64 64),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z380,(R Z4331 u100 100),Z380,Z380⟩,⟨Z1342,(R Z5542 u100 100),Z1342,Z1342⟩,⟨Z2198,Z6570,Z2198,Z2198⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R Z7486 u16 16) u80 80),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z536 u27 27),Z4734,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u29 Z1505 29),Z6052,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2325 109),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3540,(R (R Z7677 u64 64) u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3823,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4980 u32 32),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1834,Z6288,Z1834,Z1834⟩,⟨(R u113 Z2614 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z289,Z4100,Z289,Z289⟩,⟨(R Z1144 u88 88),(R Z5224 u32 32),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u120 Z2072 120),Z6434,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u62 Z2965 62),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4383 u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u91 Z1394 91),(R Z5718 u32 32),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2230,Z6608,Z2230,Z2230⟩,⟨Z3320,Z7524,Z3320,Z3320⟩⟩,⟨⟨(R u91 Z558 91),Z4770,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6102,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R (R (R Z2457 u16 16) u46 46) u47 47),Z6803,(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R (R Z2457 u16 16) u46 46) u47 47)⟩,⟨Z3635,Z7742,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3875,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z979 91),Z5059,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1936,(R (R Z6320 u16 16) u80 80),Z1936,Z1936⟩,⟨(R u62 Z2742 62),(R (R Z7191 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u39 Z309 39),Z4155,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R Z1195 u88 88),(R Z5270 u100 100),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2136,(R Z6476 u88 88),Z2136,Z2136⟩,⟨(R u124 Z3033 124),(R (R Z7444 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z478,(R Z4517 u32 32),Z478,Z478⟩,⟨(R u91 Z1445 91),Z5974,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨Z2249,Z6660,Z2249,Z2249⟩,⟨Z3375,Z7582,Z3375,Z3375⟩⟩,⟨⟨(R Z590 u16 16),(R Z4815 u32 32),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6140,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2487 u80 80),Z6833,(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3729,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4907,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1761 u100 100),Z6202,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2527 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3999,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u20 Z1007 20),(R Z5116 u32 32),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1974,Z6358,Z1974,Z1974⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7291 u64 64),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z356,Z4228,Z356,Z356⟩,⟨Z1316,Z5476,Z1316,Z1316⟩,⟨Z2180,Z6538,Z2180,Z2180⟩,⟨(R u124 Z3095 124),(R (R Z7469 u16 16) u80 80),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z508,(R Z4568 u100 100),Z508,Z508⟩,⟨(R u93 Z1489 93),Z6020,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2313 109),Z6753,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3463,(R (R Z7651 u64 64) u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3767,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z750 u47 47),Z4952,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1822,Z6250,Z1822,Z1822⟩,⟨(R u49 Z2577 49),Z7016,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z273,Z4062,Z273,Z273⟩,⟨Z1111,Z5159,Z1111,Z1111⟩,⟨(R u39 Z2031 39),Z6408,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u120 (R Z2892 u88 88) 120),(R (R Z7404 u16 16) u80 80),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4336,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1348,(R Z5602 u32 32),Z1348,Z1348⟩,⟨Z2205,Z6578,Z2205,Z2205⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),Z7490,(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨Z543,(R Z4740 u32 32),Z543,Z543⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6062,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2357 109),(R (R Z6785 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3559,Z7690,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3847,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z908,(R Z5003 u32 32),Z908,Z908⟩,⟨Z1838,(R (R Z6298 u16 16) u80 80),Z1838,Z1838⟩,⟨Z2626,(R Z7106 u64 64),Z2626,Z2626⟩⟩,⟨⟨Z293,Z4130,Z293,Z293⟩,⟨Z1148,Z5229,Z1148,Z1148⟩,⟨(R u45 Z2084 45),(R Z6450 u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2982,(R (R (R Z7426 u16 16) u80 80) u88 88),Z2982,Z2982⟩⟩,⟨⟨Z459,(R Z4426 u32 32),Z459,Z459⟩,⟨(R u91 Z1406 91),(R Z5733 u32 32),(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨Z2235,Z6622,Z2235,Z2235⟩,⟨Z3326,(R Z7538 u64 64),Z3326,Z3326⟩⟩,⟨⟨Z568,Z4775,Z568,Z568⟩,⟨(R u93 (R u91 Z1590 91) 93),(R (R Z6112 u16 16) u80 80),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨Z2466,Z6808,Z2466,Z2466⟩,⟨Z3642,(R Z7762 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3879,(R u20 Z149 20),(R u20 Z149 20)⟩,⟨(R u20 Z991 20),Z5064,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1945 u46 46),(R (R Z6326 u16 16) u80 80),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u62 Z2754 62),(R (R Z7196 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u39 Z320 39),Z4167,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R Z1199 u88 88),Z5422,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2150,(R (R Z6490 u64 64) u88 88),Z2150,Z2150⟩,⟨(R u91 Z3045 91),(R (R Z7449 u16 16) u80 80),(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩,⟨⟨Z489,(R Z4525 u32 32),Z489,Z489⟩,⟨(R u124 Z1452 124),(R Z5982 u88 88),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2257,Z6674,Z2257,Z2257⟩,⟨Z3399,(R Z7596 u64 64),Z3399,Z3399⟩⟩,⟨⟨Z600,(R Z4827 u32 32),Z600,Z600⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6152,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2505 49),Z6841,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3706,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z612 u80 80),(R Z4850 u32 32),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1729,(R (R Z6174 u16 16) u80 80),Z1729,Z1729⟩,⟨(R u113 Z2510 113),Z6850,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z163,Z3884,Z163,Z163⟩,⟨(R u20 Z996 20),(R Z5091 u32 32),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1954,(R (R Z6336 u16 16) u80 80),Z1954,Z1954⟩,⟨(R u120 Z2772 120),(R Z7214 u64 64),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z334,Z4200,Z334,Z334⟩,⟨(R u20 Z1213 20),Z5436,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R Z2158 u46 46),Z6502,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u124 Z3084 124),(R (R Z7454 u16 16) u80 80),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z497,(R Z4530 u32 32),Z497,Z497⟩,⟨(R u29 Z1471 29),Z5992,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2272,Z6721,Z2272,Z2272⟩,⟨Z3433,Z7612,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z695 u16 16) u46 46),Z4914,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u39 Z1782 39),Z6218,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2549 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z247,(R Z4011 u100 100),Z247,Z247⟩,⟨(R u29 Z1044 29),Z5122,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u39 Z1984 39),Z6374,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u120 Z2872 120),(R (R Z7305 u16 16) u80 80),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z372,Z4316,Z372,Z372⟩,⟨Z1327,Z5514,Z1327,Z1327⟩,⟨Z2186,Z6548,Z2186,Z2186⟩,⟨(R u124 Z3100 124),(R (R Z7475 u16 16) u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z513,Z4603,Z513,Z513⟩,⟨(R u93 Z1494 93),Z6032,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2318 109),Z6758,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3506,(R Z7662 u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3794,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z776,Z4960,Z776,Z776⟩,⟨Z1827,Z6262,Z1827,Z1827⟩,⟨(R u49 Z2589 49),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z282,(R Z4079 u32 32),Z282,Z282⟩,⟨Z1119,(R Z5211 u32 32),Z1119,Z1119⟩,⟨(R u39 Z2039 39),Z6418,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u113 Z2927 113),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4350,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1355,Z5618,Z1355,Z1355⟩,⟨Z2217,Z6588,Z2217,Z2217⟩,⟨(R u124 (R u120 Z3307 120) 124),(R Z7501 u88 88),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨(R u91 Z548 91),Z4754,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u93 Z1531 93),Z6080,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2381 u126 126),(R (R (R Z6792 u16 16) u64 64) u80 80),(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3589,Z7705,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3855,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z931 u84 84),(R Z5014 u100 100),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u109 Z1905 109),(R (R Z6309 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2682 49),(R Z7157 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z298,Z4140,Z298,Z298⟩,⟨Z1169,Z5242,Z1169,Z1169⟩,⟨(R u109 Z2110 109),(R Z6460 u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2997 u126 126),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z466,Z4435,Z466,Z466⟩,⟨(R u91 Z1411 91),Z5954,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨Z2240,Z6638,Z2240,Z2240⟩,⟨Z3337,(R Z7568 u88 88),Z3337,Z3337⟩⟩,⟨⟨Z579,Z4800,Z579,Z579⟩,⟨(R Z1654 u88 88),(R Z6124 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2475,(R Z6822 u88 88),Z2475,Z2475⟩,⟨Z3652,(R Z7781 u64 64),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3712,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z616 u80 80),(R Z4859 u100 100),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1735,Z6184,Z1735,Z1735⟩,⟨(R u113 Z2515 113),(R Z6862 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z189 u100 100),Z3979,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u20 Z1000 20),Z5097,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1963,(R (R Z6344 u16 16) u80 80),Z1963,Z1963⟩,⟨Z2787,Z7249,Z2787,Z2787⟩⟩,⟨⟨(R Z348 u103 103),(R Z4211 u32 32),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 (R u91 Z1281 91) 93),(R Z5457 u32 32),(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2166,Z6512,Z2166,Z2166⟩,⟨(R u124 Z3088 124),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z501,(R Z4535 u32 32),Z501,Z501⟩,⟨(R u29 Z1477 29),Z6004,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u124 Z2280 124),(R Z6730 u64 64),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3452,(R Z7633 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3759,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z720 u80 80),Z4923,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z6234 u16 16) u80 80),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2553 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z259,Z4023,Z259,Z259⟩,⟨(R u93 Z1082 93),(R Z5142 u32 32),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u39 Z1996 39),Z6386,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u120 Z2880 120),Z7370,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4326 u32 32),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1335,(R Z5535 u32 32),Z1335,Z1335⟩,⟨Z2191,Z6556,Z2191,Z2191⟩,⟨(R u124 Z3104 124),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z521,Z4656,Z521,Z521⟩,⟨(R u93 Z1498 93),Z6046,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2322 109),Z6772,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3533,(R Z7669 u88 88),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3814,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4970,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1831,Z6278,Z1831,Z1831⟩,⟨(R u113 Z2604 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z286,Z4087,Z286,Z286⟩,⟨Z1140,Z5216,Z1140,Z1140⟩,⟨Z2048,Z6428,Z2048,Z2048⟩,⟨(R u62 Z2952 62),(R (R Z7417 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4378 u32 32),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1359,(R (R Z5710 u32 32) u100 100),Z1359,Z1359⟩,⟨Z2223,Z6602,Z2223,Z2223⟩,⟨Z3317,(R (R Z7511 u64 64) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u91 Z555 91),Z4761,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1553,Z6088,Z1553,Z1553⟩,⟨(R (R Z2433 u103 103) u127 127),Z6797,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3620,Z7735,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z936,Z5036,Z936,Z936⟩,⟨Z1924,(R (R Z6314 u16 16) u80 80),Z1924,Z1924⟩,⟨(R u113 Z2719 113),Z7181,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u39 Z304 39),(R Z4148 u32 32),(R u39 Z304 39),(R u39 Z304 39)⟩,⟨Z1190,(R Z5262 u32 32),Z1190,Z1190⟩,⟨(R u109 Z2122 109),(R Z6470 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z3023 u27 27) u60 60),(R (R Z7438 u16 16) u80 80),(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩,⟨⟨Z473,(R (R Z4514 u32 32) u100 100),Z473,Z473⟩,⟨(R u91 Z1440 91),Z5964,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨Z2244,Z6654,Z2244,Z2244⟩,⟨Z3353,(R (R Z7577 u64 64) u88 88),Z3353,Z3353⟩⟩,⟨⟨(R Z586 u16 16),Z4806,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6132,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R Z2484 u80 80),Z6829,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3672,(R Z7807 u64 64),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3719,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4889,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1756,Z6196,Z1756,Z1756⟩,⟨(R u49 Z2523 49),(R Z6877 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3991,(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨(R u20 Z1004 20),Z5106,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1971,Z6350,Z1971,Z1971⟩,⟨(R u63 (R u39 Z2807 39) 63),Z7266,(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨(R Z352 u103 103),Z4219,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 (R u91 Z1293 91) 93),(R Z5467 u100 100),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2176,Z6528,Z2176,Z2176⟩,⟨(R u124 Z3092 124),(R (R Z7466 u16 16) u80 80),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z505,(R Z4563 u100 100),Z505,Z505⟩,⟨(R u93 Z1486 93),Z6012,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2290 u100 100),Z6742,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3458,(R Z7643 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z746 u16 16) u47 47),Z4928,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1819,Z6244,Z1819,Z1819⟩,⟨(R u113 Z2557 113),(R Z7000 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z265,Z4051,Z265,Z265⟩,⟨Z1105,(R Z5151 u100 100),Z1105,Z1105⟩,⟨(R (R u39 Z2002 39) u47 47),(R Z6402 u88 88),(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R Z7400 u16 16) u80 80),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z383,(R Z4332 u100 100),Z383,Z383⟩,⟨Z1344,(R (R Z5598 u32 32) u100 100),Z1344,Z1344⟩,⟨Z2199,Z6572,Z2199,Z2199⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R (R Z7487 u16 16) u64 64) u80 80),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z539,Z4736,Z539,Z539⟩,⟨(R u29 Z1506 29),(R Z6054 u88 88),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2326 109),(R (R Z6782 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3542,(R (R Z7684 u64 64) u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3830,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4985,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1835,(R (R Z6293 u16 16) u80 80),Z1835,Z1835⟩,⟨(R u113 Z2615 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z290,Z4104,Z290,Z290⟩,⟨(R Z1145 u88 88),(R Z5225 u100 100),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u120 Z2076 120),Z6436,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R Z2970 u60 60),(R (R (R Z7423 u16 16) u80 80) u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u65 Z441 65),Z4395,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1395 91),(R Z5719 u32 32),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2231,Z6610,Z2231,Z2231⟩,⟨Z3323,Z7525,Z3323,Z3323⟩⟩,⟨⟨Z560,Z4771,Z560,Z560⟩,⟨(R u93 (R u91 Z1580 91) 93),Z6106,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R Z6805 u64 64),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3637,(R Z7747 u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3876,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z980 91),Z5060,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1937,(R (R Z6321 u16 16) u80 80),Z1937,Z1937⟩,⟨(R u62 Z2743 62),(R (R Z7192 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u39 Z310 39),Z4156,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R Z1196 u88 88),Z5279,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2139,(R Z6478 u88 88),Z2139,Z2139⟩,⟨(R u124 (R u91 Z3034 91) 124),(R (R Z7445 u16 16) u80 80),(R u124 (R u91 Z3034 91) 124),(R u124 (R u91 Z3034 91) 124)⟩⟩,⟨⟨Z483,(R Z4518 u32 32),Z483,Z483⟩,⟨(R u124 (R u91 Z1446 91) 124),Z5976,(R u124 (R u91 Z1446 91) 124),(R u124 (R u91 Z1446 91) 124)⟩,⟨Z2251,Z6664,Z2251,Z2251⟩,⟨Z3378,(R Z7587 u64 64),Z3378,Z3378⟩⟩,⟨⟨(R Z591 u16 16),(R Z4816 u100 100),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6144,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2490 49),(R Z6838 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3733,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z671,Z4908,Z671,Z671⟩,⟨(R Z1762 u100 100),Z6206,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2528 49),(R (R Z6902 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4005 u32 32),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u20 Z1008 20),(R Z5117 u100 100),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1975,Z6360,Z1975,Z1975⟩,⟨(R u120 Z2867 120),(R (R Z7296 u16 16) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z359,Z4231,Z359,Z359⟩,⟨Z1317,Z5488,Z1317,Z1317⟩,⟨Z2182,Z6540,Z2182,Z2182⟩,⟨(R u124 Z3096 124),(R (R Z7470 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z509,(R Z4572 u100 100),Z509,Z509⟩,⟨(R u93 Z1490 93),Z6024,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2314 109),Z6754,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3464,(R Z7652 u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3771,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z771 u80 80),(R Z4955 u32 32),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1823,Z6252,Z1823,Z1823⟩,⟨(R u49 Z2578 49),Z7017,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z275,Z4063,Z275,Z275⟩,⟨Z1114,Z5172,Z1114,Z1114⟩,⟨(R u39 Z2032 39),Z6410,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2893,(R (R Z7405 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R Z401 u80 80),Z4343,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1350,(R Z5603 u32 32),Z1350,Z1350⟩,⟨Z2209,Z6580,Z2209,Z2209⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),Z7494,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4741 u100 100),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6066,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2359 109),(R (R Z6786 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3564,Z7691,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3848,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z926,(R Z5005 u32 32),Z926,Z926⟩,⟨Z1839,(R (R Z6300 u16 16) u80 80),Z1839,Z1839⟩,⟨Z2628,(R Z7111 u88 88),Z2628,Z2628⟩⟩,⟨⟨Z294,Z4131,Z294,Z294⟩,⟨Z1154,(R Z5236 u32 32),Z1154,Z1154⟩,⟨(R u45 Z2089 45),(R Z6452 u88 88),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u124 Z2986 124),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z460,(R Z4427 u32 32),Z460,Z460⟩,⟨(R u91 Z1407 91),(R Z5738 u32 32),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨Z2236,(R Z6626 u64 64),Z2236,Z2236⟩,⟨Z3327,Z7546,Z3327,Z3327⟩⟩,⟨⟨Z569,Z4777,Z569,Z569⟩,⟨(R u93 (R u91 Z1591 91) 93),Z6114,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨Z2467,Z6812,Z2467,Z2467⟩,⟨Z3644,Z7769,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3880,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u20 Z992 20),Z5066,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1946 u46 46),(R (R Z6328 u16 16) u80 80),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2757 u56 56),(R (R Z7199 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z328,Z4171,Z328,Z328⟩,⟨Z1200,Z5426,Z1200,Z1200⟩,⟨Z2151,Z6494,Z2151,Z2151⟩,⟨(R u124 Z3079 124),(R (R Z7450 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z491,(R Z4526 u32 32),Z491,Z491⟩,⟨(R u124 Z1455 124),(R Z5984 u88 88),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2260,Z6676,Z2260,Z2260⟩,⟨Z3413,Z7597,Z3413,Z3413⟩⟩,⟨⟨Z601,Z4829,Z601,Z601⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6154,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2506 113),Z6842,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3707,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z613 u80 80),(R Z4852 u32 32),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1730,(R (R Z6176 u16 16) u80 80),Z1730,Z1730⟩,⟨(R u113 Z2511 113),(R Z6855 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z172,Z3885,Z172,Z172⟩,⟨(R u20 Z997 20),(R Z5092 u100 100),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1956,(R (R Z6337 u16 16) u80 80),Z1956,Z1956⟩,⟨(R u120 Z2773 120),(R (R Z7237 u64 64) u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z340,Z4203,Z340,Z340⟩,⟨(R (R Z1225 u32 32) u56 56),Z5438,(R (R Z1225 u32 32) u56 56),(R (R Z1225 u32 32) u56 56)⟩,⟨(R Z2159 u46 46),Z6504,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 Z3085 124),(R (R Z7455 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z498,(R Z4531 u32 32),Z498,Z498⟩,⟨(R u29 Z1473 29),Z5994,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u124 Z2274 124),Z6722,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3434,Z7614,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3741,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z714,Z4915,Z714,Z714⟩,⟨(R u39 Z1783 39),Z6220,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2550 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z251,(R Z4012 u100 100),Z251,Z251⟩,⟨(R u93 Z1070 93),(R (R Z5138 u32 32) u100 100),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u39 Z1987 39),Z6378,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u120 Z2874 120),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R Z374 u16 16),Z4318,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1328,Z5515,Z1328,Z1328⟩,⟨Z2187,Z6550,Z2187,Z2187⟩,⟨(R u124 Z3101 124),(R (R Z7477 u16 16) u80 80),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z516,Z4604,Z516,Z516⟩,⟨(R u93 Z1495 93),Z6034,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2319 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3512,(R (R Z7666 u64 64) u88 88),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3799,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4966,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1828,Z6268,Z1828,Z1828⟩,⟨(R u49 Z2591 49),(R (R Z7072 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z283,(R Z4080 u32 32),Z283,Z283⟩,⟨Z1121,(R Z5212 u100 100),Z1121,Z1121⟩,⟨Z2041,Z6420,Z2041,Z2041⟩,⟨(R u113 Z2933 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z406,Z4351,Z406,Z406⟩,⟨Z1356,Z5619,Z1356,Z1356⟩,⟨Z2219,Z6590,Z2219,Z2219⟩,⟨(R u124 (R u120 Z3308 120) 124),(R Z7505 u88 88),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨(R u91 Z550 91),Z4755,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u93 Z1532 93),Z6082,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2409 109),Z6793,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3591,Z7712,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3857,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z932 u84 84),(R Z5015 u100 100),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u109 Z1906 109),(R (R Z6310 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2693 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z299,(R Z4145 u32 32),Z299,Z299⟩,⟨Z1172,(R (R Z5258 u32 32) u100 100),Z1172,Z1172⟩,⟨(R u109 Z2115 109),(R Z6462 u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2999,(R (R Z7434 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z470,Z4447,Z470,Z470⟩,⟨(R u91 Z1412 91),Z5956,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨Z2241,Z6644,Z2241,Z2241⟩,⟨Z3339,(R Z7571 u88 88),Z3339,Z3339⟩⟩,⟨⟨Z580,(R Z4802 u32 32),Z580,Z580⟩,⟨(R Z1655 u80 80),Z6126,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2478,(R Z6823 u88 88),Z2478,Z2478⟩,⟨Z3653,(R Z7786 u64 64),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3715,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z617 u80 80),(R Z4861 u100 100),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1736,(R Z6188 u88 88),Z1736,Z1736⟩,⟨(R u113 Z2516 113),Z6863,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3980,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u20 Z1001 20),Z5102,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1965,(R (R (R Z6345 u16 16) u64 64) u80 80),Z1965,Z1965⟩,⟨(R u63 (R u39 Z2801 39) 63),Z7251,(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4212 u32 32),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1286 93),(R Z5458 u32 32),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2170,Z6518,Z2170,Z2170⟩,⟨(R u124 Z3089 124),(R (R Z7461 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z502,(R Z4536 u32 32),Z502,Z502⟩,⟨(R (R u29 Z1483 29) u61 61),Z6006,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2281,(R (R Z6733 u16 16) u80 80),Z2281,Z2281⟩,⟨Z3454,(R Z7636 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3760,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z721 u80 80),Z4924,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z6236 u16 16) u80 80),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2554 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z261,Z4027,Z261,Z261⟩,⟨(R u93 Z1083 93),(R Z5143 u32 32),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R u39 Z1998 39) u47 47),Z6392,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u120 Z2883 120),(R Z7382 u64 64),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4327 u32 32),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1336,(R Z5536 u32 32),Z1336,Z1336⟩,⟨Z2193,Z6560,Z2193,Z2193⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7484 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z525,Z4676,Z525,Z525⟩,⟨(R u93 Z1499 93),Z6048,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2323 109),(R (R Z6779 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3536,(R (R Z7672 u64 64) u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3816,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4972,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1832,Z6280,Z1832,Z1832⟩,⟨(R u113 Z2605 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z287,Z4095,Z287,Z287⟩,⟨(R Z1142 u88 88),Z5217,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u120 Z2070 120),Z6430,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u62 Z2953 62),(R (R Z7420 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4379 u32 32),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u91 Z1388 91),(R (R Z5711 u32 32) u100 100),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2224,Z6604,Z2224,Z2224⟩,⟨Z3318,Z7516,Z3318,Z3318⟩⟩,⟨⟨Z556,Z4762,Z556,Z556⟩,⟨(R u29 Z1567 29),Z6090,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2435,Z6799,Z2435,Z2435⟩,⟨Z3632,(R Z7740 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3873,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z946 20),Z5037,(R u20 Z946 20),(R u20 Z946 20)⟩,⟨Z1930,(R (R Z6316 u16 16) u80 80),Z1930,Z1930⟩,⟨Z2731,(R (R Z7188 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R u39 Z307 39),(R Z4151 u100 100),(R u39 Z307 39),(R u39 Z307 39)⟩,⟨Z1192,(R Z5263 u32 32),Z1192,Z1192⟩,⟨(R u109 Z2128 109),(R Z6472 u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3028 124),(R (R Z7442 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z475,(R (R Z4515 u32 32) u100 100),Z475,Z475⟩,⟨(R u91 Z1442 91),(R (R Z5970 u16 16) u80 80),(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨Z2246,Z6656,Z2246,Z2246⟩,⟨Z3359,Z7578,Z3359,Z3359⟩⟩,⟨⟨(R Z587 u16 16),Z4807,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1659,Z6136,Z1659,Z1659⟩,⟨(R Z2485 u80 80),Z6830,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3674,Z7818,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3721,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4904,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1759 u100 100),Z6198,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u49 Z2524 49),(R Z6880 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3992,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u20 Z1005 20),Z5108,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1972,(R Z6354 u88 88),Z1972,Z1972⟩,⟨(R u120 Z2817 120),(R Z7271 u64 64),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z353,Z4220,Z353,Z353⟩,⟨(R u93 Z1299 93),Z5474,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2177,Z6534,Z2177,Z2177⟩,⟨(R u124 Z3093 124),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z506,(R Z4564 u100 100),Z506,Z506⟩,⟨(R u93 Z1487 93),Z6014,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2306 45),Z6748,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3460,(R Z7645 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3764,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z747 u16 16) u47 47),Z4930,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1820,(R Z6246 u88 88),Z1820,Z1820⟩,⟨(R u113 Z2558 113),Z7009,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z267,Z4052,Z267,Z267⟩,⟨Z1107,(R Z5152 u100 100),Z1107,Z1107⟩,⟨(R (R u39 Z2003 39) u47 47),(R Z6404 u88 88),(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R u120 (R Z2890 u88 88) 120),(R (R Z7402 u16 16) u80 80),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z386,Z4333,Z386,Z386⟩,⟨Z1345,(R Z5599 u32 32),Z1345,Z1345⟩,⟨Z2203,Z6574,Z2203,Z2203⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R (R Z7488 u16 16) u64 64) u80 80),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u91 Z541 91),Z4737,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z6056 u88 88),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2328 109),(R (R Z6783 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3547,(R (R Z7687 u64 64) u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3842,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z883,Z4986,Z883,Z883⟩,⟨Z1836,(R (R Z6294 u16 16) u80 80),Z1836,Z1836⟩,⟨(R u113 Z2616 113),Z7088,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z291,Z4123,Z291,Z291⟩,⟨Z1146,Z5226,Z1146,Z1146⟩,⟨(R (R Z2078 u100 100) u103 103),Z6438,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u124 Z2975 124),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4399,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1400 91),(R Z5720 u32 32),(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨Z2232,Z6614,Z2232,Z2232⟩,⟨Z3324,(R Z7530 u64 64),Z3324,Z3324⟩⟩,⟨⟨Z565,(R Z4773 u32 32),Z565,Z565⟩,⟨(R u93 Z1581 93),Z6108,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R Z6806 u88 88),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3639,Z7748,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z139,Z3877,Z139,Z139⟩,⟨(R Z985 u84 84),(R Z5062 u32 32),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1940,(R (R Z6322 u16 16) u80 80),Z1940,Z1940⟩,⟨(R u62 Z2751 62),(R (R Z7193 u16 16) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u39 Z315 39),Z4163,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R Z1197 u88 88),Z5293,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2144,(R Z6480 u88 88),Z2144,Z2144⟩,⟨(R u124 (R u91 Z3035 91) 124),(R (R Z7446 u16 16) u80 80),(R u124 (R u91 Z3035 91) 124),(R u124 (R u91 Z3035 91) 124)⟩⟩,⟨⟨Z486,(R Z4519 u32 32),Z486,Z486⟩,⟨(R u124 (R u91 Z1449 91) 124),Z5978,(R u124 (R u91 Z1449 91) 124),(R u124 (R u91 Z1449 91) 124)⟩,⟨Z2253,Z6668,Z2253,Z2253⟩,⟨Z3393,Z7590,Z3393,Z3393⟩⟩,⟨⟨Z593,Z4819,Z593,Z593⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6146,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2496 49),Z6839,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3735,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z692 u16 16),(R Z4910 u32 32),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1763,Z6208,Z1763,Z1763⟩,⟨(R u49 Z2530 49),(R (R Z6917 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4006 u32 32),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u20 Z1009 20),Z5118,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1976,Z6362,Z1976,Z1976⟩,⟨(R u120 Z2868 120),(R (R Z7298 u16 16) u80 80),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z363,Z4235,Z363,Z363⟩,⟨Z1321,(R Z5510 u32 32),Z1321,Z1321⟩,⟨Z2183,Z6542,Z2183,Z2183⟩,⟨(R u124 Z3097 124),(R (R Z7472 u16 16) u80 80),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z510,Z4595,Z510,Z510⟩,⟨(R u93 Z1491 93),(R Z6026 u64 64),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2315 109),Z6755,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3465,(R Z7653 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3773,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z772 u80 80),(R Z4956 u100 100),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1824,Z6256,Z1824,Z1824⟩,⟨(R u49 Z2579 49),(R Z7021 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z276,Z4071,Z276,Z276⟩,⟨Z1116,Z5173,Z1116,Z1116⟩,⟨(R u39 Z2034 39),Z6412,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u49 Z2895 49),(R (R Z7406 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z402 u88 88),Z4344,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1351,(R Z5608 u100 100),Z1351,Z1351⟩,⟨(R Z2210 u47 47),Z6582,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z7495,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z545,Z4742,Z545,Z545⟩,⟨(R u93 Z1527 93),Z6070,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2360 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3566,Z7697,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3850,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z927,(R Z5006 u32 32),Z927,Z927⟩,⟨Z1840,(R (R (R Z6302 u16 16) u80 80) u88 88),Z1840,Z1840⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z7117 u64 64) u88 88),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z295,Z4132,Z295,Z295⟩,⟨Z1155,(R Z5237 u100 100),Z1155,Z1155⟩,⟨(R u45 Z2095 45),(R Z6454 u88 88),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u124 Z2987 124),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z462,(R Z4428 u32 32),Z462,Z462⟩,⟨(R u91 Z1408 91),(R Z5754 u100 100),(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨Z2237,(R Z6628 u64 64),Z2237,Z2237⟩,⟨Z3331,Z7548,Z3331,Z3331⟩⟩,⟨⟨Z573,Z4778,Z573,Z573⟩,⟨(R u93 Z1593 93),Z6118,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2469,(R Z6817 u64 64),Z2469,Z2469⟩,⟨Z3647,Z7770,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z159,Z3881,Z159,Z159⟩,⟨(R u20 Z993 20),Z5067,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1948 u46 46),(R (R Z6330 u16 16) u80 80),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u120 Z2763 120),(R (R Z7200 u16 16) u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z329,Z4194,Z329,Z329⟩,⟨(R u20 Z1202 20),(R Z5432 u32 32),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2152,Z6496,Z2152,Z2152⟩,⟨(R u124 Z3080 124),(R (R Z7451 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z492,(R Z4527 u32 32),Z492,Z492⟩,⟨(R u124 Z1458 124),Z5986,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R Z2266 u60 60),Z6690,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3417,(R Z7604 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z605,Z4831,Z605,Z605⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6156,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2507 113),(R Z6847 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3708,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z614 u80 80),(R Z4853 u32 32),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1733,Z6180,Z1733,Z1733⟩,⟨(R u113 Z2512 113),Z6856,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z178,(R Z3934 u100 100),Z178,Z178⟩,⟨(R u20 Z998 20),Z5093,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1961,(R (R Z6340 u16 16) u80 80),Z1961,Z1961⟩,⟨(R u120 Z2776 120),Z7241,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z343,(R Z4209 u32 32),Z343,Z343⟩,⟨Z1254,(R (R Z5454 u32 32) u100 100),Z1254,Z1254⟩,⟨(R Z2161 u46 46),Z6508,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 Z3086 124),(R (R Z7456 u16 16) u80 80),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z499,(R Z4532 u32 32),Z499,Z499⟩,⟨(R u29 Z1474 29),Z5996,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2275,Z6724,Z2275,Z2275⟩,⟨Z3437,(R Z7617 u64 64),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z35,Z3756,Z35,Z35⟩,⟨(R Z718 u80 80),Z4916,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1789,Z6222,Z1789,Z1789⟩,⟨(R u113 Z2551 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z255,Z4015,Z255,Z255⟩,⟨(R u93 Z1076 93),(R Z5139 u32 32),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z1989 39),Z6382,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u120 Z2877 120),(R Z7335 u88 88),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R Z375 u16 16),Z4319,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1332,(R (R Z5532 u32 32) u100 100),Z1332,Z1332⟩,⟨Z2188,Z6552,Z2188,Z2188⟩,⟨(R u124 Z3102 124),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z517,Z4651,Z517,Z517⟩,⟨(R u93 Z1496 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2320 109),Z6768,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3528,(R Z7667 u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3810,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4968 u32 32),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1829,Z6270,Z1829,Z1829⟩,⟨(R u113 Z2602 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z284,(R Z4083 u100 100),Z284,Z284⟩,⟨Z1138,Z5213,Z1138,Z1138⟩,⟨Z2043,Z6424,Z2043,Z2043⟩,⟨Z2942,(R (R Z7415 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u1 Z408 1),Z4352,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1357,Z5633,Z1357,Z1357⟩,⟨Z2220,Z6592,Z2220,Z2220⟩,⟨(R u124 Z3309 124),(R Z7506 u88 88),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z551,(R Z4757 u32 32),Z551,Z551⟩,⟨(R u93 Z1534 93),Z6084,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2412 109),(R Z6794 u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3596,Z7733,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z933 u84 84),Z5022,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u109 Z1917 109),(R (R Z6312 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2708 113),Z7177,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z300,(R Z4146 u32 32),Z300,Z300⟩,⟨Z1173,(R Z5259 u32 32),Z1173,Z1173⟩,⟨(R u109 Z2116 109),(R Z6464 u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u63 Z3011 63),(R (R Z7435 u16 16) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z471,Z4451,Z471,Z471⟩,⟨Z1413,Z5958,Z1413,Z1413⟩,⟨Z2242,(R Z6650 u64 64),Z2242,Z2242⟩,⟨Z3351,(R Z7572 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z581,(R Z4803 u100 100),Z581,Z581⟩,⟨(R (R Z1656 u80 80) u88 88),Z6128,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2482,(R Z6826 u88 88),Z2482,Z2482⟩,⟨Z3656,Z7797,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z4862 u100 100),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1737,Z6190,Z1737,Z1737⟩,⟨(R u113 Z2518 113),(R Z6868 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3983,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u20 Z1002 20),(R Z5104 u32 32),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1967,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1967,Z1967⟩,⟨(R u63 Z2802 63),Z7257,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4215 u100 100),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u93 Z1287 93),(R Z5459 u32 32),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2171,Z6520,Z2171,Z2171⟩,⟨(R u124 Z3090 124),(R (R Z7462 u16 16) u80 80),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z503,(R Z4553 u100 100),Z503,Z503⟩,⟨(R u93 Z1484 93),Z6008,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u124 Z2284 124),Z6738,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3455,(R Z7637 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3761,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z722,(R Z4926 u32 32),Z722,Z722⟩,⟨(R Z1815 u100 100),Z6238,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2555 113),(R Z6974 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z262,Z4031,Z262,Z262⟩,⟨Z1091,(R Z5148 u100 100),Z1091,Z1091⟩,⟨(R (R u39 Z1999 39) u47 47),Z6394,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u120 Z2887 120),(R (R Z7398 u16 16) u80 80),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4328 u32 32),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1341,(R Z5537 u32 32),Z1341,Z1341⟩,⟨Z2197,Z6564,Z2197,Z2197⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z530,Z4733,Z530,Z530⟩,⟨Z1500,Z6050,Z1500,Z1500⟩,⟨(R u109 Z2324 109),(R (R Z6780 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3538,(R Z7675 u88 88),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z88,Z3817,Z88,Z88⟩,⟨(R u113 (R u65 Z872 65) 113),Z4973,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1833,Z6284,Z1833,Z1833⟩,⟨(R u113 Z2613 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z288,Z4099,Z288,Z288⟩,⟨(R Z1143 u88 88),Z5222,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2071,Z6432,Z2071,Z2071⟩,⟨(R u62 Z2964 62),(R (R Z7421 u16 16) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4380 u32 32),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1391 91),(R (R Z5712 u32 32) u100 100),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2229,Z6606,Z2229,Z2229⟩,⟨Z3319,(R Z7521 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u91 Z557 91),Z4769,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z6098 u64 64),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R (R (R Z2456 u46 46) u47 47) u64 64),Z6800,(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R (R Z2456 u46 46) u47 47) u64 64)⟩,⟨Z3633,Z7741,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3874,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z962 u27 27),Z5058,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z1934,(R (R Z6318 u16 16) u80 80),Z1934,Z1934⟩,⟨Z2734,(R (R (R Z7190 u16 16) u80 80) u88 88),Z2734,Z2734⟩⟩,⟨⟨Z308,(R Z4152 u100 100),Z308,Z308⟩,⟨Z1193,(R Z5268 u100 100),Z1193,Z1193⟩,⟨Z2133,(R Z6474 u88 88),Z2133,Z2133⟩,⟨(R u124 (R u91 Z3029 91) 124),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u124 (R u91 Z3029 91) 124),(R u124 (R u91 Z3029 91) 124)⟩⟩,⟨⟨Z476,(R (R Z4516 u32 32) u100 100),Z476,Z476⟩,⟨(R u124 (R u91 Z1443 91) 124),(R (R Z5972 u16 16) u80 80),(R u124 (R u91 Z1443 91) 124),(R u124 (R u91 Z1443 91) 124)⟩,⟨Z2247,Z6658,Z2247,Z2247⟩,⟨Z3373,Z7580,Z3373,Z3373⟩⟩,⟨⟨(R Z588 u16 16),Z4813,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6138,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2486 u80 80),Z6832,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3675,(R Z7822 u64 64),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3726,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4906,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1760 u100 100),Z6200,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u49 Z2525 49),(R Z6882 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3993,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u20 Z1006 20),Z5109,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1973,(R Z6356 u88 88),Z1973,Z1973⟩,⟨(R u120 Z2820 120),(R Z7277 u64 64),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z354,Z4227,Z354,Z354⟩,⟨Z1307,Z5475,Z1307,Z1307⟩,⟨Z2179,Z6536,Z2179,Z2179⟩,⟨(R u124 Z3094 124),(R (R Z7468 u16 16) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z507,(R Z4567 u100 100),Z507,Z507⟩,⟨(R u93 Z1488 93),Z6016,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),(R (R Z6749 u16 16) u80 80),(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61)⟩,⟨Z3462,(R Z7646 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3765,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z748 u16 16) u47 47),Z4931,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1821,(R Z6248 u88 88),Z1821,Z1821⟩,⟨(R u49 Z2576 49),Z7011,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z270,Z4055,Z270,Z270⟩,⟨Z1108,Z5158,Z1108,Z1108⟩,⟨Z2030,Z6406,Z2030,Z2030⟩,⟨(R u120 (R Z2891 u88 88) 120),(R (R Z7403 u16 16) u80 80),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨Z392,Z4334,Z392,Z392⟩,⟨Z1347,(R Z5601 u32 32),Z1347,Z1347⟩,⟨Z2204,Z6576,Z2204,Z2204⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R Z7489 u88 88),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z542,Z4738,Z542,Z542⟩,⟨(R u29 Z1508 29),Z6058,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2356 109),(R (R Z6784 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3551,Z7688,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3843,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z894 20),(R (R Z5002 u32 32) u100 100),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1837,(R (R Z6296 u16 16) u80 80),Z1837,Z1837⟩,⟨(R u113 Z2617 113),Z7100,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z292,Z4124,Z292,Z292⟩,⟨(R Z1147 u88 88),Z5228,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2083,Z6440,Z2083,Z2083⟩,⟨(R u124 Z2976 124),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z455,(R Z4425 u32 32),Z455,Z455⟩,⟨(R u91 Z1403 91),(R Z5732 u32 32),(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨Z2233,Z6616,Z2233,Z2233⟩,⟨Z3325,Z7532,Z3325,Z3325⟩⟩,⟨⟨Z567,(R Z4774 u100 100),Z567,Z567⟩,⟨(R u93 Z1582 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6807,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3641,(R Z7753 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z141,Z3878,Z141,Z141⟩,⟨(R u20 Z990 20),(R Z5063 u100 100),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1943,(R (R Z6324 u16 16) u80 80),Z1943,Z1943⟩,⟨(R u62 Z2752 62),(R (R Z7195 u16 16) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R u39 Z318 39),Z4164,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R Z1198 u88 88),(R Z5420 u32 32),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2146,(R Z6484 u88 88),Z2146,Z2146⟩,⟨(R u91 Z3041 91),(R (R Z7447 u16 16) u80 80),(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨Z488,(R Z4520 u32 32),Z488,Z488⟩,⟨Z1451,Z5980,Z1451,Z1451⟩,⟨Z2255,(R Z6672 u64 64),Z2255,Z2255⟩,⟨Z3395,Z7591,Z3395,Z3395⟩⟩,⟨⟨Z599,Z4820,Z599,Z599⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6148,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2499 49),Z6840,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3737,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z693 u16 16) u46 46),(R Z4911 u100 100),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨Z1765,Z6210,Z1765,Z1765⟩,⟨(R u49 Z2531 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4007 u32 32),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u20 Z1010 20),Z5120,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨(R u39 Z1978 39),Z6366,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u120 Z2869 120),(R (R Z7300 u16 16) u80 80),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z365,Z4314,Z365,Z365⟩,⟨Z1322,(R Z5511 u100 100),Z1322,Z1322⟩,⟨Z2184,Z6544,Z2184,Z2184⟩,⟨(R u124 Z3098 124),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z511,Z4599,Z511,Z511⟩,⟨(R u93 Z1492 93),(R Z6028 u64 64),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2316 109),Z6756,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3467,(R (R Z7659 u64 64) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3774,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z773 u80 80),Z4957,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1825,Z6257,Z1825,Z1825⟩,⟨(R u49 Z2586 49),(R Z7030 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z277,(R Z4077 u32 32),Z277,Z277⟩,⟨Z1117,Z5208,Z1117,Z1117⟩,⟨(R u39 Z2035 39),Z6414,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u49 Z2901 49),(R (R Z7409 u16 16) u80 80),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4347,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1353,(R Z5610 u100 100),Z1353,Z1353⟩,⟨(R Z2211 u47 47),Z6584,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),Z7498,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u91 Z546 91),Z4744,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u93 Z1528 93),Z6074,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2362 109),(R (R Z6790 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3569,Z7698,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3852,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z929,(R Z5007 u32 32),Z929,Z929⟩,⟨Z1871,(R (R (R Z6304 u16 16) u80 80) u88 88),Z1871,Z1871⟩,⟨(R u124 (R u120 Z2659 120) 124),Z7130,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z296,Z4135,Z296,Z296⟩,⟨Z1158,Z5238,Z1158,Z1158⟩,⟨(R u45 Z2096 45),(R Z6456 u88 88),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u124 Z2988 124),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z463,(R Z4431 u100 100),Z463,Z463⟩,⟨(R u91 Z1409 91),(R Z5755 u100 100),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨Z2238,Z6630,Z2238,Z2238⟩,⟨Z3333,(R Z7551 u64 64),Z3333,Z3333⟩⟩,⟨⟨Z574,Z4779,Z574,Z574⟩,⟨Z1645,Z6120,Z1645,Z1645⟩,⟨Z2472,(R Z6819 u88 88),Z2472,Z2472⟩,⟨Z3649,(R Z7775 u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3882,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u20 Z994 20),Z5068,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R Z1949 u46 46),(R (R Z6332 u16 16) u80 80),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u120 Z2764 120),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z331,Z4195,Z331,Z331⟩,⟨Z1204,(R Z5433 u100 100),Z1204,Z1204⟩,⟨Z2156,Z6498,Z2156,Z2156⟩,⟨(R u124 Z3081 124),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z495,(R Z4528 u32 32),Z495,Z495⟩,⟨(R u29 Z1468 29),Z5988,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2269,Z6714,Z2269,Z2269⟩,⟨Z3422,Z7605,Z3422,Z3422⟩⟩,⟨⟨Z606,Z4832,Z606,Z606⟩,⟨Z1712,Z6164,Z1712,Z1712⟩,⟨(R u113 Z2508 113),Z6848,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3703⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32531 ok32531)
